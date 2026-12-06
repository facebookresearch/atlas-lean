/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Cheminformatics.ValenceMolecularGraph
public import Mathlib.Logic.Relation

@[expose] public section

namespace WantedExt.Chemistry.ValenceMaskingWanted

open Domains.Chemistry.Cheminformatics.ValenceMolecularGraph

/-- A partial molecular graph together with the nodes closed to further edge attachments. -/
structure State (V A : Type*) [Fintype V] [DecidableEq V] where
  /-- The current typed molecular graph. -/
  molecule : MolecularGraph V A
  /-- Nodes that have been stopped and cannot be reopened. -/
  closed : Finset V

/-- The printed neighbour mask is nonzero: both endpoints have unspent budget, the pair is
nonadjacent and distinct, and the target is not closed. -/
def NeighborAllowed {V A : Type*} [Fintype V] [DecidableEq V] (ν : A → ℕ)
    (s : State V A) (v u : V) : Prop :=
  s.molecule.explicitDegree v < ν (s.molecule.atomType v) ∧
    s.molecule.explicitDegree u < ν (s.molecule.atomType u) ∧
    ¬s.molecule.graph.Adj v u ∧ v ≠ u ∧ u ∉ s.closed

/-- The corrected label mask is nonzero: the neighbour passes its mask and the bond order
fits the residual budgets at both endpoints. -/
def LabelAllowed {V A : Type*} [Fintype V] [DecidableEq V] (ν : A → ℕ)
    (s : State V A) (v u : V) (k : BondOrder) : Prop :=
  NeighborAllowed ν s v u ∧
    k.val ≤ min (s.molecule.implicitValence ν v) (s.molecule.implicitValence ν u)

/-- The support of a masked generation step. An open current node either adds an allowed bond
or takes the unmasked stop option, closing itself without changing the graph. -/
inductive Step {V A : Type*} [Fintype V] [DecidableEq V] (ν : A → ℕ) :
    State V A → State V A → Prop where
  /-- Draw an allowed bond, preserving the set of closed nodes. -/
  | add (s : State V A) (v u : V) (k : BondOrder) (hv : v ∉ s.closed) (hne : v ≠ u)
      (hmask : LabelAllowed ν s v u k) :
      Step ν s ⟨s.molecule.setBond hne (some k), s.closed⟩
  /-- Stop processing an open node and close it permanently. -/
  | stop (s : State V A) (v : V) (hv : v ∉ s.closed) :
      Step ν s ⟨s.molecule, insert v s.closed⟩

/-- **Valence masking in sequential graph generation.** On a fixed finite set of typed nodes,
initial admissibility is equivalent to admissibility of every state reachable by the corrected
mask, including the zero-step state. Each new single, double, or triple bond must fit both
endpoint residual budgets simultaneously; equivalently, each updated explicit degree is within
its atom-type budget. This applies to any admissible seed, including a typed node set with no
edges. Initial admissibility is necessary because stopping or returning at step zero cannot
repair an inadmissible seed.

Every neighbour passing its mask admits a single bond under the corrected label mask. Thus,
when allowed orders have positive sampling weights, the separately normalized order softmax
has a positive normalizer. For an open current node, `Step.stop` is always available; a positive
stop weight makes the neighbour normalizer positive.

The reversed step relation is well founded, so no infinite run exists. Each addition occupies
a previously absent pair, and each stop permanently closes an open node; both resources are
finite. In the source's processing queue each node is processed once. After termination,
remaining valence may be filled with single-bonded hydrogens under the hydrogen convention.

The two-sided order bound is an original correction to the printed label mask, whose target
residual inequality has the opposite direction and does not constrain the source residual.
The relation records allowed choices, independent of their separately normalized sampling
weights, and forgets the processing queue; every run respecting these masks projects to it.

Source: Qi Liu, Miltiadis Allamanis, Marc Brockschmidt and Alexander L. Gaunt,
*Constrained Graph Variational Autoencoders for Molecule Design*, Advances in Neural Information
Processing Systems 31 (2018), §§3 and 5.2, https://arxiv.org/abs/1805.09076v2. -/
theorem_wanted isAdmissible_iff_all_reachable {V A : Type*} [Fintype V] [DecidableEq V]
    (ν : A → ℕ) (initial : State V A) :
    (initial.molecule.IsAdmissible ν ↔
      ∀ final : State V A, Relation.ReflTransGen (Step ν) initial final →
        final.molecule.IsAdmissible ν) ∧
      (∀ (s : State V A) (v u : V),
        NeighborAllowed ν s v u → LabelAllowed ν s v u BondOrder.single) ∧
      WellFounded (fun (b a : State V A) => Step ν a b)

end WantedExt.Chemistry.ValenceMaskingWanted
