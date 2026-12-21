/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Chemistry.Cheminformatics.ValenceMolecularGraph
public import Mathlib.Logic.Relation

/-!
# Valence masking in sequential graph generation

On a fixed finite set of typed nodes, a partial molecular graph together with the nodes
closed to further edge attachments evolves by masked generation steps: an open current
node either adds an allowed bond or takes the unmasked stop option, closing itself
without changing the graph. The printed neighbour mask is nonzero when both endpoints
have unspent budget, the pair is nonadjacent and distinct, and the target is not closed.
The corrected label mask is nonzero when the neighbour passes its mask and the bond
order fits the residual budgets at both endpoints.

## Main results

* `WantedExt.Chemistry.ValenceMaskingWanted.State`: a partial molecular graph together
  with the nodes closed to further edge attachments.
* `WantedExt.Chemistry.ValenceMaskingWanted.NeighborAllowed`: the printed neighbour
  mask is nonzero.
* `WantedExt.Chemistry.ValenceMaskingWanted.LabelAllowed`: the corrected label mask
  is nonzero.
* `WantedExt.Chemistry.ValenceMaskingWanted.Step`: the support of a masked
  generation step.
* `WantedExt.Chemistry.ValenceMaskingWanted.isAdmissible_iff_all_reachable`:
  initial admissibility is equivalent to admissibility of every state reachable by
  the corrected mask, including the zero-step state; every neighbour passing its
  mask admits a single bond under the corrected label mask; the reversed step
  relation is well founded.

## Proof

Forward preservation follows by induction on `Relation.ReflTransGen` using
`MolecularGraph.isAdmissible_addBond_iff` and `Nat.le_min`; the stop case keeps
the molecule unchanged. The converse uses `Relation.ReflTransGen.refl` at the
initial state. A neighbour with unspent budget at both endpoints leaves at least
one unit of implicit valence at each, so `BondOrder.single` fits via `Nat.le_min`.
Termination uses the measure counting unbonded unordered pairs plus open nodes:
each addition occupies a previously absent pair and each stop closes an open node,
so the reversed step relation is well founded via `measure`.

## References

* Qi Liu, Miltiadis Allamanis, Marc Brockschmidt and Alexander L. Gaunt,
  *Constrained Graph Variational Autoencoders for Molecule Design*, Advances in
  Neural Information Processing Systems 31 (2018), §§3 and 5.2,
  https://arxiv.org/abs/1805.09076v2.
-/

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

/-- The corrected label mask is nonzero: the neighbour passes its mask and the bond order `ℓ`
fits the residual budgets at both endpoints, `ℓ ≤ min(bᵥ* − bᵥ, bᵤ* − bᵤ)`. This corrects the
label mask printed in Liu et al., §5.2, immediately after (3), whose target-only test
`bᵤ* − bᵤ ≤ ℓ` permits order three when one unit of valence is left at both otherwise eligible
endpoints. -/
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

private theorem step_preserves {V A : Type*} [Fintype V] [DecidableEq V]
    (ν : A → ℕ) {s t : State V A} (h : s.molecule.IsAdmissible ν)
    (hstep : Step ν s t) : t.molecule.IsAdmissible ν := by
  cases hstep with
  | add v u k hv hne hmask =>
    obtain ⟨hneigh, hle⟩ := hmask
    obtain ⟨_, _, hnadj, _, _⟩ := hneigh
    have hiff := s.molecule.isAdmissible_addBond_iff (ν := ν) h hne hnadj k
    have hle2 : k.val ≤ s.molecule.implicitValence ν v ∧
        k.val ≤ s.molecule.implicitValence ν u := Nat.le_min.mp hle
    exact hiff.mpr hle2
  | stop v hv => exact h

private theorem neighbor_single {V A : Type*} [Fintype V] [DecidableEq V]
    (ν : A → ℕ) (s : State V A) (v u : V)
    (h : NeighborAllowed ν s v u) : LabelAllowed ν s v u BondOrder.single := by
  refine ⟨h, ?_⟩
  obtain ⟨hv, hu, _, _, _⟩ := h
  simp only [BondOrder.val]
  rw [Nat.le_min]
  unfold MolecularGraph.implicitValence
  omega

private theorem bondOrder_eq_none_of_not_adj {V A : Type*} [Fintype V] [DecidableEq V]
    {G : MolecularGraph V A} {u v : V} (hn : ¬G.graph.Adj u v) :
    G.bondOrder s(u, v) = none := by
  exact Option.not_isSome_iff_eq_none.mp fun h =>
    hn (G.graph.mem_edgeSet.mp ((G.bondOrder_isSome_iff _).mp h))

private def noneCount {V A : Type*} [Fintype V] [DecidableEq V]
    (G : MolecularGraph V A) : ℕ :=
  (Finset.univ.filter (fun e : Sym2 V => G.bondOrder e = none)).card

private def openCount {V A : Type*} [Fintype V] [DecidableEq V]
    (s : State V A) : ℕ :=
  (Finset.univ \ s.closed).card

private def measureState {V A : Type*} [Fintype V] [DecidableEq V]
    (s : State V A) : ℕ :=
  noneCount s.molecule + openCount s

private theorem noneFilter_setBond {V A : Type*} [Fintype V] [DecidableEq V]
    {G : MolecularGraph V A} {u v : V} (hne : u ≠ v) (k : BondOrder)
    (h : G.bondOrder s(u, v) = none) :
    Finset.univ.filter (fun e : Sym2 V => (G.setBond hne (some k)).bondOrder e = none) =
      (Finset.univ.filter (fun e : Sym2 V => G.bondOrder e = none)).erase s(u, v) := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · intro he
    have he2 : (if e = s(u, v) then some k else G.bondOrder e) = none := by
      simpa [MolecularGraph.setBond] using he
    constructor
    · intro heq
      subst heq
      simp at he2
    · by_cases heq : e = s(u, v)
      · subst heq
        exact h
      · rwa [ite_eq_right heq] at he2
  · rintro ⟨hne_mem, hold⟩
    change (if e = s(u, v) then some k else G.bondOrder e) = none
    rw [ite_eq_right hne_mem]
    exact hold

private theorem noneCount_setBond_add {V A : Type*} [Fintype V] [DecidableEq V]
    {G : MolecularGraph V A} {u v : V} (hne : u ≠ v) (k : BondOrder)
    (h : G.bondOrder s(u, v) = none) :
    noneCount (G.setBond hne (some k)) + 1 = noneCount G := by
  unfold noneCount
  rw [noneFilter_setBond hne k h]
  have hmem : s(u, v) ∈ Finset.univ.filter (fun e : Sym2 V => G.bondOrder e = none) := by
    simp [h]
  rw [Finset.card_erase_of_mem hmem]
  have hpos : 0 < (Finset.univ.filter (fun e : Sym2 V => G.bondOrder e = none)).card :=
    Finset.card_pos.mpr ⟨_, hmem⟩
  omega

private theorem openCount_stop {V A : Type*} [Fintype V] [DecidableEq V]
    (s : State V A) (v : V) (hv : v ∉ s.closed) :
    openCount (⟨s.molecule, insert v s.closed⟩ : State V A) + 1 = openCount s := by
  unfold openCount
  rw [Finset.sdiff_insert]
  have hmem : v ∈ Finset.univ \ s.closed := by simp [hv]
  rw [Finset.card_erase_of_mem hmem]
  have hpos : 0 < (Finset.univ \ s.closed).card := Finset.card_pos.mpr ⟨_, hmem⟩
  omega

private theorem step_measure_decreases {V A : Type*} [Fintype V] [DecidableEq V]
    {ν : A → ℕ} {s t : State V A} (h : Step ν s t) :
    measureState t < measureState s := by
  cases h with
  | add v u k hv hne hmask =>
    obtain ⟨hneigh, _⟩ := hmask
    obtain ⟨_, _, hnadj, _, _⟩ := hneigh
    have hnone : s.molecule.bondOrder s(v, u) = none :=
      bondOrder_eq_none_of_not_adj hnadj
    have hcount := noneCount_setBond_add (G := s.molecule) hne k hnone
    change noneCount (s.molecule.setBond hne (some k)) + openCount s < measureState s
    unfold measureState
    omega
  | stop v hv =>
    have hcount := openCount_stop s v hv
    change noneCount s.molecule + openCount (⟨s.molecule, insert v s.closed⟩ : State V A) <
        measureState s
    unfold measureState
    omega

private theorem wf_step {V A : Type*} [Fintype V] [DecidableEq V] (ν : A → ℕ) :
    WellFounded (fun (b a : State V A) => Step ν a b) := by
  exact WellFounded.mono (measure measureState).wf (fun b a h => step_measure_decreases h)

/-- **Valence masking in sequential graph generation.** On a fixed finite set of typed nodes,
initial admissibility is equivalent to admissibility of every state reachable by the corrected
mask, including the zero-step state. Each new single, double, or triple bond must fit both
endpoint residual budgets simultaneously; equivalently, each updated explicit degree is within
its atom-type budget. This applies to any admissible seed, including a typed node set with no
edges. Initial admissibility is necessary because stopping or returning at step zero cannot
repair an inadmissible seed.

Every neighbour passing its mask admits a single bond under the corrected label mask.

The reversed step relation is well founded, so no infinite run exists. Each addition occupies
a previously absent pair, and each stop permanently closes an open node; both resources are
finite. Liu et al., §5.2, fill the remaining valence with single-bonded hydrogens after
termination; `MolecularGraph.saturate_explicitDegree` is that saturation step.

The two-sided order bound is an original correction to the printed label mask, whose target
residual inequality has the opposite direction and does not constrain the source residual.
The relation records allowed choices, independent of their separately normalized sampling
weights, and forgets the processing queue.

Source: Qi Liu, Miltiadis Allamanis, Marc Brockschmidt and Alexander L. Gaunt,
*Constrained Graph Variational Autoencoders for Molecule Design*, Advances in Neural Information
Processing Systems 31 (2018), §§3 and 5.2, https://arxiv.org/abs/1805.09076v2. -/
public theorem isAdmissible_iff_all_reachable {V A : Type*} [Fintype V] [DecidableEq V]
    (ν : A → ℕ) (initial : State V A) :
    (initial.molecule.IsAdmissible ν ↔
      ∀ final : State V A, Relation.ReflTransGen (Step ν) initial final →
        final.molecule.IsAdmissible ν) ∧
      (∀ (s : State V A) (v u : V),
        NeighborAllowed ν s v u → LabelAllowed ν s v u BondOrder.single) ∧
      WellFounded (fun (b a : State V A) => Step ν a b) := by
  constructor
  · constructor
    · intro h_init final hreach
      induction hreach with
      | refl => exact h_init
      | tail _ hstep ih => exact step_preserves ν ih hstep
    · intro h_all
      exact h_all initial Relation.ReflTransGen.refl
  · constructor
    · intro s v u h
      exact neighbor_single ν s v u h
    · exact wf_step ν

end WantedExt.Chemistry.ValenceMaskingWanted
