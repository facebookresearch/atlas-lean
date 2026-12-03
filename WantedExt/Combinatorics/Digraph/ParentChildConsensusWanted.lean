/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Digraph.ParentChildClique
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Defs

/-!
# Clique and decision forms of multiple consensus trees

Aguse, Qi and El-Kebir, *Summarizing the solution space in tumor phylogeny inference by multiple
consensus trees*, §3.2, Theorem 2 and Lemmas 4–6; Supplement A.1.2,
<https://doi.org/10.1093/bioinformatics/btz312>. The combinatorial threshold statement and the
polynomial-time bitstring reduction are separate proof obligations.
-/

@[expose] public section

namespace ParentChildConsensus

open Finset

/-- Every arc common to the observations of this fiber belongs to its representative. -/
def RetainsCommon {V I : Type*} (T : I → Tree V) (A : Finset I) (R : Tree V) : Prop :=
  ∀ e, (∀ i ∈ A, e ∈ (T i).1) → e ∈ R.1

/-- Some unrestricted single-tree optimum retains the unanimous arcs (Lemma 2).
No observed-union condition is imposed on its remaining arcs. -/
public theorem_wanted exists_unanimous_single {V I : Type*} [DecidableEq V] [Finite V]
    (T : I → Tree V) (A : Finset I) (hne : A.Nonempty) (hd : Set.InjOn T A) :
    ∃ R, (∀ Q, cost T A R ≤ cost T A Q) ∧ RetainsCommon T A R

/-- Some optimum has the edges shared by the observations in each nonempty cluster
(Corollary 2); the quantifier concerns the assigned fiber only. -/
public theorem_wanted exists_unanimous_multiple {V : Type*} [DecidableEq V] [Finite V]
    {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (T : Fin n → Tree V) (hd : Function.Injective T) :
    ∃ (σ : Clustering (Fin n) (Fin k)) (R : Fin k → Tree V), Optimal T σ R ∧
      ∀ s, RetainsCommon T (univ.filter (σ.1 · = s)) (R s)

/-- Lemma 4: for a fixed surjection with fiber sizes $n_s$, the minimum cost over centers is at
least $2\big((c-1)|E(H)|-\sum_s \binom{n_s}{2}\big)$. Equality holds if and only if every
fiber induces a clique in $H$. -/
public theorem_wanted gadget_fiber_bound {n c : ℕ} (hc : 0 < c) (hcn : c ≤ n)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (σ : Clustering (Fin n) (Fin (n - c + 1)))
    (R : Fin (n - c + 1) → Tree (GadgetLabel H))
    (hmin : ∀ Q, multiCost (gadgetTree H) σ.1 R ≤ multiCost (gadgetTree H) σ.1 Q) :
    let F := fun s ↦ univ.filter (σ.1 · = s)
    let b : ℤ := 2 * (((c : ℤ) - 1) * H.edgeFinset.card - ∑ s, (((F s).card.choose 2 : ℕ) : ℤ))
    let d : ℤ := multiCost (gadgetTree H) σ.1 R
    b ≤ d ∧ (d = b ↔ ∀ s, H.IsClique (F s : Set (Fin n)))

/-- Lemma 5: the global threshold is attained by the best centers of a clustering exactly when
one fiber has `c` vertices forming a clique and each other fiber is a singleton. -/
public theorem_wanted gadget_threshold_shape {n c : ℕ} (hc : 0 < c) (hcn : c ≤ n)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (σ : Clustering (Fin n) (Fin (n - c + 1)))
    (R : Fin (n - c + 1) → Tree (GadgetLabel H))
    (hmin : ∀ Q, multiCost (gadgetTree H) σ.1 R ≤ multiCost (gadgetTree H) σ.1 Q) :
    let F := fun s ↦ univ.filter (σ.1 · = s)
    let d : ℤ := multiCost (gadgetTree H) σ.1 R
    cliqueThreshold H c ≤ d ∧ (d = cliqueThreshold H c ↔
      ∃ s, H.IsNClique c (F s) ∧ ∀ t, t ≠ s → (F t).card = 1)

/-- A finite simple graph has a clique of size `c` exactly when the optimum on its explicit
vertex-indexed gadget family, with `n - c + 1` nonempty clusters, hits the signed threshold
(Lemma 6). The gadget family is indexed even when two gadget trees coincide. -/
public theorem_wanted clique_iff_gadget_optimum {n c : ℕ} (hc : 0 < c) (hcn : c ≤ n)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    (∃ U, H.IsNClique c U) ↔
      ∃ (σ : Clustering (Fin n) (Fin (n - c + 1))) (R : Fin (n - c + 1) → Tree (GadgetLabel H)),
        Optimal (gadgetTree H) σ R ∧ (multiCost (gadgetTree H) σ.1 R : ℤ) = cliqueThreshold H c

/-- A bitstring MCT instance encodes `(m, k, bound, matrices)`. Each matrix is the explicit
row-major `m` by `m` edge indicator of one input tree. -/
abbrev DecisionInput := ℕ × ℕ × ℕ × List (List Bool)

/-- The bounded-cost decision form of Problem 2. It rejects malformed matrices, repeated
observations, invalid cluster counts, and matrices that are not rooted spanning trees. -/
def WithinBudget (input : DecisionInput) : Prop :=
  let (m,k,b,rows) := input
  0 < k ∧ k ≤ rows.length ∧ (∀ row ∈ rows, row.length = m * m) ∧
  ∃ (T : Fin rows.length → Tree (Fin m)), Function.Injective T ∧
    (∀ i (p q : Fin m), (p,q) ∈ (T i).1 ↔ (rows.get i)[p.val * m + q.val]? = some true) ∧
    ∃ (σ : Clustering (Fin rows.length) (Fin k)) (R : Fin k → Tree (Fin m)), multiCost T σ.1 R ≤ b

open Classical in
/-- A bitstring is accepted exactly when it decodes to an instance satisfying `WithinBudget`.
A failed decode is rejected. Different bitstrings decoding to the same instance have the same
answer; the decoder does not require them to be the encoder's spelling. -/
noncomputable def consensusDec : Cslib.Complexity.DecisionProblem := fun bits ↦
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := DecisionInput) bits with
  | none => false
  | some input => decide (WithinBudget input)

/-- Polynomial-time many-one reduction from the canonical CLIQUE language to MCT with a cost
budget. This is stronger than merely relating optimum values on well-formed graph instances. -/
public theorem_wanted clique_reduces_to_consensus :
  Cslib.Complexity.PolyManyOneRed Cslib.Complexity.Karp.cliqueDec consensusDec

end ParentChildConsensus
