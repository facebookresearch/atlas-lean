/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.ParentChildConsensus
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Linear constraints for clustering labeled trees

The assignment, root, arc, cut and shared-edge variables in Aguse, Qi and El-Kebir,
*Summarizing the solution space in tumor phylogeny inference by multiple consensus trees*,
§4.2, <https://doi.org/10.1093/bioinformatics/btz312>. The arc variables are not required to
be binary. These are constraints on the optimization model, not an assertion that every
unrestricted optimal tree has its edges in the input union.
-/

@[expose] public section

namespace ParentChildConsensus

open Finset

variable {V I K : Type*} [DecidableEq V] [Fintype V] [Fintype I] [Fintype K]

/-- Binary assignments and rational root, arc, and overlap coordinates of the mixed program. -/
structure Coordinates (I K V : Type*) where
  /-- Assignment of observation `i` to cluster `s`. -/
  x : I → K → Bool
  /-- Mass assigned to vertex `v` being the root of cluster `s`. -/
  z : K → V → ℚ
  /-- Selected mass on the oriented pair. -/
  y : K → V × V → ℚ
  /-- Shared-edge mass of observation `i` with center `s`. -/
  w : I → K → V × V → ℚ

/-- Mixed-program constraints of Aguse, Qi and El-Kebir, §4.2, Eqs. 4–12 and 15–19
(<https://doi.org/10.1093/bioinformatics/btz312>). Each observation is assigned once, every
cluster is nonempty, and the incoming cut inequalities range over nonempty vertex sets.
Eq. 11 sets the arc coordinate to zero for any arc absent from all inputs. Eq. 19 imposes the
same restriction within the assigned cluster. Thus centers represented here may use only
observed arcs. Problem 2 instead ranges over all rooted trees on the labels; its minimum
distance need not be attained by any such restricted center tuple. -/
def Coordinates.Feasible (X : Coordinates I K V) (T : I → Tree V) : Prop :=
  (∀ i, (univ.filter (X.x i ·)).card = 1) ∧
  (∀ s, 1 ≤ (univ.filter (X.x · s)).card) ∧
  (∀ s, ∑ p, X.z s p = 1) ∧
  (∀ s q, ∑ p, X.y s (p,q) = 1 - X.z s q) ∧
  (∀ s e, 0 ≤ X.y s e) ∧ (∀ s p, 0 ≤ X.z s p) ∧
  (∀ s e, X.y s e ≤ if e ∈ support T univ then 1 else 0) ∧
  (∀ s (U : Finset V), U.Nonempty → 1 ≤
    (∑ e ∈ (support T univ).filter (fun e ↦ e.1 ∉ U ∧ e.2 ∈ U), X.y s e) +
    ∑ p ∈ U, X.z s p) ∧
  (∀ i s e, X.w i s e ≤ if e ∈ (T i).1 then 1 else 0) ∧
  (∀ i s e, X.w i s e ≤ X.y s e) ∧
  (∀ i s e, X.w i s e ≤ if X.x i s then 1 else 0) ∧
  (∀ i s e, 0 ≤ X.w i s e) ∧
  (∀ s e, X.y s e ≤ ((univ.filter fun i ↦ X.x i s = true ∧ e ∈ (T i).1).card : ℚ))

/-- Feasible assignments are precisely indicator matrices of surjections, independently of
whether the tree and overlap coordinates satisfy the remaining constraints. -/
theorem assignment_iff_surjection (x : I → K → Bool) :
    ((∀ i, (univ.filter (x i ·)).card = 1) ∧ (∀ s, 1 ≤ (univ.filter (x · s)).card)) ↔
      ∃ σ : Clustering I K, ∀ i s, x i s = true ↔ σ.1 i = s := by
  classical
  constructor
  · rintro ⟨one, nonempty⟩
    have hx (i) : ∃! s, x i s = true := by
      simpa using card_eq_one_iff_existsUnique.mp (one i)
    let f (i : I) := (hx i).choose
    have spec (i : I) := (hx i).choose_spec
    have iff (i s) : x i s = true ↔ f i = s :=
      ⟨fun h ↦ ((spec i).2 s h).symm, fun h ↦ h ▸ (spec i).1⟩
    refine ⟨⟨f, fun s ↦ ?_⟩, iff⟩
    obtain ⟨i, hi⟩ := card_pos.mp (nonempty s)
    exact ⟨i, (iff i s).mp (mem_filter.mp hi).2⟩
  · rintro ⟨σ, h⟩
    constructor
    · intro i
      apply card_eq_one_iff_existsUnique.mpr
      simpa only [mem_filter, mem_univ, true_and, h] using
        (show ∃! s, σ.1 i = s from ⟨_, rfl, fun _ he ↦ he.symm⟩)
    · intro s
      obtain ⟨i,hi⟩ := σ.2 s
      exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, (h i s).mpr hi⟩⟩

/-- The number of shared edges on the assigned tree in each cluster. The overlap sum is the
quantity maximized by the overlap coordinates in Eq. 14, not the parent-child distance. -/
theorem sum_shared_eq_cluster_weight (T : I → Tree V) (σ : I → K) [DecidableEq K]
    (R : K → Tree V) : (∑ i, ∑ s, ∑ e : V × V,
      (if σ i = s ∧ e ∈ (T i).1 ∧ e ∈ (R s).1 then 1 else 0 : ℕ)) =
      ∑ s, weight T (univ.filter (σ · = s)) (R s) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  unfold weight frequency
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm (s := (R s).1)]
  apply sum_congr rfl
  intro i _
  by_cases h : σ i = s
  · simp only [h, true_and, ↓reduceIte]
    rw [← sum_filter, ← sum_filter]
    congr 1
    ext e
    simp [and_comm]
  · simp [h]

/-- Objective to minimize (Eq. 14), with a reward for overlap. When the overlap coordinates
are the actual shared-edge indicators it is half the full parent-child distance. -/
def Coordinates.objective (X : Coordinates I K V) : ℚ :=
  (Fintype.card I : ℚ) * ((Fintype.card V - 1 : ℕ) : ℚ) - ∑ i, ∑ s, ∑ e, X.w i s e

/-- For the actual integral overlap indicators of an assignment and center tuple, twice the
linear objective is the sum of symmetric-difference distances. This does not presume that
arbitrary feasible overlap coordinates are already maximized. -/
theorem Coordinates.twice_objective [DecidableEq K] (X : Coordinates I K V) (T : I → Tree V)
    (σ : I → K) (R : K → Tree V) (hw : ∀ i s e, X.w i s e =
      if σ i = s ∧ e ∈ (T i).1 ∧ e ∈ (R s).1 then 1 else 0) :
    2 * X.objective = (multiCost T σ R : ℚ) := by
  have h := multiCost_add_twice_weight T σ R
  rw [← sum_shared_eq_cluster_weight] at h
  have h' := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, apply_ite,
    Nat.cast_one, Nat.cast_zero] at h'
  unfold Coordinates.objective
  simp_rw [hw]
  linarith

/-- The overlap of an absent input edge is zero already at every feasible point, not just at an
optimum. The upper bounds alone do not force a present shared edge to contribute one. -/
theorem Coordinates.zero_of_absent {X : Coordinates I K V} {T : I → Tree V}
    (h : X.Feasible T) {i : I} {e : V × V} (he : e ∉ (T i).1) (s : K) : X.w i s e = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, hu, _, _, hl, _⟩ := h
  exact le_antisymm (by simpa [he] using hu i s e) (hl i s e)

/-- Eq. 19 forces zero arc mass if no observation assigned to this cluster contains the arc,
even if an observation in another cluster does contain it. -/
theorem Coordinates.zero_arc_of_cluster_absent {X : Coordinates I K V} {T : I → Tree V}
    (h : X.Feasible T) (s : K) (e : V × V) (absent : ∀ i, X.x i s = true → e ∉ (T i).1) :
    X.y s e = 0 := by
  obtain ⟨_, _, _, _, hy, _, _, _, _, _, _, _, limit⟩ := h
  have nil : (univ.filter fun i ↦ X.x i s = true ∧ e ∈ (T i).1) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact absent i (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2
  exact le_antisymm (by simpa only [nil, card_empty, Nat.cast_zero] using limit s e) (hy s e)

end ParentChildConsensus
