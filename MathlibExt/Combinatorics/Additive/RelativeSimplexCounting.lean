/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic

/-!
# Relative simplex counting lemma

Let `X 0, …, X (m + 1)` be finite nonempty vertex classes. The face of the simplex opposite the
class `j` is `Face X j`, the tuples indexed by the other `m + 1` classes, and Mathlib's
`Fin.removeNth j` projects a vertex tuple onto it. A weighted `(m + 2)`-partite
`(m + 1)`-uniform hypergraph is a family of functions `Face X j → ℝ`. This file proves the
relative simplex counting lemma of Conlon, Fox and Zhao for such hypergraphs.

## Main definitions and results

* `faceCutNorm h`: the cut norm of a function `h` on a face, the largest absolute average of `h`
  against an intersection of cylinders over the sub-faces. `faceCutNorm_nonneg`,
  `faceCutNorm_le_iff` and `abs_le_faceCutNorm` are its basic properties, and
  `faceCutNorm_bound_of_unit_interval` allows `[0, 1]`-valued functions of the sub-faces in place
  of the cylinders.
* `IsLinearFormsPseudorandom ν η`: the linear forms condition of [CFZ14, Section 6], with error
  `η`, for a nonnegative weighted hypergraph `ν`.
* `faceCutNorm_sub_one_pow_le` ([CFZ14, Lemma 6.3]): under the linear forms condition, the cut
  norm of `ν j - 1` is small.
* `relative_simplex_counting` ([CFZ14, Theorem 6.5]): if `ν` satisfies the linear forms
  condition, `0 ≤ g ≤ ν`, `0 ≤ g' ≤ 1` and every `g j - g' j` is small in cut norm, then `g` and
  `g'` have nearly the same simplex density.

## Proof outline

Lemma 6.3 and the strong linear forms lemma [CFZ14, Lemma 6.4] are proved by a single
Cauchy–Schwarz iteration on pairs of vertex tuples, doubling one vertex class at a time; the final
expression is expanded and each term is evaluated with the linear forms condition. Theorem 6.5 is
proved by densification, by induction on the number of faces `j` with `ν j ≠ 1`. In the
densification step the squared difference of the densified weights is split through the densified
weight capped at `1`; the two resulting averages against `[0, 1]`-valued functions are bounded by
the induction hypothesis directly.

## Sources

* [CFZ14] D. Conlon, J. Fox and Y. Zhao, *The Green–Tao theorem: an exposition*, EMS Surv. Math.
  Sci. 1 (2014) 257–291; numbering of arXiv:1403.2957v2.
* [CFZ15] D. Conlon, J. Fox and Y. Zhao, *A relative Szemerédi theorem*, Geom. Funct. Anal. 25
  (2015) 733–762, arXiv:1305.5440.

## Conventions

Averages are expectations `𝔼` over finite types. For `y : Face X j`, the coordinates of the
sub-face omitting the `i`-th coordinate are `fun p => y (i.succAbove p)`, the dependent
composition of `y` with `i.succAbove`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace MathlibExt.Combinatorics.Additive.RelativeSimplexCounting

/-- The face of the simplex opposite the vertex class `j`: tuples indexed by the other classes. -/
public abbrev Face {m : ℕ} (X : Fin (m + 2) → Type*) (j : Fin (m + 2)) : Type _ :=
  (i : Fin (m + 1)) → X (j.succAbove i)

/-- The cut norm of a function `h` on the face opposite `j` [CFZ14, Section 6]: the supremum,
over families of sets `A i` of points of the sub-faces, of the absolute average of `h` against the
indicator that every sub-face projection lies in its set.

For `m ≥ 1` this is a norm: singleton sets `A i` isolate any single point `y` of the face. At
`m = 0` it reduces to the possibly degenerate absolute-mean seminorm: every sub-face has exactly
one point, so each `A i` is empty or everything, and `faceCutNorm h = |𝔼 y, h y|`, which vanishes
on nonzero functions of mean zero. -/
public noncomputable def faceCutNorm {m : ℕ} {X : Fin (m + 2) → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
    {j : Fin (m + 2)} (h : Face X j → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ A : (i : Fin (m + 1)) → Finset ((p : Fin m) → X (j.succAbove (i.succAbove p))),
    r = |𝔼 y : Face X j, h y * ∏ i : Fin (m + 1),
      if (fun p => y (i.succAbove p)) ∈ A i then (1 : ℝ) else 0| }

/-- The linear forms condition with error `η` [CFZ14, Section 6]. It requires `ν j y ≥ 0` for
every face `j` and point `y`, and tests every subset of the doubled face factors: for each choice
`e : Fin (m + 2) → (Fin (m + 1) → Bool) → Bool`, which keeps the factor `ν j` at the cube vertex
`ω` exactly when `e j ω` holds, the average over pairs of points in every vertex class of the
product of the kept factors is within `η` of `1`, with the inclusive bound `|… - 1| ≤ η`. -/
public def IsLinearFormsPseudorandom {m : ℕ} {X : Fin (m + 2) → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (ν : ∀ j : Fin (m + 2), Face X j → ℝ) (η : ℝ) : Prop :=
  (∀ j y, 0 ≤ ν j y) ∧
  ∀ e : Fin (m + 2) → (Fin (m + 1) → Bool) → Bool,
    |(𝔼 x : (∀ i : Fin (m + 2), Bool → X i),
      ∏ j : Fin (m + 2), ∏ ω : Fin (m + 1) → Bool,
        if e j ω then ν j (fun i => x (j.succAbove i) (ω i)) else 1) - 1| ≤ η

/-! ### The cut norm -/

section CutNorm

variable {m : ℕ} {X : Fin (m + 2) → Type*}
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)] {j : Fin (m + 2)}

/-- The sub-face of the face opposite `j` that omits its `i`-th coordinate. -/
private abbrev Sub (X : Fin (m + 2) → Type*) (j : Fin (m + 2)) (i : Fin (m + 1)) : Type _ :=
  (p : Fin m) → X (j.succAbove (i.succAbove p))

/-- The average of `h` against the intersection of the cylinders of a family of sets. -/
private noncomputable def cutAvg (h : Face X j → ℝ) (A : (i : Fin (m + 1)) → Finset (Sub X j i)) :
    ℝ :=
  𝔼 y : Face X j, h y * ∏ i : Fin (m + 1),
    if (fun p => y (i.succAbove p)) ∈ A i then (1 : ℝ) else 0

private theorem faceCutNorm_eq_sSup (h : Face X j → ℝ) :
    faceCutNorm h = sSup (Set.range fun A : (i : Fin (m + 1)) → Finset (Sub X j i) =>
      |cutAvg h A|) := by
  rw [faceCutNorm]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_range, cutAvg]
  exact ⟨fun ⟨A, hA⟩ => ⟨A, hA.symm⟩, fun ⟨A, hA⟩ => ⟨A, hA.symm⟩⟩

private theorem exists_faceCutNorm_eq (h : Face X j → ℝ) :
    ∃ A : (i : Fin (m + 1)) → Finset (Sub X j i), faceCutNorm h = |cutAvg h A| := by
  have hmem := (Set.range_nonempty fun A : (i : Fin (m + 1)) → Finset (Sub X j i) =>
    |cutAvg h A|).csSup_mem (Set.finite_range _)
  rw [← faceCutNorm_eq_sSup] at hmem
  obtain ⟨A, hA⟩ := hmem
  exact ⟨A, hA.symm⟩

/-- Each set average is bounded by the cut norm. -/
public theorem abs_le_faceCutNorm (h : Face X j → ℝ)
    (A : (i : Fin (m + 1)) → Finset ((p : Fin m) → X (j.succAbove (i.succAbove p)))) :
    |𝔼 y : Face X j, h y * ∏ i : Fin (m + 1),
      if (fun p => y (i.succAbove p)) ∈ A i then (1 : ℝ) else 0| ≤ faceCutNorm h := by
  rw [faceCutNorm_eq_sSup]
  exact le_csSup (Set.finite_range _).bddAbove ⟨A, rfl⟩

/-- The cut norm is nonnegative. -/
public theorem faceCutNorm_nonneg (h : Face X j → ℝ) : 0 ≤ faceCutNorm h := by
  obtain ⟨A, hA⟩ := exists_faceCutNorm_eq h
  rw [hA]
  exact abs_nonneg _

/-- The cut norm is at most `c` exactly when every set average is. -/
public theorem faceCutNorm_le_iff (h : Face X j → ℝ) {c : ℝ} :
    faceCutNorm h ≤ c ↔
      ∀ A : (i : Fin (m + 1)) → Finset ((p : Fin m) → X (j.succAbove (i.succAbove p))),
        |𝔼 y : Face X j, h y * ∏ i : Fin (m + 1),
          if (fun p => y (i.succAbove p)) ∈ A i then (1 : ℝ) else 0| ≤ c := by
  refine ⟨fun hc A => (abs_le_faceCutNorm h A).trans hc, fun hA => ?_⟩
  obtain ⟨A, hA'⟩ := exists_faceCutNorm_eq h
  rw [hA']
  exact hA A

private theorem abs_sum_mul_le_of_unit {α : Type*} [Fintype α] [DecidableEq α] (c g : α → ℝ)
    (hg : ∀ u, 0 ≤ g u ∧ g u ≤ 1) :
    ∃ T : Finset α, |∑ u, c u * g u| ≤ |∑ u, c u * if u ∈ T then (1 : ℝ) else 0| := by
  have h₁ : ∑ u, c u * g u ≤
      ∑ u, c u * if u ∈ univ.filter (fun u => 0 < c u) then (1 : ℝ) else 0 := by
    refine Finset.sum_le_sum fun u _ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hc : 0 < c u
    · rw [ite_eq_left hc, mul_one]
      nlinarith [(hg u).2]
    · rw [ite_eq_right hc, mul_zero]
      nlinarith [(hg u).1, not_lt.mp hc]
  have h₂ : ∑ u, c u * (if u ∈ univ.filter (fun u => c u < 0) then (1 : ℝ) else 0) ≤
      ∑ u, c u * g u := by
    refine Finset.sum_le_sum fun u _ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hc : c u < 0
    · rw [ite_eq_left hc, mul_one]
      nlinarith [(hg u).2]
    · rw [ite_eq_right hc, mul_zero]
      nlinarith [(hg u).1, not_lt.mp hc]
  set s₁ := ∑ u, c u * if u ∈ univ.filter (fun u => 0 < c u) then (1 : ℝ) else 0
  set s₂ := ∑ u, c u * if u ∈ univ.filter (fun u => c u < 0) then (1 : ℝ) else 0
  rcases le_total |s₂| |s₁| with hle | hle
  · refine ⟨univ.filter (fun u => 0 < c u), abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith [neg_abs_le s₂, neg_abs_le s₁]
    · linarith [le_abs_self s₁]
  · refine ⟨univ.filter (fun u => c u < 0), abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith [neg_abs_le s₂]
    · linarith [le_abs_self s₁, le_abs_self s₂]

omit [∀ i, Nonempty (X i)] in
private theorem slot_eq (h : Face X j → ℝ) (F : (i : Fin (m + 1)) → Sub X j i → ℝ)
    (k : Fin (m + 1)) (g : Sub X j k → ℝ) :
    𝔼 y : Face X j, h y * ∏ i, (Function.update F k g) i (fun p => y (i.succAbove p)) =
      ∑ u, (𝔼 y : Face X j, if (fun p => y (k.succAbove p)) = u then
        h y * ∏ i ∈ univ.erase k, F i (fun p => y (i.succAbove p)) else 0) * g u := by
  have hprod : ∀ y : Face X j, ∏ i, (Function.update F k g) i (fun p => y (i.succAbove p)) =
      g (fun p => y (k.succAbove p)) * ∏ i ∈ univ.erase k, F i (fun p => y (i.succAbove p)) := by
    intro y
    rw [← Finset.mul_prod_erase univ _ (mem_univ k)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp_rw [hprod, Finset.expect_mul]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun y _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  ring

omit [∀ i, Nonempty (X i)] in
private theorem exists_slot_indicator (h : Face X j → ℝ) (F : (i : Fin (m + 1)) → Sub X j i → ℝ)
    (hF : ∀ i u, 0 ≤ F i u ∧ F i u ≤ 1) (k : Fin (m + 1)) :
    ∃ T : Finset (Sub X j k),
      |𝔼 y : Face X j, h y * ∏ i, F i (fun p => y (i.succAbove p))| ≤
        |𝔼 y : Face X j, h y * ∏ i, (Function.update F k (fun u => if u ∈ T then 1 else 0)) i
          (fun p => y (i.succAbove p))| := by
  have h0 := slot_eq h F k (F k)
  rw [Function.update_eq_self] at h0
  obtain ⟨T, hT⟩ := abs_sum_mul_le_of_unit (fun u => 𝔼 y : Face X j,
    if (fun p => y (k.succAbove p)) = u then
      h y * ∏ i ∈ univ.erase k, F i (fun p => y (i.succAbove p)) else 0) (F k) (hF k)
  refine ⟨T, ?_⟩
  rw [h0, slot_eq h F k]
  exact hT

private theorem bound_aux (h : Face X j → ℝ) (t : ℕ) :
    ∀ F : (i : Fin (m + 1)) → Sub X j i → ℝ, (∀ i u, 0 ≤ F i u ∧ F i u ≤ 1) →
      (∀ i : Fin (m + 1), t ≤ i.val →
        ∃ B : Finset (Sub X j i), ∀ u, F i u = if u ∈ B then 1 else 0) →
      |𝔼 y : Face X j, h y * ∏ i, F i (fun p => y (i.succAbove p))| ≤ faceCutNorm h := by
  induction t with
  | zero =>
    intro F _ hind
    choose B hB using fun i => hind i (Nat.zero_le _)
    have hrw : (𝔼 y : Face X j, h y * ∏ i, F i (fun p => y (i.succAbove p))) =
        𝔼 y : Face X j, h y * ∏ i,
          if (fun p => y (i.succAbove p)) ∈ B i then (1 : ℝ) else 0 := by
      simp only [hB]
    rw [hrw]
    exact abs_le_faceCutNorm h B
  | succ t ih =>
    intro F hF hind
    by_cases ht : t < m + 1
    · obtain ⟨T, hT⟩ := exists_slot_indicator h F hF ⟨t, ht⟩
      refine hT.trans (ih _ ?_ ?_)
      · intro i u
        by_cases hi : i = ⟨t, ht⟩
        · subst hi
          simp only [Function.update_self]
          split_ifs <;> norm_num
        · rw [Function.update_of_ne hi]
          exact hF i u
      · intro i hi
        by_cases hik : i = ⟨t, ht⟩
        · subst hik
          exact ⟨T, fun u => by simp⟩
        · rw [Function.update_of_ne hik]
          have hne : i.val ≠ t := fun h' => hik (Fin.ext h')
          exact hind i (by omega)
    · exact ih F hF fun i hi => (by have := i.isLt; omega : False).elim

/-- Multilinearity: the cut norm also bounds averages against `[0, 1]`-valued functions of the
sub-faces (Conlon–Fox–Zhao). -/
public theorem faceCutNorm_bound_of_unit_interval (h : Face X j → ℝ)
    (f : (i : Fin (m + 1)) → ((p : Fin m) → X (j.succAbove (i.succAbove p))) → ℝ)
    (hf : ∀ i u, 0 ≤ f i u ∧ f i u ≤ 1) :
    |𝔼 y : Face X j, h y * ∏ i, f i (fun p => y (i.succAbove p))| ≤ faceCutNorm h :=
  bound_aux h (m + 1) f hf fun i hi => (by have := i.isLt; omega : False).elim

end CutNorm

/-! ### The doubled vertex space -/

section Doubled

variable {m : ℕ} {X : Fin (m + 2) → Type*}

/-- Two copies of every vertex class. -/
private abbrev Dbl (X : Fin (m + 2) → Type*) : Type _ := ∀ k : Fin (m + 2), Bool → X k

/-- The vertex tuple selected by a bit pattern. -/
private def pt (x : Dbl X) (ω : Fin (m + 2) → Bool) : ∀ k, X k := fun k => x k (ω k)

/-- Swap the two copies of the vertex classes selected by `ω`. -/
private def flipAt (ω : Fin (m + 2) → Bool) (x : Dbl X) : Dbl X := fun k b => x k (xor (ω k) b)

/-- The bit pattern of a single coordinate. -/
private def single (k : Fin (m + 2)) : Fin (m + 2) → Bool := fun i => decide (i = k)

/-- The bit patterns supported on `D`. -/
private def cube (D : Finset (Fin (m + 2))) : Finset (Fin (m + 2) → Bool) :=
  univ.filter fun ω => ∀ k, k ∉ D → ω k = false

/-- The product of `G` over the flips supported on `D`. -/
private def dblSet (D : Finset (Fin (m + 2))) (G : Dbl X → ℝ) (x : Dbl X) : ℝ :=
  ∏ ω ∈ cube D, G (flipAt ω x)

/-- `G` does not depend on coordinate `k`. -/
private def IsFree (k : Fin (m + 2)) (G : Dbl X → ℝ) : Prop :=
  ∀ x (v : Bool → X k), G (Function.update x k v) = G x

/-- `G` depends on coordinate `k` only through its `false` copy. -/
private def IsLow (k : Fin (m + 2)) (G : Dbl X → ℝ) : Prop :=
  ∀ x (v : Bool → X k), G (Function.update x k v) = G (Function.update x k fun _ => v false)

private theorem flipAt_flipAt (ω ω' : Fin (m + 2) → Bool) (x : Dbl X) :
    flipAt ω (flipAt ω' x) = flipAt (fun i => xor (ω i) (ω' i)) x := by
  funext k b
  simp only [flipAt]
  congr 1
  cases ω k <;> cases ω' k <;> cases b <;> rfl

private theorem flipAt_update {ω : Fin (m + 2) → Bool} {k : Fin (m + 2)} (hω : ω k = false)
    (x : Dbl X) (v : Bool → X k) :
    flipAt ω (Function.update x k v) = Function.update (flipAt ω x) k v := by
  funext i b
  by_cases hi : i = k
  · subst hi
    simp [flipAt, hω]
  · simp [flipAt, Function.update_of_ne hi]

private theorem flipAt_single_update (k : Fin (m + 2)) (x : Dbl X) (v : Bool → X k) :
    flipAt (single k) (Function.update x k v) = Function.update x k (fun b => v (!b)) := by
  funext i b
  by_cases hi : i = k
  · subst hi
    simp [flipAt, single]
  · simp [flipAt, single, hi]

private theorem pt_update (x : Dbl X) (k : Fin (m + 2)) (v : Bool → X k)
    (ω : Fin (m + 2) → Bool) :
    pt (Function.update x k v) ω = Function.update (pt x ω) k (v (ω k)) := by
  funext i
  by_cases hi : i = k
  · subst hi
    simp [pt]
  · simp [pt, Function.update_of_ne hi]

private theorem mem_cube {D : Finset (Fin (m + 2))} {ω : Fin (m + 2) → Bool} :
    ω ∈ cube D ↔ ∀ k, k ∉ D → ω k = false := by
  simp [cube]

private theorem cube_insert {D : Finset (Fin (m + 2))} {k : Fin (m + 2)} (hk : k ∉ D) :
    cube (insert k D) = cube D ∪ (cube D).image (fun ω i => xor (ω i) (single k i)) := by
  ext ω
  simp only [Finset.mem_union, Finset.mem_image, mem_cube, Finset.mem_insert, not_or]
  constructor
  · intro hω
    by_cases hωk : ω k = false
    · left
      intro i hi
      by_cases hik : i = k
      · subst hik
        exact hωk
      · exact hω i ⟨hik, hi⟩
    · right
      refine ⟨fun i => xor (ω i) (single k i), fun i hi => ?_, ?_⟩
      · by_cases hik : i = k
        · subst hik
          cases hb : ω i <;> simp_all [single]
        · simp [single, hik, hω i ⟨hik, hi⟩]
      · funext i
        by_cases hik : i = k <;> simp [single, hik]
  · rintro (h | ⟨ω', hω', rfl⟩)
    · intro i ⟨_, hi⟩
      exact h i hi
    · intro i ⟨hik, hi⟩
      simp [single, hik, hω' i hi]

private theorem dblSet_insert {D : Finset (Fin (m + 2))} {k : Fin (m + 2)} (hk : k ∉ D)
    (G : Dbl X → ℝ) (x : Dbl X) :
    dblSet (insert k D) G x = dblSet D G x * dblSet D G (flipAt (single k) x) := by
  have hdisj : Disjoint (cube D) ((cube D).image (fun ω i => xor (ω i) (single k i))) := by
    rw [Finset.disjoint_left]
    intro ω hω hω'
    obtain ⟨ω', hω'', rfl⟩ := Finset.mem_image.mp hω'
    have h1 := mem_cube.mp hω k hk
    have h2 := mem_cube.mp hω'' k hk
    simp [single, h2] at h1
  have hinj : Set.InjOn (fun ω i => xor (ω i) (single k i))
      (cube D : Set (Fin (m + 2) → Bool)) := by
    intro a _ b _ hab
    funext i
    have := congrFun hab i
    by_cases hik : i = k <;> simp_all [single]
  simp only [dblSet]
  rw [cube_insert hk, Finset.prod_union hdisj, Finset.prod_image hinj]
  congr 1
  refine Finset.prod_congr rfl fun ω _ => ?_
  rw [flipAt_flipAt]

private theorem dblSet_empty (G : Dbl X → ℝ) (x : Dbl X) : dblSet ∅ G x = G x := by
  have : cube (∅ : Finset (Fin (m + 2))) = {fun _ => false} := by
    ext ω
    simp only [mem_cube, Finset.notMem_empty, not_false_eq_true, forall_const,
      Finset.mem_singleton]
    exact ⟨fun h => funext h, fun h k => by rw [h]⟩
  rw [dblSet, this, Finset.prod_singleton]
  congr 1
  funext k b
  simp [flipAt]

private theorem IsLow.of_isFree {k : Fin (m + 2)} {G : Dbl X → ℝ} (h : IsFree k G) :
    IsLow k G := fun x v => by rw [h, h]

private theorem IsLow.mul {k : Fin (m + 2)} {F G : Dbl X → ℝ} (hF : IsLow k F)
    (hG : IsLow k G) : IsLow k (fun x => F x * G x) := fun x v => by
  simp only [hF x v, hG x v]

private theorem IsLow.prod {k : Fin (m + 2)} {ι : Type*} (s : Finset ι) {F : ι → Dbl X → ℝ}
    (hF : ∀ i ∈ s, IsLow k (F i)) : IsLow k (fun x => ∏ i ∈ s, F i x) := fun x v =>
  Finset.prod_congr rfl fun i hi => hF i hi x v

private theorem IsFree.dbl {k : Fin (m + 2)} {G : Dbl X → ℝ} (hG : IsFree k G)
    {D : Finset (Fin (m + 2))} (hk : k ∉ D) : IsFree k (dblSet D G) := fun x v => by
  unfold dblSet
  refine Finset.prod_congr rfl fun ω hω => ?_
  rw [flipAt_update (mem_cube.mp hω k hk), hG]

private theorem IsLow.dbl {k : Fin (m + 2)} {G : Dbl X → ℝ} (hG : IsLow k G)
    {D : Finset (Fin (m + 2))} (hk : k ∉ D) : IsLow k (dblSet D G) := fun x v => by
  unfold dblSet
  refine Finset.prod_congr rfl fun ω hω => ?_
  rw [flipAt_update (mem_cube.mp hω k hk), flipAt_update (mem_cube.mp hω k hk), hG]

private theorem expect_prod_mk {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    𝔼 p : α × β, f p.1 p.2 = 𝔼 a, 𝔼 b, f a b := by
  rw [← Finset.univ_product_univ]
  exact Finset.expect_product' _ _ f

private theorem weighted_cs {α : Type*} [Fintype α] (W W' r : α → ℝ) (hW0 : ∀ x, 0 ≤ W x)
    (hWW' : ∀ x, W x ≤ W' x) :
    (𝔼 x, W x * r x) ^ 2 ≤ (𝔼 x, W' x) * 𝔼 x, W' x * r x ^ 2 := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (W x))
    (fun x => Real.sqrt (W x) * r x)
  have e1 : ∀ x, Real.sqrt (W x) * (Real.sqrt (W x) * r x) = W x * r x := fun x => by
    rw [← mul_assoc, Real.mul_self_sqrt (hW0 x)]
  have e2 : ∀ x, Real.sqrt (W x) ^ 2 = W x := fun x => Real.sq_sqrt (hW0 x)
  have e3 : ∀ x, (Real.sqrt (W x) * r x) ^ 2 = W x * r x ^ 2 := fun x => by rw [mul_pow, e2]
  simp only [e1, e2, e3] at h
  have hm1 : 𝔼 x, W x ≤ 𝔼 x, W' x := Finset.expect_le_expect fun x _ => hWW' x
  have hm2 : 𝔼 x, W x * r x ^ 2 ≤ 𝔼 x, W' x * r x ^ 2 :=
    Finset.expect_le_expect fun x _ => mul_le_mul_of_nonneg_right (hWW' x) (sq_nonneg _)
  have hn1 : 0 ≤ 𝔼 x, W x * r x ^ 2 :=
    Finset.expect_nonneg fun x _ => mul_nonneg (hW0 x) (sq_nonneg _)
  have hn2 : 0 ≤ 𝔼 x, W' x := Finset.expect_nonneg fun x _ => (hW0 x).trans (hWW' x)
  exact h.trans (mul_le_mul hm1 hm2 hn1 hn2)

variable [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

omit [∀ i, Nonempty (X i)] in
private theorem expect_flipAt (ω : Fin (m + 2) → Bool) (F : Dbl X → ℝ) :
    𝔼 x : Dbl X, F (flipAt ω x) = 𝔼 x : Dbl X, F x := by
  have hinv : ∀ x : Dbl X, flipAt ω (flipAt ω x) = x := by
    intro x
    funext k b
    simp only [flipAt]
    congr 1
    cases ω k <;> cases b <;> rfl
  exact Fintype.expect_equiv ⟨flipAt ω, flipAt ω, hinv, hinv⟩ _ _ fun x => rfl

private theorem expect_update (k : Fin (m + 2)) (Φ : Dbl X → ℝ) :
    𝔼 x : Dbl X, 𝔼 v : Bool → X k, Φ (Function.update x k v) = 𝔼 x : Dbl X, Φ x := by
  let f : Dbl X × (Bool → X k) → Dbl X × (Bool → X k) :=
    fun p => (Function.update p.1 k p.2, p.1 k)
  have hf : ∀ p, f (f p) = p := by
    rintro ⟨x, v⟩
    simp only [f, Function.update_self, Function.update_idem, Function.update_eq_self]
  calc 𝔼 x : Dbl X, 𝔼 v : Bool → X k, Φ (Function.update x k v)
      = 𝔼 p : Dbl X × (Bool → X k), Φ (Function.update p.1 k p.2) :=
        (expect_prod_mk fun x v => Φ (Function.update x k v)).symm
    _ = 𝔼 p : Dbl X × (Bool → X k), Φ p.1 :=
        Fintype.expect_equiv ⟨f, f, hf, hf⟩ _ (fun p => Φ p.1) fun p => rfl
    _ = 𝔼 x : Dbl X, 𝔼 _v : Bool → X k, Φ x := expect_prod_mk fun x _ => Φ x
    _ = 𝔼 x : Dbl X, Φ x := by simp only [Fintype.expect_const]

omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
private theorem expect_bool_fun {α : Type*} [Fintype α] (f g : α → ℝ) :
    𝔼 v : Bool → α, f (v false) * g (v true) = (𝔼 a, f a) * 𝔼 a, g a := by
  rw [Fintype.expect_mul_expect, ← expect_prod_mk (fun a b => f a * g b)]
  exact Fintype.expect_equiv (Equiv.boolArrowEquivProd α) _ _ fun v => rfl

private theorem expect_low (k : Fin (m + 2)) (R : Dbl X → ℝ) (x : Dbl X) :
    𝔼 v : Bool → X k, R (Function.update x k fun _ => v false) =
      𝔼 a : X k, R (Function.update x k fun _ => a) := by
  have h := expect_bool_fun (fun a => R (Function.update x k fun _ => a)) (fun _ : X k => (1 : ℝ))
  simp only [mul_one, Fintype.expect_const] at h
  exact h

private theorem expect_mul_low (k : Fin (m + 2)) {W R : Dbl X → ℝ} (hW : IsFree k W)
    (hR : IsLow k R) :
    𝔼 x, W x * R x = 𝔼 x, W x * 𝔼 a : X k, R (Function.update x k fun _ => a) := by
  calc 𝔼 x, W x * R x
      = 𝔼 x : Dbl X, 𝔼 v : Bool → X k, W (Function.update x k v) * R (Function.update x k v) :=
        (expect_update k fun x => W x * R x).symm
    _ = 𝔼 x : Dbl X, W x * 𝔼 a : X k, R (Function.update x k fun _ => a) := by
        refine Finset.expect_congr rfl fun x _ => ?_
        rw [← expect_low k R x, Finset.mul_expect]
        exact Finset.expect_congr rfl fun v _ => by rw [hW x v, hR x v]

private theorem expect_mul_low_flip (k : Fin (m + 2)) {W R : Dbl X → ℝ} (hW : IsFree k W)
    (hR : IsLow k R) :
    𝔼 x, W x * R x * R (flipAt (single k) x) =
      𝔼 x, W x * (𝔼 a : X k, R (Function.update x k fun _ => a)) ^ 2 := by
  calc 𝔼 x, W x * R x * R (flipAt (single k) x)
      = 𝔼 x : Dbl X, 𝔼 v : Bool → X k, W (Function.update x k v) * R (Function.update x k v) *
          R (flipAt (single k) (Function.update x k v)) :=
        (expect_update k fun x => W x * R x * R (flipAt (single k) x)).symm
    _ = 𝔼 x : Dbl X, W x * (𝔼 a : X k, R (Function.update x k fun _ => a)) ^ 2 := by
        refine Finset.expect_congr rfl fun x _ => ?_
        have h := expect_bool_fun (fun a => R (Function.update x k fun _ => a))
          (fun a => R (Function.update x k fun _ => a))
        rw [sq, ← h, Finset.mul_expect]
        refine Finset.expect_congr rfl fun v _ => ?_
        rw [flipAt_single_update, hW x v, hR x v, hR x (fun b => v (!b))]
        simp only [Bool.not_false]
        ring

private theorem cs_step (k : Fin (m + 2)) {W W' R : Dbl X → ℝ} (hW0 : ∀ x, 0 ≤ W x)
    (hWW' : ∀ x, W x ≤ W' x) (hWf : IsFree k W) (hW'f : IsFree k W') (hR : IsLow k R) :
    (𝔼 x, W x * R x) ^ 2 ≤ (𝔼 x, W' x) * 𝔼 x, W' x * R x * R (flipAt (single k) x) := by
  rw [expect_mul_low k hWf hR, expect_mul_low_flip k hW'f hR]
  exact weighted_cs W W' _ hW0 hWW'

private theorem flip_nonneg (k : Fin (m + 2)) {W R : Dbl X → ℝ} (hW0 : ∀ x, 0 ≤ W x)
    (hWf : IsFree k W) (hR : IsLow k R) :
    0 ≤ 𝔼 x, W x * R x * R (flipAt (single k) x) := by
  rw [expect_mul_low_flip k hWf hR]
  exact Finset.expect_nonneg fun x _ => mul_nonneg (hW0 x) (sq_nonneg _)

end Doubled

/-! ### The Cauchy–Schwarz iteration -/

section Iteration

variable {m : ℕ} {X : Fin (m + 2) → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

/-- The expression reached once the coordinates `j₀.succAbove i`, `i ∈ D`, are doubled. -/
private noncomputable def stage (j₀ : Fin (m + 2)) (B : Dbl X → ℝ)
    (S M : Fin (m + 1) → Dbl X → ℝ) (D : Finset (Fin (m + 1))) : ℝ :=
  𝔼 x : Dbl X, dblSet (D.image j₀.succAbove) B x *
    (∏ i ∈ D, dblSet ((D.erase i).image j₀.succAbove) (M i) x) *
    ∏ i ∈ univ \ D, dblSet (D.image j₀.succAbove) (S i) x

private theorem succAbove_notMem_image (j₀ : Fin (m + 2)) {D : Finset (Fin (m + 1))}
    {k : Fin (m + 1)} (hk : k ∉ D) : j₀.succAbove k ∉ D.image j₀.succAbove := by
  rw [Finset.mem_image]
  rintro ⟨a, ha, hak⟩
  exact hk (Fin.succAbove_right_injective hak ▸ ha)

private theorem stage_step (j₀ : Fin (m + 2)) {B : Dbl X → ℝ} {S M : Fin (m + 1) → Dbl X → ℝ}
    (hB : ∀ i, IsLow (j₀.succAbove i) B) (hS0 : ∀ i x, 0 ≤ S i x) (hSM : ∀ i x, S i x ≤ M i x)
    (hSf : ∀ i, IsFree (j₀.succAbove i) (S i)) (hMf : ∀ i, IsFree (j₀.succAbove i) (M i))
    (hSl : ∀ i i', i' ≠ i → IsLow (j₀.succAbove i') (S i))
    (hMl : ∀ i i', i' ≠ i → IsLow (j₀.succAbove i') (M i))
    {D : Finset (Fin (m + 1))} {k : Fin (m + 1)} (hk : k ∉ D) :
    stage j₀ B S M D ^ 2 ≤
        (𝔼 x : Dbl X, dblSet (D.image j₀.succAbove) (M k) x) * stage j₀ B S M (insert k D) ∧
      0 ≤ stage j₀ B S M (insert k D) := by
  have hck := succAbove_notMem_image j₀ hk
  have hkD : k ∈ univ \ D := by simp [hk]
  set c := j₀.succAbove with hc
  set Dc := D.image c with hDc
  set R : Dbl X → ℝ := fun x => dblSet Dc B x * (∏ i ∈ D, dblSet ((D.erase i).image c) (M i) x) *
    ∏ i ∈ (univ \ D).erase k, dblSet Dc (S i) x with hR
  have h1 : stage j₀ B S M D = 𝔼 x, dblSet Dc (S k) x * R x := by
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [← Finset.mul_prod_erase (univ \ D) _ hkD]
    simp only [R]
    ring
  have hins : ∀ i ∈ D, ((insert k D).erase i).image c = insert (c k) ((D.erase i).image c) := by
    intro i hi
    have hik : k ≠ i := fun h => hk (h ▸ hi)
    rw [Finset.erase_insert_of_ne hik, Finset.image_insert]
  have hck' : ∀ i ∈ D, c k ∉ (D.erase i).image c := fun i _ =>
    succAbove_notMem_image j₀ (fun h => hk (Finset.mem_of_mem_erase h))
  have h2 : stage j₀ B S M (insert k D) =
      𝔼 x, dblSet Dc (M k) x * R x * R (flipAt (single (c k)) x) := by
    refine Finset.expect_congr rfl fun x _ => ?_
    have e1 : (insert k D).image c = insert (c k) Dc := Finset.image_insert _ _ _
    rw [e1, Finset.prod_insert hk, Finset.erase_insert hk, Finset.sdiff_insert,
      dblSet_insert hck]
    rw [Finset.prod_congr rfl fun i hi => by rw [hins i hi, dblSet_insert (hck' i hi)],
      Finset.prod_congr rfl fun i _ => dblSet_insert hck _ x, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib]
    simp only [R]
    ring
  have hW0 : ∀ x, 0 ≤ dblSet Dc (S k) x := fun x => Finset.prod_nonneg fun ω _ => hS0 k _
  have hWW' : ∀ x, dblSet Dc (S k) x ≤ dblSet Dc (M k) x := fun x =>
    Finset.prod_le_prod₀ (fun ω _ => hS0 k _) fun ω _ => hSM k _
  have hRl : IsLow (c k) R := by
    refine IsLow.mul (IsLow.mul ((hB k).dbl hck) ?_) ?_
    · exact IsLow.prod D fun i hi => (hMl i k fun h => hk (h ▸ hi)).dbl (hck' i hi)
    · exact IsLow.prod _ fun i hi => (hSl i k (Finset.ne_of_mem_erase hi).symm).dbl hck
  rw [h1, h2]
  exact ⟨cs_step (c k) hW0 hWW' ((hSf k).dbl hck) ((hMf k).dbl hck) hRl,
    flip_nonneg (c k) (fun x => (hW0 x).trans (hWW' x)) ((hMf k).dbl hck) hRl⟩

/-- The Cauchy–Schwarz iteration over all the coordinates other than `j₀`. -/
private theorem stage_iterate (j₀ : Fin (m + 2)) {B : Dbl X → ℝ} {S M : Fin (m + 1) → Dbl X → ℝ}
    (hB : ∀ i, IsLow (j₀.succAbove i) B) (hS0 : ∀ i x, 0 ≤ S i x) (hSM : ∀ i x, S i x ≤ M i x)
    (hSf : ∀ i, IsFree (j₀.succAbove i) (S i)) (hMf : ∀ i, IsFree (j₀.succAbove i) (M i))
    (hSl : ∀ i i', i' ≠ i → IsLow (j₀.succAbove i') (S i))
    (hMl : ∀ i i', i' ≠ i → IsLow (j₀.succAbove i') (M i)) {A : ℝ}
    (hA : ∀ (D : Finset (Fin (m + 1))) (k : Fin (m + 1)), k ∉ D →
      𝔼 x : Dbl X, dblSet (D.image j₀.succAbove) (M k) x ≤ A) (D : Finset (Fin (m + 1))) :
    |stage j₀ B S M ∅| ^ (2 ^ D.card) ≤ A ^ (2 ^ D.card - 1) * |stage j₀ B S M D| := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert k D hk ih =>
    obtain ⟨hsq, hnn⟩ := stage_step j₀ hB hS0 hSM hSf hMf hSl hMl hk
    have hexp : 2 ^ (D.card + 1) - 1 = (2 ^ D.card - 1) * 2 + 1 := by
      have := Nat.one_le_two_pow (n := D.card)
      rw [pow_succ]
      omega
    have e1 : |stage j₀ B S M ∅| ^ 2 ^ (D.card + 1) = (|stage j₀ B S M ∅| ^ 2 ^ D.card) ^ 2 := by
      rw [pow_succ, pow_mul]
    have e2 : A ^ ((2 ^ D.card - 1) * 2 + 1) = (A ^ (2 ^ D.card - 1)) ^ 2 * A := by
      rw [pow_succ, pow_mul]
    rw [Finset.card_insert_of_notMem hk, hexp, e1, e2, abs_of_nonneg hnn]
    calc (|stage j₀ B S M ∅| ^ 2 ^ D.card) ^ 2
        ≤ (A ^ (2 ^ D.card - 1) * |stage j₀ B S M D|) ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
      _ = (A ^ (2 ^ D.card - 1)) ^ 2 * stage j₀ B S M D ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ (A ^ (2 ^ D.card - 1)) ^ 2 * (A * stage j₀ B S M (insert k D)) :=
          mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_right (hA D k hk) hnn))
            (by positivity)
      _ = (A ^ (2 ^ D.card - 1)) ^ 2 * A * stage j₀ B S M (insert k D) := by ring

end Iteration

/-! ### The linear forms condition on the doubled space -/

section LinearForms

variable {m : ℕ} {X : Fin (m + 2) → Type*}

private theorem isLow_of_pt (k : Fin (m + 2)) (F : (∀ k, X k) → ℝ) {ω : Fin (m + 2) → Bool}
    (hω : ω k = false) : IsLow k (fun x : Dbl X => F (pt x ω)) := fun x v => by
  simp only [pt_update, hω]

private theorem isFree_of_pt (k : Fin (m + 2)) (F : (∀ k, X k) → ℝ) (ω : Fin (m + 2) → Bool)
    (hF : ∀ a c, F (Function.update a k c) = F a) : IsFree k (fun x : Dbl X => F (pt x ω)) :=
  fun x v => by simp only [pt_update, hF]

private theorem IsFree.prod {k : Fin (m + 2)} {ι : Type*} (s : Finset ι) {F : ι → Dbl X → ℝ}
    (hF : ∀ i ∈ s, IsFree k (F i)) : IsFree k (fun x => ∏ i ∈ s, F i x) := fun x v =>
  Finset.prod_congr rfl fun i hi => hF i hi x v

private theorem cube_disjoint {D : Finset (Fin (m + 2))} {k : Fin (m + 2)} (hk : k ∉ D) :
    Disjoint (cube D) ((cube D).image (fun ω i => xor (ω i) (single k i))) := by
  rw [Finset.disjoint_left]
  intro ω hω hω'
  obtain ⟨ω', hω'', rfl⟩ := Finset.mem_image.mp hω'
  have h1 := mem_cube.mp hω k hk
  have h2 := mem_cube.mp hω'' k hk
  simp [single, h2] at h1

private theorem cube_injOn (D : Finset (Fin (m + 2))) (k : Fin (m + 2)) :
    Set.InjOn (fun ω i => xor (ω i) (single k i)) (cube D : Set (Fin (m + 2) → Bool)) := by
  intro a _ b _ hab
  funext i
  have := congrFun hab i
  by_cases hik : i = k <;> simp_all [single]

private theorem card_cube (D : Finset (Fin (m + 2))) : (cube D).card = 2 ^ D.card := by
  induction D using Finset.induction_on with
  | empty =>
    have : cube (∅ : Finset (Fin (m + 2))) = {fun _ => false} := by
      ext ω
      simp only [mem_cube, Finset.notMem_empty, not_false_eq_true, forall_const,
        Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h k => by rw [h]⟩
    simp [this]
  | insert k D hk ih =>
    rw [cube_insert hk, Finset.card_union_of_disjoint (cube_disjoint hk),
      Finset.card_image_of_injOn (cube_injOn D k), ih, Finset.card_insert_of_notMem hk, pow_succ]
    ring

variable [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

/-- The linear forms condition for products over sets of bit patterns. -/
private theorem lf_general {ν : ∀ j : Fin (m + 2), Face X j → ℝ} {η : ℝ}
    (hν : IsLinearFormsPseudorandom ν η) (T : Fin (m + 2) → Finset (Fin (m + 2) → Bool))
    (hT : ∀ j, ∀ ω ∈ T j, ω j = false) :
    |(𝔼 x : Dbl X, ∏ j, ∏ ω ∈ T j, ν j (Fin.removeNth j (pt x ω))) - 1| ≤ η := by
  have hx : ∀ x : Dbl X, (∏ j, ∏ ω ∈ T j, ν j (Fin.removeNth j (pt x ω))) =
      ∏ j, ∏ ω' : Fin (m + 1) → Bool,
        if decide (ω' ∈ (T j).image (fun ω i => ω (j.succAbove i))) then
          ν j (fun i => x (j.succAbove i) (ω' i)) else 1 := by
    intro x
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [decide_eq_true_eq]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_image]
    · rfl
    · intro a ha b hb hab
      funext k
      by_cases hk : k = j
      · subst hk
        rw [hT _ _ ha, hT _ _ hb]
      · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hk
        exact congrFun hab p
  rw [Finset.expect_congr rfl fun x _ => hx x]
  exact hν.2 _

/-- Expanding `∏ (ν - 1)` against the linear forms condition. -/
private theorem final_bound {ν : ∀ j : Fin (m + 2), Face X j → ℝ} {η : ℝ}
    (hν : IsLinearFormsPseudorandom ν η) (j₀ : Fin (m + 2)) (C : Finset (Fin (m + 2) → Bool))
    (hCne : C.Nonempty) (hC : ∀ ω ∈ C, ω j₀ = false)
    (T : Fin (m + 2) → Finset (Fin (m + 2) → Bool)) (hT0 : T j₀ = ∅)
    (hT : ∀ j, ∀ ω ∈ T j, ω j = false) :
    |𝔼 x : Dbl X, (∏ ω ∈ C, (ν j₀ (Fin.removeNth j₀ (pt x ω)) - 1)) *
        ∏ j, ∏ ω ∈ T j, ν j (Fin.removeNth j (pt x ω))| ≤ 2 ^ C.card * η := by
  have hexp : ∀ x : Dbl X, (∏ ω ∈ C, (ν j₀ (Fin.removeNth j₀ (pt x ω)) - 1)) *
      ∏ j, ∏ ω ∈ T j, ν j (Fin.removeNth j (pt x ω)) =
        ∑ S ∈ C.powerset, (-1 : ℝ) ^ S.card * ((∏ ω ∈ C \ S, ν j₀ (Fin.removeNth j₀ (pt x ω))) *
          ∏ j, ∏ ω ∈ T j, ν j (Fin.removeNth j (pt x ω))) := by
    intro x
    have h := Finset.prod_add (fun _ => (-1 : ℝ)) (fun ω => ν j₀ (Fin.removeNth j₀ (pt x ω))) C
    simp only [Finset.prod_const] at h
    rw [Finset.prod_congr rfl fun ω _ => sub_eq_neg_add (ν j₀ (Fin.removeNth j₀ (pt x ω))) 1, h,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun S _ => by ring
  have hupd : ∀ (S : Finset (Fin (m + 2) → Bool)) (x : Dbl X),
      (∏ ω ∈ S, ν j₀ (Fin.removeNth j₀ (pt x ω))) * ∏ j, ∏ ω ∈ T j, ν j (Fin.removeNth j (pt x ω)) =
        ∏ j, ∏ ω ∈ Function.update T j₀ S j, ν j (Fin.removeNth j (pt x ω)) := by
    intro S x
    rw [← Finset.mul_prod_erase univ _ (mem_univ j₀), ← Finset.mul_prod_erase univ _ (mem_univ j₀),
      hT0, Function.update_self, Finset.prod_empty, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hterm : ∀ S ∈ C.powerset, |(𝔼 x : Dbl X, (∏ ω ∈ C \ S, ν j₀ (Fin.removeNth j₀ (pt x ω))) *
      ∏ j, ∏ ω ∈ T j, ν j (Fin.removeNth j (pt x ω))) - 1| ≤ η := by
    intro S _
    rw [Finset.expect_congr rfl fun x _ => hupd (C \ S) x]
    refine lf_general hν _ fun j ω hω => ?_
    by_cases hj : j = j₀
    · subst hj
      rw [Function.update_self] at hω
      exact hC ω (Finset.sdiff_subset hω)
    · rw [Function.update_of_ne hj] at hω
      exact hT j ω hω
  have hsum0 : ∑ S ∈ C.powerset, (-1 : ℝ) ^ S.card = 0 := by
    have h := Finset.sum_powerset_neg_one_pow_card (x := C)
    rw [ite_eq_right hCne.ne_empty] at h
    exact_mod_cast h
  rw [Finset.expect_congr rfl fun x _ => hexp x, Finset.expect_sum_comm]
  simp_rw [← Finset.mul_expect]
  have hsplit : ∑ S ∈ C.powerset, (-1 : ℝ) ^ S.card * (𝔼 x : Dbl X,
      (∏ ω ∈ C \ S, ν j₀ (Fin.removeNth j₀ (pt x ω))) *
        ∏ j, ∏ ω ∈ T j, ν j (Fin.removeNth j (pt x ω))) =
      ∑ S ∈ C.powerset, (-1 : ℝ) ^ S.card * ((𝔼 x : Dbl X,
        (∏ ω ∈ C \ S, ν j₀ (Fin.removeNth j₀ (pt x ω))) *
          ∏ j, ∏ ω ∈ T j, ν j (Fin.removeNth j (pt x ω))) - 1) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one, hsum0, sub_zero]
  rw [hsplit]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ S ∈ C.powerset, |(-1 : ℝ) ^ S.card * ((𝔼 x : Dbl X,
        (∏ ω ∈ C \ S, ν j₀ (Fin.removeNth j₀ (pt x ω))) *
          ∏ j, ∏ ω ∈ T j, ν j (Fin.removeNth j (pt x ω))) - 1)|
      ≤ ∑ _S ∈ C.powerset, η := Finset.sum_le_sum fun S hS => by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hterm S hS
    _ = 2 ^ C.card * η := by rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; norm_num

/-- Joining two vertex tuples into a doubled one. -/
private def join (a b : ∀ k, X k) : Dbl X := fun k c => if c then b k else a k

omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
private theorem pt_join_zero (a b : ∀ k, X k) : pt (join a b) (fun _ => false) = a := rfl

omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
private theorem pt_join (a b : ∀ k, X k) (ω : Fin (m + 2) → Bool) :
    pt (join a b) ω = fun k => if ω k then b k else a k := rfl

omit [∀ i, Nonempty (X i)] in
private theorem expect_dbl (Φ : Dbl X → ℝ) :
    𝔼 x : Dbl X, Φ x = 𝔼 a : ∀ k, X k, 𝔼 b : ∀ k, X k, Φ (join a b) := by
  let e : Dbl X ≃ (∀ k, X k) × (∀ k, X k) :=
    { toFun := fun x => (pt x fun _ => false, pt x fun _ => true)
      invFun := fun p => join p.1 p.2
      left_inv := fun x => by
        funext k c
        cases c <;> rfl
      right_inv := fun p => rfl }
  rw [← expect_prod_mk (fun a b => Φ (join a b))]
  exact Fintype.expect_equiv e _ _ fun x => congrArg Φ (by funext k c; cases c <;> rfl)

private theorem expect_pt_zero (F : (∀ k, X k) → ℝ) :
    𝔼 x : Dbl X, F (pt x fun _ => false) = 𝔼 a : ∀ k, X k, F a := by
  rw [expect_dbl]
  simp only [pt_join_zero, Fintype.expect_const]

omit [∀ i, Nonempty (X i)] in
private theorem expect_insertNth (j : Fin (m + 2)) (F : (∀ k, X k) → ℝ) :
    𝔼 a : ∀ k, X k, F a = 𝔼 z : X j, 𝔼 y : Face X j, F (Fin.insertNth j z y) := by
  rw [← expect_prod_mk (fun z y => F (Fin.insertNth j z y))]
  exact Fintype.expect_equiv (Fin.insertNthEquiv X j).symm _ _ fun a => by simp

end LinearForms

/-! ### Lemma 6.3 and the dense counting lemma -/

section Counting

variable {m : ℕ} {X : Fin (m + 2) → Type*}
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]

omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)] in
omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)] in
private theorem pt_flipAt_zero (ω : Fin (m + 2) → Bool) (x : Dbl X) :
    pt (flipAt ω x) (fun _ => false) = pt x ω := by
  funext k
  simp [pt, flipAt]

omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)] in
private theorem mem_cube_image_succAbove (j₀ : Fin (m + 2)) {ω : Fin (m + 2) → Bool} :
    ω ∈ cube (univ.image j₀.succAbove) ↔ ω j₀ = false := by
  rw [mem_cube]
  constructor
  · intro h
    exact h j₀ (by simp)
  · intro h k hk
    by_cases hkj : k = j₀
    · subst hkj
      exact h
    · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hkj
      exact absurd (Finset.mem_image_of_mem _ (mem_univ p)) hk

omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)] in
private theorem card_cube_image_succAbove (j₀ : Fin (m + 2)) :
    (cube (univ.image j₀.succAbove)).card = 2 ^ (m + 1) := by
  rw [card_cube, Finset.card_image_of_injective _ Fin.succAbove_right_injective, Finset.card_univ,
    Fintype.card_fin]

private theorem gcs_cut {ν : ∀ j : Fin (m + 2), Face X j → ℝ} {η : ℝ}
    (hν : IsLinearFormsPseudorandom ν η) (j : Fin (m + 2))
    (A : (i : Fin (m + 1)) → Finset (Sub X j i)) :
    |cutAvg (fun y => ν j y - 1) A| ^ (2 ^ (m + 1)) ≤ 2 ^ (2 ^ (m + 1)) * η := by
  set B : Dbl X → ℝ := fun x => ν j (Fin.removeNth j (pt x fun _ => false)) - 1 with hB
  set S : Fin (m + 1) → Dbl X → ℝ := fun i x =>
    if (fun p => Fin.removeNth j (pt x fun _ => false) (i.succAbove p)) ∈ A i then 1 else 0 with hS
  have hSfree : ∀ i, IsFree (j.succAbove i) (S i) := by
    intro i
    refine isFree_of_pt (j.succAbove i)
      (fun a => if (fun p => Fin.removeNth j a (i.succAbove p)) ∈ A i then (1 : ℝ) else 0) _ ?_
    intro a z
    have e : (fun p => Fin.removeNth j (Function.update a (j.succAbove i) z) (i.succAbove p)) =
        fun p => Fin.removeNth j a (i.succAbove p) := by
      funext p
      rw [show Fin.removeNth j (Function.update a (j.succAbove i) z) =
          Function.update (Fin.removeNth j a) i z from Fin.removeNth_update_succAbove j i z a,
        Function.update_of_ne (Fin.succAbove_ne i p)]
    simp only [e]
  have hiter := stage_iterate (M := fun _ _ => (1 : ℝ)) (A := 1) j
    (fun i => isLow_of_pt (j.succAbove i) (fun a => ν j (Fin.removeNth j a) - 1)
      (ω := fun _ => false) rfl)
    (fun i x => by simp only [S]; split_ifs <;> norm_num)
    (fun i x => by simp only [S]; split_ifs <;> norm_num)
    hSfree (fun i x v => rfl)
    (fun i i' _ => isLow_of_pt (j.succAbove i')
      (fun a => if (fun p => Fin.removeNth j a (i.succAbove p)) ∈ A i then (1 : ℝ) else 0)
      (ω := fun _ => false) rfl)
    (fun i i' _ x v => rfl)
    (fun D k _ => by simp [dblSet]) univ
  rw [Finset.card_univ, Fintype.card_fin, one_pow, one_mul] at hiter
  have h0 : stage j B S (fun _ _ => (1 : ℝ)) ∅ = cutAvg (fun y => ν j y - 1) A := by
    simp only [stage, Finset.image_empty, dblSet_empty, Finset.prod_empty, mul_one,
      Finset.sdiff_empty]
    refine (expect_pt_zero (fun a => (ν j (Fin.removeNth j a) - 1) *
      ∏ i, if (fun p => Fin.removeNth j a (i.succAbove p)) ∈ A i then (1 : ℝ) else 0)).trans ?_
    rw [expect_insertNth j]
    simp only [Fin.removeNth_insertNth, Fintype.expect_const]
    rfl
  have h1 : stage j B S (fun _ _ => (1 : ℝ)) univ =
      𝔼 x : Dbl X, (∏ ω ∈ cube (univ.image j.succAbove), (ν j (Fin.removeNth j (pt x ω)) - 1)) *
        ∏ j', ∏ ω ∈ (fun _ => (∅ : Finset (Fin (m + 2) → Bool))) j',
          ν j' (Fin.removeNth j' (pt x ω)) := by
    simp only [stage, Finset.sdiff_self, Finset.prod_empty, mul_one, dblSet, B,
      Finset.prod_const_one, pt_flipAt_zero, Finset.prod_const_one]
  rw [h0] at hiter
  refine hiter.trans ?_
  rw [h1]
  have hfin := final_bound hν j (cube (univ.image j.succAbove)) ⟨fun _ => false,
    (mem_cube_image_succAbove j).mpr rfl⟩ (fun ω hω => (mem_cube_image_succAbove j).mp hω)
    (fun _ => ∅) rfl (fun _ _ h => absurd h (Finset.notMem_empty _))
  rwa [card_cube_image_succAbove] at hfin

/-- **Lemma 6.3** of Conlon–Fox–Zhao: the linear forms condition makes `ν j - 1` small in cut
norm. Quantitatively, if `ν` satisfies the linear forms condition with error `η ≥ 0`, then
`faceCutNorm (fun y => ν j y - 1) ^ (2 ^ (m + 1)) ≤ 2 ^ (2 ^ (m + 1)) * η` for every face `j`. -/
public theorem faceCutNorm_sub_one_pow_le {ν : ∀ j : Fin (m + 2), Face X j → ℝ} {η : ℝ}
    (hν : IsLinearFormsPseudorandom ν η) (hη : 0 ≤ η) (j : Fin (m + 2)) :
    faceCutNorm (fun y => ν j y - 1) ^ (2 ^ (m + 1)) ≤ (2 ^ (2 ^ (m + 1)) : ℝ) * η := by
  have _h := hη
  obtain ⟨A, hA⟩ := exists_faceCutNorm_eq (fun y => ν j y - 1)
  rw [hA]
  exact gcs_cut hν j A

/-- The cut norm bounds averages against `[0, 1]`-valued functions of the other faces. -/
private theorem cut_bound_V (j : Fin (m + 2)) (D : Face X j → ℝ)
    (w : Fin (m + 1) → (∀ k, X k) → ℝ) (hw : ∀ i a, 0 ≤ w i a ∧ w i a ≤ 1)
    (hwf : ∀ i a c, w i (Function.update a (j.succAbove i) c) = w i a) :
    |𝔼 a : ∀ k, X k, D (Fin.removeNth j a) * ∏ i, w i a| ≤ faceCutNorm D := by
  rw [expect_insertNth j]
  refine (Finset.abs_expect_le _ _).trans ?_
  refine (Finset.expect_le_expect fun z _ => ?_).trans (Fintype.expect_const (faceCutNorm D)).le
  have key := faceCutNorm_bound_of_unit_interval D
    (fun i u => w i (Fin.insertNth j z (Fin.insertNth i (Classical.arbitrary _) u)))
    (fun i u => hw i _)
  have e : ∀ y : Face X j,
      D (Fin.removeNth j (Fin.insertNth j z y)) * ∏ i, w i (Fin.insertNth j z y) =
      D y * ∏ i, w i (Fin.insertNth j z
        (Fin.insertNth i (Classical.arbitrary _) (fun p => y (i.succAbove p)))) := by
    intro y
    rw [Fin.removeNth_insertNth]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    change w i (Fin.insertNth j z y) =
      w i (Fin.insertNth j z (Fin.insertNth i _ (Fin.removeNth i y)))
    rw [Fin.insertNth_removeNth, Fin.insertNth_update, hwf]
  rw [Finset.expect_congr rfl fun y _ => e y]
  exact key

/-- The dense simplex counting lemma (Conlon–Fox–Zhao, Proposition 6.1). -/
private theorem dense_counting (g gd : ∀ j : Fin (m + 2), Face X j → ℝ)
    (hg : ∀ j y, 0 ≤ g j y ∧ g j y ≤ 1) (hgd : ∀ j y, 0 ≤ gd j y ∧ gd j y ≤ 1) {δ : ℝ}
    (hδ : ∀ j, faceCutNorm (fun y => g j y - gd j y) ≤ δ) :
    |(𝔼 a : ∀ k, X k, ∏ j, g j (Fin.removeNth j a)) -
        𝔼 a : ∀ k, X k, ∏ j, gd j (Fin.removeNth j a)| ≤
      (m + 2) * δ := by
  set H : ℕ → ℝ := fun t => 𝔼 a : ∀ k, X k,
    ∏ j : Fin (m + 2), (if j.val < t then gd j else g j) (Fin.removeNth j a) with hH
  have hstep : ∀ t (ht : t < m + 2), |H t - H (t + 1)| ≤ δ := by
    intro t ht
    have hval : ∀ i, ((Fin.succAbove ⟨t, ht⟩ i).val < t + 1 ↔
        (Fin.succAbove ⟨t, ht⟩ i).val < t) := by
      intro i
      have : (Fin.succAbove ⟨t, ht⟩ i).val ≠ t := fun h => Fin.succAbove_ne _ i (Fin.ext h)
      omega
    have e : H t - H (t + 1) = 𝔼 a : ∀ k, X k,
        (g ⟨t, ht⟩ (Fin.removeNth ⟨t, ht⟩ a) - gd ⟨t, ht⟩ (Fin.removeNth ⟨t, ht⟩ a)) *
          ∏ i, (if (Fin.succAbove ⟨t, ht⟩ i).val < t then gd (Fin.succAbove ⟨t, ht⟩ i)
            else g (Fin.succAbove ⟨t, ht⟩ i)) (Fin.removeNth (Fin.succAbove ⟨t, ht⟩ i) a) := by
      simp only [H]
      rw [← Finset.expect_sub_distrib]
      refine Finset.expect_congr rfl fun a _ => ?_
      rw [Fin.prod_univ_succAbove _ ⟨t, ht⟩, Fin.prod_univ_succAbove _ ⟨t, ht⟩]
      simp only [hval, lt_irrefl, lt_add_one, ite_true, ite_false]
      ring
    rw [e]
    refine (cut_bound_V ⟨t, ht⟩ (fun y => g ⟨t, ht⟩ y - gd ⟨t, ht⟩ y) _ ?_ ?_).trans (hδ _)
    · intro i a
      split_ifs
      · exact hgd _ _
      · exact hg _ _
    · intro i a c
      simp only [Fin.removeNth_update]
  have htel : ∀ t, t ≤ m + 2 → |H 0 - H t| ≤ t * δ := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h1 := hstep t (by omega)
      have h2 := ih (by omega)
      calc |H 0 - H (t + 1)| ≤ |H 0 - H t| + |H t - H (t + 1)| := abs_sub_le _ _ _
        _ ≤ t * δ + δ := add_le_add h2 h1
        _ = ((t + 1 : ℕ) : ℝ) * δ := by push_cast; ring
  have hH0 : H 0 = 𝔼 a : ∀ k, X k, ∏ j, g j (Fin.removeNth j a) := by
    simp only [H, Nat.not_lt_zero, ite_false]
  have hHm : H (m + 2) = 𝔼 a : ∀ k, X k, ∏ j, gd j (Fin.removeNth j a) := by
    simp only [H, Fin.is_lt, ite_true]
  have := htel (m + 2) le_rfl
  rw [hH0, hHm] at this
  exact_mod_cast this

end Counting

/-! ### Lemma 6.4: the strong linear forms bound -/

section StrongLinearForms

variable {m : ℕ} {X : Fin (m + 2) → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

/-- The weight induced on the face `j₀` by the other faces. -/
private noncomputable def dens (j₀ : Fin (m + 2)) (G : ∀ j, Face X j → ℝ) (y : Face X j₀) : ℝ :=
  𝔼 z : X j₀, ∏ i, G (j₀.succAbove i) (Fin.removeNth (j₀.succAbove i) (Fin.insertNth j₀ z y))

/-- The bit pattern choosing copy `b` of the class `j₀` and copy `false` elsewhere. -/
private def bit (j₀ : Fin (m + 2)) (b : Bool) : Fin (m + 2) → Bool :=
  fun k => if k = j₀ then b else false

/-- The product of the majorants of the two copies of a face. -/
private def Mfun (ν : ∀ j, Face X j → ℝ) (j₀ : Fin (m + 2)) (fl : Bool → Bool) (j : Fin (m + 2))
    (x : Dbl X) : ℝ :=
  ∏ b : Bool, if fl b then ν j (Fin.removeNth j (pt x (bit j₀ b))) else 1

/-- The bit patterns of the factors of `dblSet D (Mfun ν j₀ fl j)`. -/
private def Tset (j₀ : Fin (m + 2)) (fl : Bool → Bool) (D : Finset (Fin (m + 2))) :
    Finset (Fin (m + 2) → Bool) :=
  ((cube D) ×ˢ (univ.filter fun b => fl b = true)).image
    (fun p k => xor (p.1 k) (bit j₀ p.2 k))

omit [∀ i, Nonempty (X i)] in
private theorem expect_prod_faces (j₀ : Fin (m + 2)) (G : ∀ j, Face X j → ℝ) :
    𝔼 a : ∀ k, X k, ∏ j, G j (Fin.removeNth j a) = 𝔼 y : Face X j₀, G j₀ y * dens j₀ G y := by
  rw [expect_insertNth j₀, Finset.expect_comm]
  refine Finset.expect_congr rfl fun y _ => ?_
  rw [dens, Finset.mul_expect]
  refine Finset.expect_congr rfl fun z _ => ?_
  rw [Fin.prod_univ_succAbove _ j₀, Fin.removeNth_insertNth]

omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
private theorem pt_join_bit_true (j₀ : Fin (m + 2)) (a b : ∀ k, X k) :
    pt (join a b) (bit j₀ true) = Function.update a j₀ (b j₀) := by
  funext k
  by_cases hk : k = j₀
  · subst hk
    simp [pt_join, bit]
  · simp [pt_join, bit, hk]

omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
private theorem pt_join_bit_false (j₀ : Fin (m + 2)) (a b : ∀ k, X k) :
    pt (join a b) (bit j₀ false) = a := by
  funext k
  simp [pt_join, bit]

private theorem expect_two_copies (j₀ : Fin (m + 2)) (u : Face X j₀ → ℝ)
    (F : Bool → ∀ j, Face X j → ℝ) :
    𝔼 x : Dbl X, u (Fin.removeNth j₀ (pt x fun _ => false)) * ∏ i, ∏ b : Bool,
        F b (j₀.succAbove i) (Fin.removeNth (j₀.succAbove i) (pt x (bit j₀ b))) =
      𝔼 y : Face X j₀, u y * dens j₀ (F false) y * dens j₀ (F true) y := by
  set Ψ : (∀ k, X k) → X j₀ → ℝ := fun a z => u (Fin.removeNth j₀ a) *
    ∏ i, (F true (j₀.succAbove i) (Fin.removeNth (j₀.succAbove i) (Function.update a j₀ z)) *
      F false (j₀.succAbove i) (Fin.removeNth (j₀.succAbove i) a)) with hΨ
  calc 𝔼 x : Dbl X, u (Fin.removeNth j₀ (pt x fun _ => false)) * ∏ i, ∏ b : Bool,
        F b (j₀.succAbove i) (Fin.removeNth (j₀.succAbove i) (pt x (bit j₀ b)))
      = 𝔼 a : ∀ k, X k, 𝔼 b : ∀ k, X k, Ψ a (b j₀) := by
        rw [expect_dbl]
        refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ => ?_
        simp only [Ψ, pt_join_zero, Fintype.prod_bool, pt_join_bit_true, pt_join_bit_false]
    _ = 𝔼 a : ∀ k, X k, 𝔼 z : X j₀, Ψ a z := by
        refine Finset.expect_congr rfl fun a _ => ?_
        rw [expect_insertNth j₀ (fun b => Ψ a (b j₀))]
        simp only [Fin.insertNth_apply_same, Fintype.expect_const]
    _ = 𝔼 z₀ : X j₀, 𝔼 y : Face X j₀, 𝔼 z : X j₀, Ψ (Fin.insertNth j₀ z₀ y) z :=
        expect_insertNth j₀ (fun a => 𝔼 z : X j₀, Ψ a z)
    _ = 𝔼 y : Face X j₀, u y * dens j₀ (F false) y * dens j₀ (F true) y := by
        rw [Finset.expect_comm]
        refine Finset.expect_congr rfl fun y _ => ?_
        rw [dens, dens, mul_assoc, Fintype.expect_mul_expect, Finset.mul_expect]
        refine Finset.expect_congr rfl fun z₀ _ => ?_
        rw [Finset.mul_expect]
        refine Finset.expect_congr rfl fun z _ => ?_
        simp only [Ψ, Fin.removeNth_insertNth, Fin.update_insertNth, Finset.prod_mul_distrib]
        ring

omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
private theorem bit_eq_false {j₀ k : Fin (m + 2)} (hk : k ≠ j₀) (b : Bool) :
    bit j₀ b k = false := by
  simp [bit, hk]

omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
private theorem mem_Tset {j₀ : Fin (m + 2)} {fl : Bool → Bool} {D : Finset (Fin (m + 2))}
    {ω : Fin (m + 2) → Bool} (hω : ω ∈ Tset j₀ fl D) {k : Fin (m + 2)} (hkD : k ∉ D)
    (hk : k ≠ j₀) : ω k = false := by
  obtain ⟨⟨ω', b⟩, hp, rfl⟩ := Finset.mem_image.mp hω
  rw [Finset.mem_product] at hp
  have e : ω' k = false := mem_cube.mp hp.1 k hkD
  simp [e, bit_eq_false hk]

omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
private theorem dblSet_Mfun (ν : ∀ j, Face X j → ℝ) (j₀ : Fin (m + 2)) (fl : Bool → Bool)
    (j : Fin (m + 2)) {D : Finset (Fin (m + 2))} (hD : j₀ ∉ D) (x : Dbl X) :
    dblSet D (Mfun ν j₀ fl j) x = ∏ ω ∈ Tset j₀ fl D, ν j (Fin.removeNth j (pt x ω)) := by
  have hinj : Set.InjOn (fun (p : (Fin (m + 2) → Bool) × Bool) k => xor (p.1 k) (bit j₀ p.2 k))
      ↑((cube D) ×ˢ (univ.filter fun b => fl b = true)) := by
    rintro ⟨ω₁, b₁⟩ h₁ ⟨ω₂, b₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    have e₁ : ω₁ j₀ = false := mem_cube.mp h₁.1 j₀ hD
    have e₂ : ω₂ j₀ = false := mem_cube.mp h₂.1 j₀ hD
    have hb : b₁ = b₂ := by
      have h := congrFun heq j₀
      simpa [bit, e₁, e₂] using h
    subst hb
    refine Prod.ext (funext fun k => ?_) rfl
    have h := congrFun heq k
    by_cases hk : k = j₀
    · rw [hk]
      exact e₁.trans e₂.symm
    · simpa [bit_eq_false hk] using h
  unfold dblSet Mfun Tset
  rw [Finset.prod_image hinj, Finset.prod_product]
  refine Finset.prod_congr rfl fun ω _ => ?_
  rw [Finset.prod_filter]
  rfl

/-- The linear forms condition for products of the majorant terms. -/
private theorem lf_Mfun {ν : ∀ j, Face X j → ℝ} {η : ℝ} (hν : IsLinearFormsPseudorandom ν η)
    (j₀ : Fin (m + 2)) (fl : Fin (m + 1) → Bool → Bool) (D : Fin (m + 1) → Finset (Fin (m + 2)))
    (hD₀ : ∀ i, j₀ ∉ D i) (hD : ∀ i, j₀.succAbove i ∉ D i) :
    |(𝔼 x : Dbl X, ∏ i, dblSet (D i) (Mfun ν j₀ (fl i) (j₀.succAbove i)) x) - 1| ≤ η := by
  have h := lf_general hν (Fin.insertNth j₀ (∅ : Finset (Fin (m + 2) → Bool))
    fun i => Tset j₀ (fl i) (D i)) (by
      intro j ω hω
      by_cases hj : j = j₀
      · subst hj
        simp at hω
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [Fin.insertNth_apply_succAbove] at hω
        exact mem_Tset hω (hD i) (Fin.succAbove_ne j₀ i))
  rw [Finset.expect_congr rfl fun x _ => (Fin.prod_univ_succAbove _ j₀)] at h
  simp only [Fin.insertNth_apply_same, Finset.prod_empty, one_mul,
    Fin.insertNth_apply_succAbove] at h
  rw [Finset.expect_congr rfl fun x _ =>
    Finset.prod_congr rfl fun i _ => dblSet_Mfun ν j₀ (fl i) _ (hD₀ i) x]
  exact h

/-- **Lemma 6.4** of Conlon–Fox–Zhao: the strong linear forms bound. -/
private theorem strong_lf {ν : ∀ j, Face X j → ℝ} {η : ℝ} (hν : IsLinearFormsPseudorandom ν η)
    (j₀ : Fin (m + 2)) (F : Bool → ∀ j, Face X j → ℝ) (fl : Bool → Bool)
    (hF : ∀ b j y, 0 ≤ F b j y ∧ F b j y ≤ if fl b then ν j y else 1) :
    |𝔼 y : Face X j₀, (ν j₀ y - 1) * dens j₀ (F false) y * dens j₀ (F true) y| ^ (2 ^ (m + 1)) ≤
      (1 + η) ^ (2 ^ (m + 1) - 1) * (2 ^ (2 ^ (m + 1)) * η) := by
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hν.2 fun _ _ => false)
  have hbit : ∀ i b, bit j₀ b (j₀.succAbove i) = false :=
    fun i b => bit_eq_false (Fin.succAbove_ne j₀ i) b
  have hA : ∀ (D : Finset (Fin (m + 1))) (k : Fin (m + 1)), k ∉ D →
      𝔼 x : Dbl X, dblSet (D.image j₀.succAbove) (Mfun ν j₀ fl (j₀.succAbove k)) x ≤ 1 + η := by
    intro D k hk
    have h := lf_Mfun hν j₀ (fun i b => decide (i = k) && fl b)
      (fun i => if i = k then D.image j₀.succAbove else ∅)
      (fun i => by split_ifs <;> simp [Fin.succAbove_ne])
      (fun i => by
        split_ifs with hik
        · subst hik
          exact succAbove_notMem_image j₀ hk
        · simp)
    have e : ∀ x : Dbl X, ∏ i, dblSet (if i = k then D.image j₀.succAbove else ∅)
        (Mfun ν j₀ (fun b => decide (i = k) && fl b) (j₀.succAbove i)) x =
        dblSet (D.image j₀.succAbove) (Mfun ν j₀ fl (j₀.succAbove k)) x := by
      intro x
      rw [Finset.prod_eq_single k]
      · simp
      · intro i _ hik
        simp [hik, dblSet, Mfun]
      · intro h
        exact absurd (mem_univ k) h
    rw [Finset.expect_congr rfl fun x _ => e x] at h
    linarith [(abs_le.mp h).2]
  set B : Dbl X → ℝ := fun x => ν j₀ (Fin.removeNth j₀ (pt x fun _ => false)) - 1 with hB
  set S : Fin (m + 1) → Dbl X → ℝ := fun i x =>
    ∏ b : Bool, F b (j₀.succAbove i) (Fin.removeNth (j₀.succAbove i) (pt x (bit j₀ b))) with hS
  set M : Fin (m + 1) → Dbl X → ℝ := fun i x => Mfun ν j₀ fl (j₀.succAbove i) x with hM
  have hiter := stage_iterate (A := 1 + η) j₀ (B := B) (S := S) (M := M)
    (fun i => isLow_of_pt _ (fun a => ν j₀ (Fin.removeNth j₀ a) - 1) (ω := fun _ => false) rfl)
    (fun i x => Finset.prod_nonneg fun b _ => (hF b _ _).1)
    (fun i x => Finset.prod_le_prod₀ (fun b _ => (hF b _ _).1) fun b _ => (hF b _ _).2)
    (fun i => IsFree.prod univ fun b _ => isFree_of_pt _
      (fun a => F b (j₀.succAbove i) (Fin.removeNth (j₀.succAbove i) a)) _
      fun a z => by rw [Fin.removeNth_update])
    (fun i => IsFree.prod univ fun b _ => isFree_of_pt _
      (fun a => if fl b then ν (j₀.succAbove i) (Fin.removeNth (j₀.succAbove i) a) else 1) _
      fun a z => by rw [Fin.removeNth_update])
    (fun i i' _ => IsLow.prod univ fun b _ => isLow_of_pt _
      (fun a => F b (j₀.succAbove i) (Fin.removeNth (j₀.succAbove i) a)) (hbit i' b))
    (fun i i' _ => IsLow.prod univ fun b _ => isLow_of_pt _
      (fun a => if fl b then ν (j₀.succAbove i) (Fin.removeNth (j₀.succAbove i) a) else 1)
      (hbit i' b))
    hA univ
  rw [Finset.card_univ, Fintype.card_fin] at hiter
  have h0 : stage j₀ B S M ∅ =
      𝔼 y : Face X j₀, (ν j₀ y - 1) * dens j₀ (F false) y * dens j₀ (F true) y := by
    simp only [stage, Finset.image_empty, dblSet_empty, Finset.prod_empty, mul_one,
      Finset.sdiff_empty, hB, hS]
    exact expect_two_copies j₀ (fun y => ν j₀ y - 1) F
  have h1 : stage j₀ B S M univ = 𝔼 x : Dbl X,
      (∏ ω ∈ cube (univ.image j₀.succAbove), (ν j₀ (Fin.removeNth j₀ (pt x ω)) - 1)) *
        ∏ j, ∏ ω ∈ (Fin.insertNth (α := fun _ => Finset (Fin (m + 2) → Bool)) j₀ ∅
          fun i => Tset j₀ fl ((univ.erase i).image j₀.succAbove)) j,
            ν j (Fin.removeNth j (pt x ω)) := by
    unfold stage
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [Fin.prod_univ_succAbove _ j₀]
    simp only [Fin.insertNth_apply_same, Finset.prod_empty, one_mul,
      Fin.insertNth_apply_succAbove, Finset.sdiff_self, mul_one]
    congr 1
    · simp only [dblSet, hB, pt_flipAt_zero]
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [hM]
      exact dblSet_Mfun ν j₀ fl _ (by simp [Fin.succAbove_ne]) x
  have hfin := final_bound hν j₀ (cube (univ.image j₀.succAbove))
    ⟨fun _ => false, (mem_cube_image_succAbove j₀).mpr rfl⟩
    (fun ω hω => (mem_cube_image_succAbove j₀).mp hω)
    (Fin.insertNth (α := fun _ => Finset (Fin (m + 2) → Bool)) j₀ ∅
      fun i => Tset j₀ fl ((univ.erase i).image j₀.succAbove))
    (Fin.insertNth_apply_same _ _ _)
    (by
      intro j ω hω
      by_cases hj : j = j₀
      · subst hj
        simp at hω
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [Fin.insertNth_apply_succAbove] at hω
        exact mem_Tset hω (succAbove_notMem_image j₀ (Finset.notMem_erase i univ))
          (Fin.succAbove_ne j₀ i))
  rw [card_cube_image_succAbove] at hfin
  rw [h0] at hiter
  refine hiter.trans ?_
  rw [h1]
  exact mul_le_mul_of_nonneg_left hfin (pow_nonneg (by linarith) _)

end StrongLinearForms

/-! ### Theorem 6.5: the relative simplex counting lemma -/

section Densification

variable {m : ℕ} {X : Fin (m + 2) → Type*}
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]

omit [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)] in
private theorem dens_update (j₀ : Fin (m + 2)) (G : ∀ j, Face X j → ℝ) (w : Face X j₀ → ℝ) :
    dens j₀ (Function.update G j₀ w) = dens j₀ G := by
  funext y
  unfold dens
  refine Finset.expect_congr rfl fun z _ => Finset.prod_congr rfl fun i _ => ?_
  rw [Function.update_of_ne (Fin.succAbove_ne j₀ i)]

omit [∀ i, DecidableEq (X i)] in
private theorem lf_update_one {ν : ∀ j, Face X j → ℝ} {η : ℝ}
    (hν : IsLinearFormsPseudorandom ν η) (j₀ : Fin (m + 2)) :
    IsLinearFormsPseudorandom (Function.update ν j₀ fun _ => 1) η := by
  refine ⟨fun j y => ?_, fun e => ?_⟩
  · by_cases hj : j = j₀
    · subst hj
      simp
    · rw [Function.update_of_ne hj]
      exact hν.1 j y
  · have hx : ∀ x : (∀ i : Fin (m + 2), Bool → X i), (∏ j, ∏ ω : Fin (m + 1) → Bool,
        if e j ω then (Function.update ν j₀ fun _ => 1) j (fun i => x (j.succAbove i) (ω i))
          else 1) =
        ∏ j, ∏ ω : Fin (m + 1) → Bool, if (Function.update e j₀ fun _ => false) j ω then
          ν j (fun i => x (j.succAbove i) (ω i)) else 1 := by
      intro x
      refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun ω _ => ?_
      by_cases hj : j = j₀
      · subst hj
        simp
      · simp [Function.update_of_ne hj]
    rw [Finset.expect_congr rfl fun x _ => hx x]
    exact hν.2 _

omit [∀ i, DecidableEq (X i)] in
private theorem lf_dens_pair {ν : ∀ j, Face X j → ℝ} {η : ℝ}
    (hν : IsLinearFormsPseudorandom ν η) (j₀ : Fin (m + 2)) (fl : Bool → Bool) :
    |(𝔼 y : Face X j₀, 1 * dens j₀ (if fl false then ν else fun _ _ => 1) y *
      dens j₀ (if fl true then ν else fun _ _ => 1) y) - 1| ≤ η := by
  have h := lf_Mfun hν j₀ (fun _ => fl) (fun _ => ∅) (fun _ => Finset.notMem_empty _)
    (fun _ => Finset.notMem_empty _)
  have e : ∀ x : Dbl X, ∏ i, dblSet ∅ (Mfun ν j₀ fl (j₀.succAbove i)) x =
      1 * ∏ i, ∏ b : Bool, (if fl b then ν else fun _ _ => 1) (j₀.succAbove i)
        (Fin.removeNth (j₀.succAbove i) (pt x (bit j₀ b))) := by
    intro x
    simp only [dblSet_empty, Mfun, one_mul]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun b _ => ?_
    by_cases hb : fl b = true <;> simp [hb]
  rw [Finset.expect_congr rfl fun x _ => e x] at h
  rw [← expect_two_copies j₀ (fun _ => (1 : ℝ)) (fun b => if fl b then ν else fun _ _ => 1)]
  exact h

omit [∀ i, DecidableEq (X i)] in
private theorem lf_face {ν : ∀ j, Face X j → ℝ} {η : ℝ} (hν : IsLinearFormsPseudorandom ν η)
    (j₀ : Fin (m + 2)) : |(𝔼 y : Face X j₀, ν j₀ y) - 1| ≤ η := by
  have h := lf_general hν (Function.update (fun _ => ∅) j₀ {fun _ => false}) (by
    intro j ω hω
    by_cases hj : j = j₀
    · subst hj
      rw [Function.update_self, Finset.mem_singleton] at hω
      rw [hω]
    · rw [Function.update_of_ne hj] at hω
      exact absurd hω (Finset.notMem_empty _))
  have e : ∀ x : Dbl X, ∏ j, ∏ ω ∈ (Function.update (fun _ => ∅) j₀ {fun _ => false} :
      Fin (m + 2) → Finset (Fin (m + 2) → Bool)) j, ν j (Fin.removeNth j (pt x ω)) =
      ν j₀ (Fin.removeNth j₀ (pt x fun _ => false)) := by
    intro x
    rw [Finset.prod_eq_single j₀]
    · simp
    · intro j _ hj
      rw [Function.update_of_ne hj, Finset.prod_empty]
    · intro h
      exact absurd (mem_univ j₀) h
  rw [Finset.expect_congr rfl fun x _ => e x,
    expect_pt_zero (fun a => ν j₀ (Fin.removeNth j₀ a)), expect_insertNth j₀] at h
  simpa only [Fin.removeNth_insertNth, Fintype.expect_const] using h

omit [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)] in
private theorem abs_le_of_pow_bound {E η L : ℝ} {N : ℕ} (hN : N ≠ 0)
    (h : |E| ^ N ≤ (1 + η) ^ (N - 1) * (2 ^ N * η)) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hL : 0 ≤ L)
    (hηL : η ≤ (L / 4) ^ N) : |E| ≤ L := by
  have h1 : (1 + η) ^ (N - 1) ≤ 2 ^ N :=
    (pow_le_pow_left₀ (by linarith) (by linarith : 1 + η ≤ 2) _).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le N 1))
  have h2 : |E| ^ N ≤ L ^ N := by
    calc |E| ^ N ≤ (1 + η) ^ (N - 1) * (2 ^ N * η) := h
      _ ≤ 2 ^ N * (2 ^ N * (L / 4) ^ N) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left hηL (by positivity))
            (mul_nonneg (by positivity) hη0) (by positivity)
      _ = L ^ N := by
          rw [← mul_assoc, ← mul_pow, ← mul_pow]
          congr 1
          ring
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) hL hN).mp h2

omit [∀ i, DecidableEq (X i)] in
private theorem cut_term (j₀ : Fin (m + 2)) (D : Face X j₀ → ℝ) (gd : ∀ j, Face X j → ℝ)
    (hgd : ∀ j y, 0 ≤ gd j y ∧ gd j y ≤ 1) [∀ i, DecidableEq (X i)] :
    |𝔼 y : Face X j₀, D y * dens j₀ gd y| ≤ faceCutNorm D := by
  have e := expect_prod_faces j₀ (Function.update gd j₀ D)
  rw [Function.update_self, dens_update] at e
  rw [← e]
  have e2 : ∀ a : ∀ k, X k, ∏ j, (Function.update gd j₀ D) j (Fin.removeNth j a) =
      D (Fin.removeNth j₀ a) * ∏ i, gd (j₀.succAbove i) (Fin.removeNth (j₀.succAbove i) a) := by
    intro a
    rw [Fin.prod_univ_succAbove _ j₀, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Function.update_of_ne (Fin.succAbove_ne j₀ i)]
  rw [Finset.expect_congr rfl fun a _ => e2 a]
  exact cut_bound_V j₀ D (fun i a => gd (j₀.succAbove i) (Fin.removeNth (j₀.succAbove i) a))
    (fun i a => hgd _ _) fun i a c => by simp only [Fin.removeNth_update]

end Densification

universe u

private theorem counting_aux (m : ℕ) (s : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ η > 0, ∃ δ > 0, ∀ {X : Fin (m + 2) → Type u}
      [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
      (ν g gd : ∀ j : Fin (m + 2), Face X j → ℝ),
      IsLinearFormsPseudorandom ν η →
      (∀ j y, 0 ≤ g j y ∧ g j y ≤ ν j y) →
      (∀ j y, 0 ≤ gd j y ∧ gd j y ≤ 1) →
      (∀ j, faceCutNorm (fun y => g j y - gd j y) ≤ δ) →
      (univ.filter fun j => ¬ ∀ y, ν j y = 1).card ≤ s →
      |(𝔼 x : ∀ i, X i, ∏ j, g j (Fin.removeNth j x)) -
        (𝔼 x : ∀ i, X i, ∏ j, gd j (Fin.removeNth j x))| ≤ ε := by
  induction s with
  | zero =>
    intro ε hε
    refine ⟨1, one_pos, ε / (m + 2), by positivity, ?_⟩
    intro X _ _ _ ν g gd _ hg hgd hδ hcount
    have hν1 : ∀ j y, ν j y = 1 := by
      intro j y
      have h0 := Finset.card_eq_zero.mp (Nat.le_zero.mp hcount)
      exact (not_not.mp (Finset.filter_eq_empty_iff.mp h0 (mem_univ j))) y
    have h := dense_counting g gd (fun j y => ⟨(hg j y).1, (hg j y).2.trans (hν1 j y).le⟩) hgd hδ
    have hm : (m : ℝ) + 2 ≠ 0 := by positivity
    calc _ ≤ ((m : ℝ) + 2) * (ε / (m + 2)) := h
      _ = ε := by field_simp
  | succ s ih =>
    intro ε hε
    have hε₁pos : 0 < min ε (ε ^ 2 / 160) := lt_min hε (by positivity)
    obtain ⟨η₁, hη₁, δ₁, hδ₁, H⟩ := ih (min ε (ε ^ 2 / 160)) hε₁pos
    have hηpos : 0 < min (min 1 η₁) (min (ε ^ 2 / 240)
        (min (ε ^ 2 / 80 * (ε ^ 2 / 240)) ((ε ^ 2 / 160 / 4) ^ (2 ^ (m + 1))))) :=
      lt_min (lt_min one_pos hη₁) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    refine ⟨_, hηpos, min δ₁ (ε / 2), lt_min hδ₁ (by positivity), ?_⟩
    intro X _ _ _ ν g gd hν hg hgd hδ hcount
    set η := min (min 1 η₁) (min (ε ^ 2 / 240)
        (min (ε ^ 2 / 80 * (ε ^ 2 / 240)) ((ε ^ 2 / 160 / 4) ^ (2 ^ (m + 1))))) with hηdef
    have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have hηη₁ : η ≤ η₁ := (min_le_left _ _).trans (min_le_right _ _)
    have hηa : η ≤ ε ^ 2 / 240 := (min_le_right _ _).trans (min_le_left _ _)
    have hηb : η ≤ ε ^ 2 / 80 * (ε ^ 2 / 240) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hηc : η ≤ (ε ^ 2 / 160 / 4) ^ (2 ^ (m + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hη0 : 0 ≤ η := hηpos.le
    have hν₁ : IsLinearFormsPseudorandom ν η₁ := ⟨hν.1, fun e => (hν.2 e).trans hηη₁⟩
    have hδ₁' : ∀ j, faceCutNorm (fun y => g j y - gd j y) ≤ δ₁ :=
      fun j => (hδ j).trans (min_le_left _ _)
    have hε₁ε : min ε (ε ^ 2 / 160) ≤ ε := min_le_left _ _
    have hε₁b : min ε (ε ^ 2 / 160) ≤ ε ^ 2 / 160 := min_le_right _ _
    by_cases hall : ∀ j, ∀ y, ν j y = 1
    · have hc0 : (univ.filter fun j => ¬ ∀ y, ν j y = 1).card ≤ s := by
        rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
          fun j _ => not_not.mpr (hall j))]
        exact Nat.zero_le _
      exact (H ν g gd hν₁ hg hgd hδ₁' hc0).trans hε₁ε
    push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    have hj₀mem : j₀ ∈ univ.filter fun j => ¬ ∀ y, ν j y = 1 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
      exact hj₀
    -- the induction hypothesis, with the face `j₀` densified
    have hstar : ∀ w : Face X j₀ → ℝ, (∀ y, 0 ≤ w y ∧ w y ≤ 1) →
        |𝔼 y : Face X j₀, w y * (dens j₀ g y - dens j₀ gd y)| ≤ min ε (ε ^ 2 / 160) := by
      intro w hw
      have hcount' : (univ.filter fun j =>
          ¬ ∀ y, (Function.update ν j₀ fun _ => 1) j y = 1).card ≤ s := by
        have hsub : (univ.filter fun j => ¬ ∀ y, (Function.update ν j₀ fun _ => 1) j y = 1) ⊆
            (univ.filter fun j => ¬ ∀ y, ν j y = 1).erase j₀ := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          by_cases hjj : j = j₀
          · subst hjj
            simp at hj
          · rw [Function.update_of_ne hjj] at hj
            exact Finset.mem_erase.mpr ⟨hjj, by simpa using hj⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hj₀mem] at hle
        omega
      have h := H (Function.update ν j₀ fun _ => 1) (Function.update g j₀ w)
        (Function.update gd j₀ w) (lf_update_one hν₁ j₀)
        (fun j y => by
          by_cases hjj : j = j₀
          · subst hjj
            simpa using hw y
          · simp only [Function.update_of_ne hjj]
            exact hg j y)
        (fun j y => by
          by_cases hjj : j = j₀
          · subst hjj
            simpa using hw y
          · simp only [Function.update_of_ne hjj]
            exact hgd j y)
        (fun j => by
          by_cases hjj : j = j₀
          · subst hjj
            simp only [Function.update_self, sub_self]
            exact (faceCutNorm_le_iff _).mpr fun A => by simp [hδ₁.le]
          · simp only [Function.update_of_ne hjj]
            exact hδ₁' j)
        hcount'
      rw [expect_prod_faces j₀, expect_prod_faces j₀, Function.update_self, Function.update_self,
        dens_update, dens_update, ← Finset.expect_sub_distrib] at h
      simpa only [mul_sub] using h
    -- pointwise facts
    have hG0 : ∀ y, 0 ≤ dens j₀ g y := fun y =>
      Finset.expect_nonneg fun z _ => Finset.prod_nonneg fun i _ => (hg _ _).1
    have hGV : ∀ y, dens j₀ g y ≤ dens j₀ ν y := fun y =>
      Finset.expect_le_expect fun z _ =>
        Finset.prod_le_prod₀ (fun i _ => (hg _ _).1) fun i _ => (hg _ _).2
    have hGd0 : ∀ y, 0 ≤ dens j₀ gd y := fun y =>
      Finset.expect_nonneg fun z _ => Finset.prod_nonneg fun i _ => (hgd _ _).1
    have hGd1 : ∀ y, dens j₀ gd y ≤ 1 := fun y =>
      Finset.expect_le univ_nonempty fun z _ =>
        Finset.prod_le_one₀ (fun i _ => (hgd _ _).1) fun i _ => (hgd _ _).2
    -- the linear forms condition for the densified weight
    have hV1 : |(𝔼 y : Face X j₀, dens j₀ ν y) - 1| ≤ η := by
      have h := lf_dens_pair hν j₀ (fun b => !b)
      simpa [dens] using h
    have hV2 : |(𝔼 y : Face X j₀, dens j₀ ν y * dens j₀ ν y) - 1| ≤ η := by
      have h := lf_dens_pair hν j₀ (fun _ => true)
      simpa using h
    have hν0 := lf_face hν j₀
    have hVsq : 𝔼 y : Face X j₀, (dens j₀ ν y - 1) ^ 2 ≤ 3 * η := by
      have e : 𝔼 y : Face X j₀, (dens j₀ ν y - 1) ^ 2 =
          (𝔼 y : Face X j₀, dens j₀ ν y * dens j₀ ν y) -
            2 * (𝔼 y : Face X j₀, dens j₀ ν y) + 1 := by
        have e' : ∀ y : Face X j₀, (dens j₀ ν y - 1) ^ 2 =
            (dens j₀ ν y * dens j₀ ν y - 2 * dens j₀ ν y) + 1 := fun y => by ring
        rw [Finset.expect_congr rfl fun y _ => e' y, Finset.expect_add_distrib,
          Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const]
      rw [e]
      linarith [(abs_le.mp hV1).1, (abs_le.mp hV2).2]
    have hκ : (0 : ℝ) < ε ^ 2 / 80 := by positivity
    have hVabs : 𝔼 y : Face X j₀, |dens j₀ ν y - 1| ≤ ε ^ 2 / 80 := by
      have hpt : ∀ y : Face X j₀, 2 * (ε ^ 2 / 80) * |dens j₀ ν y - 1| ≤
          (dens j₀ ν y - 1) ^ 2 + (ε ^ 2 / 80) ^ 2 := fun y => by
        nlinarith [sq_nonneg (|dens j₀ ν y - 1| - ε ^ 2 / 80), sq_abs (dens j₀ ν y - 1)]
      have h1 : 2 * (ε ^ 2 / 80) * 𝔼 y : Face X j₀, |dens j₀ ν y - 1| ≤
          𝔼 y : Face X j₀, (dens j₀ ν y - 1) ^ 2 + (ε ^ 2 / 80) ^ 2 := by
        rw [Finset.mul_expect, ← Fintype.expect_const (ι := Face X j₀) ((ε ^ 2 / 80) ^ 2),
          ← Finset.expect_add_distrib]
        exact Finset.expect_le_expect fun y _ => hpt y
      have h2 : 2 * (ε ^ 2 / 80) * 𝔼 y : Face X j₀, |dens j₀ ν y - 1| ≤
          2 * (ε ^ 2 / 80) * (ε ^ 2 / 80) := by
        nlinarith [hVsq, hηb]
      exact le_of_mul_le_mul_left h2 (by positivity)
    -- the densified square
    have hptw : ∀ y, |(dens j₀ g y - dens j₀ gd y) * (dens j₀ g y - min (dens j₀ g y) 1)| ≤
        (dens j₀ ν y - 1) ^ 2 + 2 * |dens j₀ ν y - 1| := by
      intro y
      rcases le_or_gt (dens j₀ g y) 1 with h | h
      · rw [min_eq_left h, sub_self, mul_zero, abs_zero]
        positivity
      · rw [min_eq_right h.le]
        have h1 : 0 ≤ dens j₀ g y - dens j₀ gd y := by linarith [hGd1 y]
        have h2 : 0 ≤ dens j₀ g y - 1 := by linarith
        rw [abs_of_nonneg (mul_nonneg h1 h2),
          abs_of_nonneg (by linarith [hGV y] : (0 : ℝ) ≤ dens j₀ ν y - 1)]
        have h3 : (dens j₀ g y - dens j₀ gd y) * (dens j₀ g y - 1) ≤
            dens j₀ g y * (dens j₀ g y - 1) := by
          nlinarith [mul_nonneg (hGd0 y) h2]
        have h4 : dens j₀ g y * (dens j₀ g y - 1) ≤ dens j₀ ν y * (dens j₀ ν y - 1) := by
          nlinarith [mul_nonneg (sub_nonneg.mpr (hGV y))
            (by linarith [hGV y] : (0 : ℝ) ≤ dens j₀ ν y + dens j₀ g y - 1)]
        nlinarith [h3, h4, hGV y, h]
    have hsq : 𝔼 y : Face X j₀, (dens j₀ g y - dens j₀ gd y) ^ 2 ≤
        3 * η + 2 * (ε ^ 2 / 80) + 2 * min ε (ε ^ 2 / 160) := by
      have e : 𝔼 y : Face X j₀, (dens j₀ g y - dens j₀ gd y) ^ 2 =
          𝔼 y : Face X j₀, (dens j₀ g y - dens j₀ gd y) * (dens j₀ g y - min (dens j₀ g y) 1) +
            𝔼 y : Face X j₀, min (dens j₀ g y) 1 * (dens j₀ g y - dens j₀ gd y) -
            𝔼 y : Face X j₀, dens j₀ gd y * (dens j₀ g y - dens j₀ gd y) := by
        rw [← Finset.expect_add_distrib, ← Finset.expect_sub_distrib]
        exact Finset.expect_congr rfl fun y _ => by ring
      have h1 : 𝔼 y : Face X j₀, (dens j₀ g y - dens j₀ gd y) *
          (dens j₀ g y - min (dens j₀ g y) 1) ≤
          𝔼 y : Face X j₀, ((dens j₀ ν y - 1) ^ 2 + 2 * |dens j₀ ν y - 1|) :=
        (le_abs_self _).trans ((Finset.abs_expect_le _ _).trans
          (Finset.expect_le_expect fun y _ => hptw y))
      rw [Finset.expect_add_distrib, ← Finset.mul_expect] at h1
      have h2 := hstar (fun y => min (dens j₀ g y) 1) fun y => ⟨le_min (hG0 y) zero_le_one,
        min_le_right _ _⟩
      have h3 := hstar (dens j₀ gd) fun y => ⟨hGd0 y, hGd1 y⟩
      rw [e]
      linarith [(abs_le.mp h2).2, (abs_le.mp h3).1]
    -- the strong linear forms terms
    have hL : ∀ (F₀ F₁ : ∀ j, Face X j → ℝ) (f₀ f₁ : Bool),
        (∀ j y, 0 ≤ F₀ j y ∧ F₀ j y ≤ if f₀ then ν j y else 1) →
        (∀ j y, 0 ≤ F₁ j y ∧ F₁ j y ≤ if f₁ then ν j y else 1) →
        |𝔼 y : Face X j₀, (ν j₀ y - 1) * dens j₀ F₀ y * dens j₀ F₁ y| ≤ ε ^ 2 / 160 := by
      intro F₀ F₁ f₀ f₁ h₀ h₁
      have h : |𝔼 y : Face X j₀, (ν j₀ y - 1) * dens j₀ F₀ y * dens j₀ F₁ y| ^ (2 ^ (m + 1)) ≤
          (1 + η) ^ (2 ^ (m + 1) - 1) * (2 ^ (2 ^ (m + 1)) * η) :=
        strong_lf hν j₀ (fun b => if b then F₁ else F₀) (fun b => if b then f₁ else f₀)
          (fun b j y => by
            cases b
            · exact h₀ j y
            · exact h₁ j y)
      exact abs_le_of_pow_bound (by positivity) h hη0 hη1 (by positivity) hηc
    have hgν : ∀ j y, 0 ≤ g j y ∧ g j y ≤ if true then ν j y else 1 := fun j y => hg j y
    have hgd1 : ∀ j y, 0 ≤ gd j y ∧ gd j y ≤ if false then ν j y else 1 := fun j y => hgd j y
    have hs1 := hL g g true true hgν hgν
    have hs2 := hL g gd true false hgν hgd1
    have hs3 := hL gd gd false false hgd1 hgd1
    have hnusq : 𝔼 y : Face X j₀, ν j₀ y * (dens j₀ g y - dens j₀ gd y) ^ 2 ≤
        4 * (ε ^ 2 / 160) + (3 * η + 2 * (ε ^ 2 / 80) + 2 * min ε (ε ^ 2 / 160)) := by
      have e : 𝔼 y : Face X j₀, ν j₀ y * (dens j₀ g y - dens j₀ gd y) ^ 2 =
          (𝔼 y : Face X j₀, (ν j₀ y - 1) * dens j₀ g y * dens j₀ g y) -
            2 * (𝔼 y : Face X j₀, (ν j₀ y - 1) * dens j₀ g y * dens j₀ gd y) +
            (𝔼 y : Face X j₀, (ν j₀ y - 1) * dens j₀ gd y * dens j₀ gd y) +
            𝔼 y : Face X j₀, (dens j₀ g y - dens j₀ gd y) ^ 2 := by
        rw [Finset.mul_expect, ← Finset.expect_sub_distrib, ← Finset.expect_add_distrib,
          ← Finset.expect_add_distrib]
        exact Finset.expect_congr rfl fun y _ => by ring
      rw [e]
      linarith [(abs_le.mp hs1).2, (abs_le.mp hs2).1, (abs_le.mp hs3).2]
    -- the two terms of the difference
    have hT1 : |𝔼 y : Face X j₀, g j₀ y * (dens j₀ g y - dens j₀ gd y)| ≤ ε / 2 := by
      have hcs := weighted_cs (g j₀) (ν j₀) (fun y => dens j₀ g y - dens j₀ gd y)
        (fun y => (hg j₀ y).1) (fun y => (hg j₀ y).2)
      have hnn : 0 ≤ 𝔼 y : Face X j₀, ν j₀ y * (dens j₀ g y - dens j₀ gd y) ^ 2 :=
        Finset.expect_nonneg fun y _ => mul_nonneg (hν.1 j₀ y) (sq_nonneg _)
      have hb : 𝔼 y : Face X j₀, ν j₀ y * (dens j₀ g y - dens j₀ gd y) ^ 2 ≤
          3 * ε ^ 2 / 40 := by
        nlinarith [hnusq, hηa, hε₁b]
      have hν0' : 𝔼 y : Face X j₀, ν j₀ y ≤ 2 := by linarith [(abs_le.mp hν0).2]
      have hsq' : (𝔼 y : Face X j₀, g j₀ y * (dens j₀ g y - dens j₀ gd y)) ^ 2 ≤ (ε / 2) ^ 2 := by
        calc _ ≤ _ := hcs
          _ ≤ 2 * (3 * ε ^ 2 / 40) := mul_le_mul hν0' hb hnn (by norm_num)
          _ ≤ (ε / 2) ^ 2 := by nlinarith [sq_nonneg ε]
      rw [← sq_abs] at hsq'
      exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).mp hsq'
    have hT2 : |𝔼 y : Face X j₀, (g j₀ y - gd j₀ y) * dens j₀ gd y| ≤ ε / 2 :=
      (cut_term j₀ (fun y => g j₀ y - gd j₀ y) gd hgd).trans ((hδ j₀).trans (min_le_right _ _))
    have hΔ : (𝔼 x : ∀ i, X i, ∏ j, g j (Fin.removeNth j x)) -
        (𝔼 x : ∀ i, X i, ∏ j, gd j (Fin.removeNth j x)) =
        𝔼 y : Face X j₀, g j₀ y * (dens j₀ g y - dens j₀ gd y) +
          𝔼 y : Face X j₀, (g j₀ y - gd j₀ y) * dens j₀ gd y := by
      rw [expect_prod_faces j₀ g, expect_prod_faces j₀ gd, ← Finset.expect_sub_distrib,
        ← Finset.expect_add_distrib]
      exact Finset.expect_congr rfl fun y _ => by ring
    rw [hΔ, abs_le]
    constructor <;> linarith [(abs_le.mp hT1).1, (abs_le.mp hT1).2, (abs_le.mp hT2).1,
      (abs_le.mp hT2).2]

/-- **Theorem 6.5** of Conlon–Fox–Zhao, the relative simplex counting lemma: if `ν` satisfies the
linear forms condition, `0 ≤ g ≤ ν`, `0 ≤ g' ≤ 1` and `g - g'` is small in cut norm on every face,
then `g` and `g'` have nearly the same simplex density.

The parameters `η > 0` and `δ > 0` depend only on `m` and `ε`: they are chosen before the vertex
classes `X` and the weights `ν`, `g` and `g'`, and work uniformly for all of them. -/
public theorem relative_simplex_counting (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∃ δ > 0, ∀ {X : Fin (m + 2) → Type*}
      [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
      (ν g g' : ∀ j : Fin (m + 2), Face X j → ℝ),
      IsLinearFormsPseudorandom ν η →
      (∀ j y, 0 ≤ g j y ∧ g j y ≤ ν j y) →
      (∀ j y, 0 ≤ g' j y ∧ g' j y ≤ 1) →
      (∀ j, faceCutNorm (fun y => g j y - g' j y) ≤ δ) →
      |(𝔼 x : ∀ i, X i, ∏ j, g j (Fin.removeNth j x)) -
        (𝔼 x : ∀ i, X i, ∏ j, g' j (Fin.removeNth j x))| ≤ ε := by
  obtain ⟨η, hη, δ, hδ, H⟩ := counting_aux m (m + 2) ε hε
  refine ⟨η, hη, δ, hδ, fun ν g g' hν hg hg' hc => H ν g g' hν hg hg' hc ?_⟩
  exact (Finset.card_filter_le _ _).trans (by simp)

end MathlibExt.Combinatorics.Additive.RelativeSimplexCounting
