/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.LinearAlgebra.Matrix.MMatrix


/-!
# Mean longevity from the fundamental matrix

Defines path weights, longevity, the fundamental matrix and its mean longevity vector.
For a nonnegative column-substochastic matrix with spectral radius below one, finite
path sums are bounded by the fundamental matrix. Their recursive equations identify
the expected longevity with its column sums.

Sources: S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell, "Interacting
effects of unobserved heterogeneity and individual stochasticity in the life history of the southern
fulmar", Journal of Animal Ecology (2018), Section 3.4.1, "Longevity and stage occupancy", Eqs.
(4) and (6), doi:10.1111/1365-2656.12752, which credits the formulas to H. Caswell,
Matrix Population Models, 2nd ed. (2001), H. Caswell, "Applications of Markov chains in demography"
(2006), and H. Caswell, "Stage, age and individual stochasticity in demography", Oikos 118 (2009).
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.FundamentalMatrixMomentsWanted

/-- **Weight of a chain path.** For the transient matrix `U`, `pathWeight U j l` is the weight
of the path from stage `j` through the living stages `l = [x_1, …, x_{k-1}]` followed by
absorption: the product of the entries `U x_{t+1} x_t` along the path times
`1 - ∑ i, U i x_{k-1}` at its last stage (`1 - ∑ i, U i j` when `l = []`). -/
def pathWeight {S : Type*} [Fintype S] [DecidableEq S] (U : Matrix S S ℝ) (j : S) :
    List S → ℝ
  | [] => 1 - ∑ i, U i j
  | x :: l => U x j * pathWeight U x l

/-- **Longevity along a path.** `longevity l = l.length + 1` is the time to absorption
along the path `l`: an individual following `l` is alive at times `0, …, l.length` and
dead from time `l.length + 1` on. -/
def longevity {S : Type*} [Fintype S] [DecidableEq S] (l : List S) : ℕ :=
  l.length + 1

/-- **Fundamental matrix** `N = (I - U)⁻¹` of the transient matrix `U` (Jenouvrier et al.
2018, Eq. (4)), with Lean's matrix inverse, which is `0` when `1 - U` is not invertible. -/
noncomputable def fundamentalMatrix {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) : Matrix S S ℝ :=
  (1 - U)⁻¹

/-- **Mean longevity vector** `η̄ᵀ = 1ᵀ N` (Jenouvrier et al. 2018, Eq. (6)): the row vector
of ones times the fundamental matrix `N`. -/
noncomputable def longMean {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) : S → ℝ :=
  Matrix.vecMul (fun _ => 1) (fundamentalMatrix U)

private theorem pathWeight_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1) (j : S) (l : List S) :
    0 ≤ pathWeight U j l := by
  induction l generalizing j with
  | nil => exact sub_nonneg.mpr (hUsub j)
  | cons x l ih => exact mul_nonneg (hU0 x j) (ih x)

private def paths {S : Type*} [Fintype S] [DecidableEq S] : ℕ → Finset (List S)
  | 0 => ∅
  | n + 1 => insert [] ((Finset.univ ×ˢ paths n).image fun p : S × List S => p.1 :: p.2)

private theorem mem_paths {S : Type*} [Fintype S] [DecidableEq S]
    (n : ℕ) (l : List S) : l ∈ paths n ↔ l.length < n := by
  induction n generalizing l with
  | zero => simp [paths]
  | succ n ih =>
    cases l with
    | nil => simp [paths]
    | cons x l => simp [paths, Finset.mem_image, ih]

private theorem sum_paths {S : Type*} [Fintype S] [DecidableEq S]
    (n : ℕ) (f : List S → ℝ) :
    ∑ l ∈ paths (n + 1), f l = f [] + ∑ x, ∑ l ∈ paths n, f (x :: l) := by
  rw [paths, Finset.sum_insert (by simp)]
  congr 1
  rw [Finset.sum_image]
  · exact Finset.sum_product _ _ _
  · intro a ha b hb h
    exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

private theorem longMean_equation {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1)
    (j : S) : longMean U j = 1 + ∑ i, U i j * longMean U i := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.isUnit_one_sub_of_spectralRadius_lt_one hρ)
  have h : Matrix.vecMul (longMean U) (1 - U) = fun _ => 1 := by
    rw [longMean, fundamentalMatrix, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]
  have hj := congrFun h j
  rw [Matrix.vecMul_sub, Matrix.vecMul_one] at hj
  simp only [Pi.sub_apply, Matrix.vecMul, dotProduct] at hj
  simpa only [mul_comm] using (eq_add_of_sub_eq hj)

private theorem path_sums_le {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (hU0 : ∀ i j, 0 ≤ U i j)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) (n : ℕ) :
    ∀ j, (∑ l ∈ paths n, pathWeight U j l) ≤ 1 ∧
      (∑ l ∈ paths n, pathWeight U j l * (longevity l : ℝ)) ≤ longMean U j := by
  have hL : ∀ j, 0 ≤ longMean U j := fun j => by
    simp only [longMean, Matrix.vecMul, dotProduct, one_mul, fundamentalMatrix]
    exact Finset.sum_nonneg fun i _ => Matrix.inv_one_sub_nonneg hU0 hρ i j
  induction n with
  | zero => intro j; simp [paths, hL j]
  | succ n ih =>
    intro j
    constructor
    · rw [sum_paths]
      simp only [pathWeight, ← Finset.mul_sum]
      have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (ih i).1 (hU0 i j)
      simp only [mul_one] at h
      linarith
    · rw [sum_paths]
      have heq : ∀ x, (∑ l ∈ paths n,
          pathWeight U j (x :: l) * (longevity (x :: l) : ℝ)) =
          U x j * ((∑ l ∈ paths n, pathWeight U x l * (longevity l : ℝ)) +
            ∑ l ∈ paths n, pathWeight U x l) := by
        intro x
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro l hl
        simp only [pathWeight, longevity, List.length_cons, Nat.cast_add, Nat.cast_one]
        ring
      simp_rw [heq]
      rw [pathWeight, longevity, List.length_nil, zero_add, Nat.cast_one, mul_one]
      have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (add_le_add (ih i).2 (ih i).1) (hU0 i j)
      calc
        _ ≤ 1 - ∑ i, U i j + ∑ i, U i j * (longMean U i + 1) := add_le_add le_rfl h
        _ = longMean U j := by
          simp_rw [mul_add, mul_one]
          rw [Finset.sum_add_distrib]
          linarith [longMean_equation U hρ j]

private theorem path_summable {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) (j : S) :
    Summable (pathWeight U j) ∧
      Summable (fun l => pathWeight U j l * (longevity l : ℝ)) := by
  have hbound : ∀ t : Finset (List S), ∃ n, t ⊆ paths n := by
    intro t
    refine ⟨t.sup List.length + 1, fun l hl => (mem_paths _ _).2 ?_⟩
    exact Nat.lt_succ_of_le (Finset.le_sup hl)
  have hn := pathWeight_nonneg U hU0 hUsub j
  constructor
  · apply summable_of_sum_le (c := 1) hn
    intro t
    obtain ⟨n, ht⟩ := hbound t
    exact (Finset.sum_le_sum_of_subset_of_nonneg ht (fun l _ _ => hn l)).trans
      (path_sums_le U hU0 hρ n j).1
  · apply summable_of_sum_le (c := longMean U j)
      (fun l => mul_nonneg (hn l) (Nat.cast_nonneg _))
    intro t
    obtain ⟨n, ht⟩ := hbound t
    exact (Finset.sum_le_sum_of_subset_of_nonneg ht
      (fun l _ _ => mul_nonneg (hn l) (Nat.cast_nonneg _))).trans
      (path_sums_le U hU0 hρ n j).2

private def listCasesEquiv (S : Type*) : Unit ⊕ (S × List S) ≃ List S where
  toFun := Sum.elim (fun _ => []) (fun p => p.1 :: p.2)
  invFun
    | [] => Sum.inl ()
    | x :: l => Sum.inr (x, l)
  left_inv := by intro x; rcases x with u | ⟨x, l⟩ <;> rfl
  right_inv := by intro l; cases l <;> rfl

private theorem tsum_list {S : Type*} [Fintype S] (f : List S → ℝ)
    (hf : Summable f) : ∑' l, f l = f [] + ∑ x, ∑' l, f (x :: l) := by
  let g := f ∘ listCasesEquiv S
  have hg : Summable g := (listCasesEquiv S).summable_iff.2 hf
  have hl := hg.comp_injective (Sum.inl_injective)
  have hr := hg.comp_injective (Sum.inr_injective)
  dsimp only [Function.comp_def] at hl hr
  rw [← (listCasesEquiv S).tsum_eq f]
  change (∑' z, g z) = _
  rw [hl.tsum_sum hr]
  have hprod : (∑' p : S × List S, g (Sum.inr p)) =
      ∑ x, ∑' l, f (x :: l) := by
    rw [hr.tsum_prod, tsum_fintype]
    rfl
  rw [hprod]
  simp [g, listCasesEquiv, tsum_fintype]

private theorem path_mass_one {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) :
    ∀ j, ∑' l, pathWeight U j l = 1 := by
  let M : S → ℝ := fun j => ∑' l, pathWeight U j l
  have hrec : ∀ j, M j = 1 - ∑ i, U i j + ∑ i, U i j * M i := by
    intro j
    change (∑' l, pathWeight U j l) = _
    rw [tsum_list _ (path_summable U hU0 hUsub hρ j).1]
    simp only [pathWeight, tsum_mul_left]
    rfl
  have heq : Matrix.vecMul M (1 - U) = Matrix.vecMul (fun _ => 1) (1 - U) := by
    ext j
    rw [Matrix.vecMul_sub, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_one]
    change M j - ∑ i, M i * U i j = 1 - ∑ i, 1 * U i j
    simp only [one_mul]
    simp only [mul_comm]
    linarith [hrec j]
  have hM := Matrix.vecMul_injective_of_isUnit
    (Matrix.isUnit_one_sub_of_spectralRadius_lt_one hρ) heq
  exact fun j => congrFun hM j

/-- **Mean longevity.** Let `U` be the transient matrix of a life cycle with finitely many living
stages `S`: entries nonnegative with column sums at most `1` (the death probabilities
`1 - ∑ i, U i j` are nonnegative) and spectral radius below `1`, and weigh each path `l` from stage
`j` by `pathWeight U j l`. Then the mean longevity (time to absorption) of an individual starting in
stage `j` is the entry `j` of `η̄ᵀ = 1ᵀ N`.

Source: S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell,
"Interacting effects of unobserved heterogeneity and individual stochasticity in the life
history of the southern fulmar", Journal of Animal Ecology (2018), Section 3.4.1,
"Longevity and stage occupancy", Eq. (6), doi:10.1111/1365-2656.12752, crediting H. Caswell
(2009). -/
public theorem longMean_longevity_mean {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ)
    (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) :
    ∀ j, (∑' l : List S, pathWeight U j l * (longevity l : ℝ)) = longMean U j
    := by
  let E : S → ℝ := fun j => ∑' l, pathWeight U j l * (longevity l : ℝ)
  have hs := path_summable U hU0 hUsub hρ
  have hm := path_mass_one U hU0 hUsub hρ
  have hrec : ∀ j, E j = 1 + ∑ i, U i j * E i := by
    intro j
    change (∑' l, pathWeight U j l * (longevity l : ℝ)) = _
    rw [tsum_list _ (hs j).2]
    have hc : ∀ i, (∑' l, pathWeight U j (i :: l) * (longevity (i :: l) : ℝ)) =
        U i j * (E i + 1) := by
      intro i
      calc
        _ = ∑' l, U i j * (pathWeight U i l * (longevity l : ℝ) +
            pathWeight U i l) := by
          apply tsum_congr
          intro l
          simp only [pathWeight, longevity, List.length_cons, Nat.cast_add, Nat.cast_one]
          ring
        _ = U i j * (E i + 1) := by
          rw [tsum_mul_left, (hs i).2.tsum_add (hs i).1, hm i]
    simp_rw [hc]
    rw [pathWeight, longevity, List.length_nil, zero_add, Nat.cast_one, mul_one]
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib]
    ring
  have heq : Matrix.vecMul E (1 - U) = Matrix.vecMul (longMean U) (1 - U) := by
    ext j
    rw [Matrix.vecMul_sub, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_one]
    change E j - ∑ i, E i * U i j = longMean U j - ∑ i, longMean U i * U i j
    simp only [mul_comm]
    linarith [hrec j, longMean_equation U hρ j]
  have hE := Matrix.vecMul_injective_of_isUnit
    (Matrix.isUnit_one_sub_of_spectralRadius_lt_one hρ) heq
  exact fun j => congrFun hE j

end WantedExt.Biology.Ecology.FundamentalMatrixMomentsWanted
