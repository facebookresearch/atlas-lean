/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.FundamentalMatrixMomentsLongMeanLongevityMean
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import MathlibExt.LinearAlgebra.Matrix.MMatrix

/-!
# Variance of longevity from the fundamental matrix

Defines the longevity variance vector and proves that it is the variance of the longevity, with
the path weights of `Domains.Biology.Ecology.LifeCyclePathWeight` and the mean longevity of
`Domains.Biology.Ecology.FundamentalMatrixMomentsLongMeanLongevityMean`, whose path-sum lemmas
this module reuses. For a nonnegative column-substochastic matrix with spectral radius below
one, the finite path sums of the squared longevity are bounded by the entries of
`1ᵀ N (2N - I)`. Splitting off the first step of a path gives the equation
`m (I - U) = 1ᵀ + 2 η̄ᵀ U` for the row vector `m` of second moments. Since `N U = N - I`, the
vector `1ᵀ N (2N - I)` satisfies it too, and `I - U` is invertible, so `m = 1ᵀ N (2N - I)`; the
variance follows from the mean.

Sources: S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell, "Interacting
effects of unobserved heterogeneity and individual stochasticity in the life history of the southern
fulmar", Journal of Animal Ecology (2018), Section 3.4.1, "Longevity and stage occupancy", Eqs.
(6) and (7), doi:10.1111/1365-2656.12752, which credits the formulas to H. Caswell, "Stage, age
and individual stochasticity in demography", Oikos 118 (2009).
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.FundamentalMatrixMomentsWanted

/-- **Longevity variance vector** `V(ηᵀ) = 1ᵀ N (2N - I) - η̄ᵀ ⊙ η̄ᵀ` (Jenouvrier et al.
2018, Eq. (7)): the row vector `1ᵀ N (2N - I)` minus the pointwise square of the mean
longevity vector. -/
noncomputable def longVar {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) : S → ℝ :=
  let N := fundamentalMatrix U
  fun j => Matrix.vecMul (fun _ => 1) (N * (((2 : ℝ) • N) - 1)) j -
    longMean U j * longMean U j

-- The row vector `1ᵀ N (2N - I)`, the second moments of the longevity.
private noncomputable def longSecondMoment {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) : S → ℝ :=
  Matrix.vecMul (fun _ => 1) (fundamentalMatrix U * (((2 : ℝ) • fundamentalMatrix U) - 1))

private theorem fundamentalMatrix_mul_one_sub {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) :
    fundamentalMatrix U * (1 - U) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.isUnit_one_sub_of_spectralRadius_lt_one hρ))

private theorem longSecondMoment_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (hU0 : ∀ i j, 0 ≤ U i j)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) (j : S) :
    0 ≤ longSecondMoment U j := by
  have hN0 : ∀ i k, 0 ≤ fundamentalMatrix U i k := fun i k =>
    Matrix.inv_one_sub_nonneg hU0 hρ i k
  have hNU : fundamentalMatrix U - fundamentalMatrix U * U = 1 := by
    rw [← fundamentalMatrix_mul_one_sub U hρ, Matrix.mul_sub, Matrix.mul_one]
  have h2 : (2 : ℝ) • fundamentalMatrix U - 1 = fundamentalMatrix U + fundamentalMatrix U * U := by
    rw [← hNU, two_smul]
    abel
  rw [longSecondMoment, h2]
  simp only [Matrix.vecMul, dotProduct, one_mul]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_nonneg fun k _ => mul_nonneg (hN0 i k) ?_
  rw [Matrix.add_apply, Matrix.mul_apply]
  exact add_nonneg (hN0 k j) (Finset.sum_nonneg fun m _ => mul_nonneg (hN0 k m) (hU0 m j))

private theorem longSecondMoment_equation {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) (j : S) :
    longSecondMoment U j =
      1 + ∑ i, U i j * longSecondMoment U i + 2 * ∑ i, U i j * longMean U i := by
  have hmat : fundamentalMatrix U * ((2 : ℝ) • fundamentalMatrix U - 1) * (1 - U) =
      fundamentalMatrix U * (1 + U) := by
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, fundamentalMatrix_mul_one_sub U hρ,
      Matrix.one_mul, two_smul]
    congr 1
    abel
  have h : Matrix.vecMul (longSecondMoment U) (1 - U) =
      longMean U + Matrix.vecMul (longMean U) U := by
    rw [longSecondMoment, Matrix.vecMul_vecMul, hmat, ← Matrix.vecMul_vecMul,
      Matrix.vecMul_add, Matrix.vecMul_one]
    rfl
  have hj := congrFun h j
  rw [Matrix.vecMul_sub, Matrix.vecMul_one] at hj
  simp only [Pi.sub_apply, Pi.add_apply, Matrix.vecMul, dotProduct] at hj
  have e1 : ∑ i, longSecondMoment U i * U i j = ∑ i, U i j * longSecondMoment U i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have e2 : ∑ i, longMean U i * U i j = ∑ i, U i j * longMean U i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  linarith [longMean_equation U hρ j]

private theorem path_sums_sq_le {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (hU0 : ∀ i j, 0 ≤ U i j)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) (n : ℕ) :
    ∀ j, (∑ l ∈ paths n, pathWeight U j l * (longevity l : ℝ) ^ 2) ≤
      longSecondMoment U j := by
  induction n with
  | zero => intro j; simpa [paths] using longSecondMoment_nonneg U hU0 hρ j
  | succ n ih =>
    intro j
    rw [sum_paths]
    have heq : ∀ x, (∑ l ∈ paths n, pathWeight U j (x :: l) * (longevity (x :: l) : ℝ) ^ 2) =
        U x j * ((∑ l ∈ paths n, pathWeight U x l * (longevity l : ℝ) ^ 2) +
          2 * (∑ l ∈ paths n, pathWeight U x l * (longevity l : ℝ)) +
            ∑ l ∈ paths n, pathWeight U x l) := by
      intro x
      have hl : ∀ l, pathWeight U j (x :: l) * (longevity (x :: l) : ℝ) ^ 2 =
          U x j * (pathWeight U x l * (longevity l : ℝ) ^ 2 +
            2 * (pathWeight U x l * (longevity l : ℝ)) + pathWeight U x l) := by
        intro l
        simp only [pathWeight, longevity, List.length_cons, Nat.cast_add, Nat.cast_one]
        ring
      rw [Finset.sum_congr rfl fun l _ => hl l, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x _ => heq x]
    rw [pathWeight, longevity, List.length_nil, zero_add, Nat.cast_one, one_pow, mul_one]
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (ih i)
          (mul_le_mul_of_nonneg_left (path_sums_le U hU0 hρ n i).2 zero_le_two))
          (path_sums_le U hU0 hρ n i).1) (hU0 i j)
    calc
      _ ≤ 1 - ∑ i, U i j +
          ∑ i, U i j * (longSecondMoment U i + 2 * longMean U i + 1) := add_le_add le_rfl h
      _ = longSecondMoment U j := by
        simp_rw [mul_add, mul_one]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have e : ∑ i, U i j * (2 * longMean U i) = 2 * ∑ i, U i j * longMean U i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        linarith [longSecondMoment_equation U hρ j]

private theorem path_summable_sq {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) (j : S) :
    Summable (fun l => pathWeight U j l * (longevity l : ℝ) ^ 2) := by
  have hn := pathWeight_nonneg U hU0 hUsub j
  apply summable_of_sum_le (c := longSecondMoment U j)
    (fun l => mul_nonneg (hn l) (sq_nonneg _))
  intro t
  obtain ⟨n, ht⟩ : ∃ n, t ⊆ paths n :=
    ⟨t.sup List.length + 1, fun l hl =>
      (mem_paths _ _).2 (Nat.lt_succ_of_le (Finset.le_sup hl))⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg ht
    (fun l _ _ => mul_nonneg (hn l) (sq_nonneg _))).trans (path_sums_sq_le U hU0 hρ n j)

private theorem tsum_sq_eq_longSecondMoment {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) :
    ∀ j, (∑' l : List S, pathWeight U j l * (longevity l : ℝ) ^ 2) = longSecondMoment U j := by
  let E : S → ℝ := fun j => ∑' l, pathWeight U j l * (longevity l : ℝ) ^ 2
  have hs := path_summable U hU0 hUsub hρ
  have hs2 := path_summable_sq U hU0 hUsub hρ
  have hm := path_mass_one U hU0 hUsub hρ
  have h1 := longMean_longevity_mean U hU0 hUsub hρ
  have hrec : ∀ j, E j = 1 + ∑ i, U i j * E i + 2 * ∑ i, U i j * longMean U i := by
    intro j
    change (∑' l, pathWeight U j l * (longevity l : ℝ) ^ 2) = _
    rw [tsum_list _ (hs2 j)]
    have hc : ∀ i, (∑' l, pathWeight U j (i :: l) * (longevity (i :: l) : ℝ) ^ 2) =
        U i j * (E i + 2 * longMean U i + 1) := by
      intro i
      calc
        _ = ∑' l, U i j * (pathWeight U i l * (longevity l : ℝ) ^ 2 +
            2 * (pathWeight U i l * (longevity l : ℝ)) + pathWeight U i l) := by
          apply tsum_congr
          intro l
          simp only [pathWeight, longevity, List.length_cons, Nat.cast_add, Nat.cast_one]
          ring
        _ = U i j * (E i + 2 * longMean U i + 1) := by
          rw [tsum_mul_left, ((hs2 i).add ((hs i).2.mul_left 2)).tsum_add (hs i).1,
            (hs2 i).tsum_add ((hs i).2.mul_left 2), tsum_mul_left, h1 i, hm i]
    simp_rw [hc]
    rw [pathWeight, longevity, List.length_nil, zero_add, Nat.cast_one, one_pow, mul_one]
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have e : ∑ i, U i j * (2 * longMean U i) = 2 * ∑ i, U i j * longMean U i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    ring
  have heq : Matrix.vecMul E (1 - U) = Matrix.vecMul (longSecondMoment U) (1 - U) := by
    ext j
    rw [Matrix.vecMul_sub, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_one]
    change E j - ∑ i, E i * U i j = longSecondMoment U j - ∑ i, longSecondMoment U i * U i j
    have e1 : ∑ i, E i * U i j = ∑ i, U i j * E i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    have e2 : ∑ i, longSecondMoment U i * U i j = ∑ i, U i j * longSecondMoment U i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [e1, e2]
    linarith [hrec j, longSecondMoment_equation U hρ j]
  have hE := Matrix.vecMul_injective_of_isUnit
    (Matrix.isUnit_one_sub_of_spectralRadius_lt_one hρ) heq
  exact fun j => congrFun hE j

/-- **Variance of longevity.** Let `U` be the transient matrix of a life cycle with finitely many
living stages `S`: entries nonnegative with column sums at most `1` (the death probabilities
`1 - ∑ i, U i j` are nonnegative) and spectral radius below `1`, and weigh each path `l` from stage
`j` by `pathWeight U j l`. Then the variance of the longevity of an individual starting in stage `j`
is the entry `j` of `V(ηᵀ) = 1ᵀ N (2N - I) - η̄ᵀ ⊙ η̄ᵀ`.

Source: S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell,
"Interacting effects of unobserved heterogeneity and individual stochasticity in the life
history of the southern fulmar", Journal of Animal Ecology (2018), Section 3.4.1,
"Longevity and stage occupancy", Eq. (7), doi:10.1111/1365-2656.12752, crediting H. Caswell
(2009). -/
public theorem longVar_longevity_variance {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ)
    (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) :
    ∀ j, (∑' l : List S, pathWeight U j l * (longevity l : ℝ) ^ 2) -
        (∑' l : List S, pathWeight U j l * (longevity l : ℝ)) ^ 2 = longVar U j
    := by
  intro j
  rw [tsum_sq_eq_longSecondMoment U hU0 hUsub hρ j, longMean_longevity_mean U hU0 hUsub hρ j,
    sq]
  rfl

end WantedExt.Biology.Ecology.FundamentalMatrixMomentsWanted
