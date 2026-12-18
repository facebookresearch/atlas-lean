/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bernoulli width and coordinate reflections

The finite sign and Gaussian averages below are the ones in the Bernoulli conjecture.
Pairing opposite signs removes an arbitrary center. Pairing signs that differ in just
one coordinate then controls each coordinate diameter. For sets closed under independent
coordinate reflections about the center the sign average gives the exact `ℓ¹` radius.
-/

@[expose] public section

namespace MathlibExt.Probability.BernoulliProcessBoundednessAMR127Problem0007Wanted

/-- `b(T) = E_x max_{t ∈ T} ⟨t, x⟩` for `x` uniform on `{-1, 1}ⁿ` (`true` read as `1`). -/
noncomputable def bernoulliSup {n : ℕ} (T : Finset (Fin n → ℝ)) (hT : T.Nonempty) : ℝ :=
  (∑ x : Fin n → Bool, T.sup' hT fun t => ∑ i, t i * (if x i then (1 : ℝ) else -1)) / 2 ^ n

/-- `g(T) = E_x max_{t ∈ T} ⟨t, x⟩` for `x` a standard Gaussian vector in `ℝⁿ`. -/
noncomputable def gaussianSup {n : ℕ} (T : Finset (Fin n → ℝ)) (hT : T.Nonempty) : ℝ :=
  ∫ x, T.sup' hT (fun t => ∑ i, t i * x i)
    ∂(MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)

open Finset MeasureTheory ProbabilityTheory

variable {n : ℕ} {T : Finset (Fin n → ℝ)}

private def signValue (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def score (t : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i, t i * signValue (x i)

private noncomputable def support (hT : T.Nonempty) (x : Fin n → Bool) : ℝ :=
  T.sup' hT (fun t => score t x)

private theorem sum_support (hT : T.Nonempty) :
    ∑ x, support hT x = 2 ^ n * bernoulliSup T hT := by
  change _ = (2 : ℝ) ^ n * ((∑ x, support hT x) / 2 ^ n)
  rw [mul_div_cancel₀ _ (by positivity)]

private def reverseSigns (n : ℕ) : Equiv.Perm (Fin n → Bool) :=
  Function.Involutive.toPerm (fun x i => !x i) (by intro x; funext i; simp)

private theorem reverse_score (t : Fin n → ℝ) (x : Fin n → Bool) :
    score t (reverseSigns n x) = -score t x := by
  unfold score
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  change t i * signValue (!x i) = _
  cases x i <;> simp [signValue]

private theorem signed_gap (hT : T.Nonempty) {t u : Fin n → ℝ} (ht : t ∈ T) (hu : u ∈ T)
    (x : Fin n → Bool) :
    |score t x - score u x| ≤ support hT x + support hT (reverseSigns n x) := by
  have lower (v : Fin n → ℝ) (hv : v ∈ T) (y : Fin n → Bool) : score v y ≤ support hT y :=
    le_sup' (fun w => score w y) hv
  have a := lower t ht (reverseSigns n x)
  have b := lower u hu (reverseSigns n x)
  rw [reverse_score] at a b
  exact abs_sub_le_iff.mpr ⟨by linarith [lower t ht x], by linarith [lower u hu x]⟩

private def flip (i : Fin n) : Equiv.Perm (Fin n → Bool) :=
  Function.Involutive.toPerm (fun x j => if j = i then !x j else x j) (by
    intro x
    funext j
    by_cases h : j = i <;> simp [h])

private theorem flip_score (t : Fin n → ℝ) (x : Fin n → Bool) (i : Fin n) :
    score t x - score t (flip i x) = 2 * t i * signValue (x i) := by
  unfold score
  rw [← sum_sub_distrib, sum_eq_single i]
  · change t i * signValue (x i) - t i * signValue (if i = i then !x i else x i) = _
    cases x i <;> simp [signValue] <;> ring
  · intro j _ hji
    change _ - t j * signValue (if j = i then !x j else x j) = 0
    simp [hji]
  · simp

/-- **Coordinate diameter bound.** Each coordinate of any two points in a finite
nonempty family differs by at most twice its Bernoulli width. -/
theorem coordinate_gap_le (hT : T.Nonempty) {t u : Fin n → ℝ} (ht : t ∈ T) (hu : u ∈ T)
    (i : Fin n) : |t i - u i| ≤ 2 * bernoulliSup T hT := by
  let d := fun x => |score t x - score u x|
  have h1 : ∑ x, d x ≤ 2 * (2 ^ n * bernoulliSup T hT) := by
    have h := sum_le_sum (s := univ) fun x _ => signed_gap hT ht hu x
    rw [sum_add_distrib, Equiv.sum_comp (reverseSigns n) (support hT), sum_support] at h
    simpa only [two_mul] using h
  have hp (x : Fin n → Bool) : 2 * |t i - u i| ≤ d x + d (flip i x) := by
    have he : score t x - score u x - (score t (flip i x) - score u (flip i x)) =
        2 * (t i - u i) * signValue (x i) := by
      linarith [flip_score t x i, flip_score u x i]
    have h := abs_sub (score t x - score u x) (score t (flip i x) - score u (flip i x))
    have hs : |signValue (x i)| = 1 := by cases x i <;> simp [signValue]
    rw [he, abs_mul, hs, mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    exact h
  have h2 := sum_le_sum (s := univ) (fun x _ => hp x)
  rw [sum_add_distrib, Equiv.sum_comp (flip i) d, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul] at h2
  push_cast at h2
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℝ) ^ n)
  linarith

/-- **Exact width for coordinate reflections.** Suppose that for each `t ∈ T` every
independent signing of the absolute deviations from `c`, translated back by `c`, belongs
to `T`. Then the Bernoulli width equals the largest `ℓ¹` distance to `c`. -/
theorem bernoulliSup_eq_radius (hT : T.Nonempty) (c : Fin n → ℝ)
    (h : ∀ t ∈ T, ∀ x : Fin n → Bool,
      (fun i => c i + |t i - c i| * (if x i then (1 : ℝ) else -1)) ∈ T) :
    bernoulliSup T hT = T.sup' hT (fun t => ∑ i, |t i - c i|) := by
  let r := T.sup' hT (fun t => ∑ i, |t i - c i|)
  have he (x : Fin n → Bool) : support hT x = score c x + r := by
    apply le_antisymm
    · apply (sup'_le_iff hT _).mpr
      intro t ht
      calc
        score t x ≤ score c x + ∑ i, |t i - c i| := by
          unfold score
          rw [← sum_add_distrib]
          apply sum_le_sum
          intro i _
          cases x i <;> simp [signValue] <;> linarith [le_abs_self (t i - c i),
            neg_le_abs (t i - c i)]
        _ ≤ _ := add_le_add_right (le_sup' (fun v => ∑ i, |v i - c i|) ht) _
    · obtain ⟨t, ht, hr⟩ := exists_mem_eq_sup' hT (fun v => ∑ i, |v i - c i|)
      change r = _ at hr
      rw [hr]
      refine le_trans (le_of_eq ?_) (le_sup' (fun v => score v x) (h t ht x))
      unfold score
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      change c i * signValue (x i) + |t i - c i| =
        (c i + |t i - c i| * signValue (x i)) * signValue (x i)
      cases x i <;> simp [signValue]
      ring
  have hc : ∑ x, score c x = 0 := by
    have hr := Equiv.sum_comp (reverseSigns n) (score c)
    simp_rw [reverse_score, sum_neg_distrib] at hr
    linarith
  have hs := sum_support hT
  simp_rw [he] at hs
  rw [sum_add_distrib, hc, zero_add, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul] at hs
  push_cast at hs
  exact mul_left_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0) hs.symm

private theorem singleton_gaussian (c : Fin n → ℝ) :
    gaussianSup {c} (singleton_nonempty c) = 0 := by
  have hi : Integrable id (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable (by simp)
  unfold gaussianSup
  simp only [sup'_singleton]
  rw [integral_finsetSum]
  · apply sum_eq_zero
    intro i _
    rw [integral_const_mul, integral_eval, integral_id_gaussianReal, mul_zero]
  · intro i _
    have hm := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
    exact (hm.integrable_comp_of_integrable hi).const_mul (c i)

/-- **A singleton Gaussian cover.** For finite nonempty sets closed under all coordinate
reflections about `c`, the singleton `{c}` has zero Gaussian width and covers the set in
`ℓ¹` at radius exactly the Bernoulli width. Thus the covering conclusion holds with
constant one in every dimension for this class. -/
theorem reflection_cover (hT : T.Nonempty) (c : Fin n → ℝ)
    (h : ∀ t ∈ T, ∀ x : Fin n → Bool,
      (fun i => c i + |t i - c i| * (if x i then (1 : ℝ) else -1)) ∈ T) :
    gaussianSup {c} (singleton_nonempty c) = 0 ∧
      ∀ t ∈ T, ∑ i, |t i - c i| ≤ bernoulliSup T hT := by
  rw [bernoulliSup_eq_radius hT c h]
  exact ⟨singleton_gaussian c, fun t ht => le_sup' (fun v => ∑ i, |v i - c i|) ht⟩

/-- **Sparse Gaussian cover.** If `c ∈ T` and every point differs from it in at most
`k` coordinates (which may depend on the point), `{c}` witnesses the two covering
inequalities with constant `2k`, independently of the ambient dimension. -/
theorem sparse_cover (hT : T.Nonempty) {c : Fin n → ℝ} (hc : c ∈ T) (k : ℕ)
    (h : ∀ t ∈ T, ∃ s : Finset (Fin n), s.card ≤ k ∧ ∀ i ∉ s, t i = c i) :
    gaussianSup {c} (singleton_nonempty c) ≤ 2 * k * bernoulliSup T hT ∧
      ∀ t ∈ T, ∑ i, |t i - c i| ≤ 2 * k * bernoulliSup T hT := by
  have hn : 0 ≤ bernoulliSup T hT := by
    have hp := sum_nonneg (s := univ) fun x _ =>
      (abs_nonneg _).trans (signed_gap hT hc hc x)
    rw [sum_add_distrib, Equiv.sum_comp (reverseSigns n) (support hT), sum_support] at hp
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (2 : ℝ) ^ n)
    linarith
  rw [singleton_gaussian]
  refine ⟨by positivity, ?_⟩
  intro t ht
  obtain ⟨s, hs, he⟩ := h t ht
  have heq : ∑ i ∈ s, |t i - c i| = ∑ i, |t i - c i| := by
    apply sum_subset (subset_univ s)
    intro i _ hi
    simp [he i hi]
  rw [← heq]
  calc
    _ ≤ ∑ _i ∈ s, 2 * bernoulliSup T hT := sum_le_sum fun i _ => coordinate_gap_le hT ht hc i
    _ = 2 * s.card * bernoulliSup T hT := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by gcongr

end MathlibExt.Probability.BernoulliProcessBoundednessAMR127Problem0007Wanted
