/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Boundary behavior at the same abscissa of absolute convergence

Placing coefficients only at powers of two turns the real part of a Dirichlet exponent
into the ratio of a geometric progression. On the boundary the remaining coefficients
are exactly those of two different ordinary real power sums.

## References

* K. S. Kedlaya, *Dirichlet series and arithmetic functions*, MIT Spring 2007, Exercise 1,
  p. 4, <https://kskedlaya.org/18.785/dseries.pdf>, linked from UCSD Math 204C, Spring 2015.
-/

namespace MathlibExt.NumberTheory

open Filter Complex LSeries
open scoped Topology

private def twoPow (k : ℕ) := 2^k
private lemma inject : Function.Injective twoPow :=
  (pow_right_strictMono₀ (by decide : 1<(2:ℕ))).injective
private noncomputable def seq (r : ℕ) : ℕ → ℂ :=
  Function.extend twoPow (fun k : ℕ ↦ 1/(k:ℂ)^r) 0
private lemma onP (r k : ℕ) : seq r (2^k) = 1/(k:ℂ)^r := inject.extend_apply _ _ _
private lemma offP (r n : ℕ) (h : n ∉ Set.range twoPow) : seq r n = 0 :=
  Function.extend_apply' _ _ _ h
private lemma test (r : ℕ) (s : ℂ) : LSeriesSummable (seq r) s ↔
    Summable (fun k : ℕ ↦ ((2:ℝ)^(-s.re))^k / (k:ℝ)^r) := by
  rw [LSeriesSummable,← summable_norm_iff,← inject.summable_iff (f := fun n ↦ ‖term (seq r) s n‖)
    (fun n hn ↦ by rw [norm_term_eq,offP _ _ hn]; simp)]
  apply summable_congr; intro k
  change ‖term (seq r) s (2^k)‖ = _
  rw [norm_term_eq,ite_eq_right (pow_ne_zero k (by decide)),onP,norm_div,norm_pow,
    norm_one,norm_natCast]
  push_cast; rw [← Real.rpow_natCast_mul (by norm_num),mul_comm (k:ℝ),
    Real.rpow_mul_natCast (by norm_num),
    Real.rpow_neg (by norm_num)]; simp [div_eq_mul_inv,mul_comm]
private lemma positive (r : ℕ) {s : ℂ} (hs : 0 < s.re) : LSeriesSummable (seq r) s := by
  apply (test ..).mpr
  have h := summable_geometric_of_lt_one (by positivity : 0 ≤ (2:ℝ)^(-s.re))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  apply h.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
  by_cases hk : k=0
  · subst k; cases r <;> simp
  · exact div_le_self (by positivity) (one_le_pow₀
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk))
private lemma negative (r : ℕ) {s : ℂ} (hs : s.re < 0) : ¬LSeriesSummable (seq r) s := by
  intro H; have h := ((test ..).mp H).tendsto_atTop_zero
  have h' := tendsto_pow_const_div_const_pow_of_one_lt r
    (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) (by linarith : 0 < -s.re))
  have h0 := h.mul h'
  have h1 : (fun _ : ℕ ↦ (1:ℝ)) =ᶠ[atTop] (fun k : ℕ ↦ (((2:ℝ)^(-s.re))^k / (k:ℝ)^r) *
      ((k:ℝ)^r/((2:ℝ)^(-s.re))^k)) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk; field_simp
  have he := tendsto_nhds_unique (tendsto_const_nhds (x := (1:ℝ))) (h0.congr' h1.symm)
  norm_num at he
private lemma zero (r : ℕ) {s : ℂ} (hs : s.re = 0) : LSeriesSummable (seq r) s ↔ 1<r := by
  rw [test]; simp [hs]
private lemma ab (r : ℕ) : abscissaOfAbsConv (seq r)=0 := by
  apply le_antisymm
  · exact abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 0)
      (fun y hy ↦ positive _ (by simpa using hy))
  · by_contra! h
    obtain ⟨y,hy,hy'⟩ := EReal.exists_between_coe_real h
    exact negative r (s := (y:ℂ)) (by simpa using hy')
      (LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hy))

/-- **Two lacunary Dirichlet series with opposite absolute convergence at the boundary.**
For each positive integer $k$, put coefficients $1/k^2$ and $1/k$ at $n=2^k$ and put zero
elsewhere. Both series have absolute abscissa zero and converge absolutely throughout the
right half-plane. The first also converges absolutely on the imaginary axis, while the second
converges absolutely nowhere on it; neither converges absolutely to its left.

Source: Posed as an exercise in K. S. Kedlaya, *Dirichlet series and arithmetic functions*,
MIT Spring 2007, Exercise 1, p. 4, <https://kskedlaya.org/18.785/dseries.pdf>, linked from
UCSD Math 204C, Spring 2015. These coefficient sequences and the proof are derived here. -/
public theorem lacunary_absolute_boundary :
    ∃ a b : ℕ → ℂ, (∀ k : ℕ, a (2^k)=1/(k:ℂ)^2 ∧ b (2^k)=1/(k:ℂ)) ∧
      (∀ n, (¬∃ k : ℕ, n=2^k) → a n=0 ∧ b n=0) ∧
      LSeries.abscissaOfAbsConv a = 0 ∧ LSeries.abscissaOfAbsConv b = 0 ∧
      ∀ s : ℂ, (LSeriesSummable a s ↔ 0 ≤ s.re) ∧ (LSeriesSummable b s ↔ 0 < s.re) := by
  refine ⟨seq 2,seq 1,fun k ↦ ⟨onP ..,by simpa using onP 1 k⟩,?_,ab 2,ab 1,?_⟩
  · intro n hn; have h : n ∉ Set.range twoPow := fun ⟨k,h⟩ ↦ hn ⟨k,h.symm⟩
    exact ⟨offP 2 n h,offP 1 n h⟩
  · intro s; rcases lt_trichotomy s.re 0 with h|h|h
    · simp [negative 1 h,negative 2 h,h.not_ge,h.not_gt]
    · simp [zero _ h,h]
    · simp [positive 1 h,positive 2 h,h,h.le]

end MathlibExt.NumberTheory
