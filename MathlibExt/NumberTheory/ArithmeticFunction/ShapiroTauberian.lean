/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shapiro's Tauberian theorem

The first difference of the floor kernel on halving the argument counts the entire top half
of a partial sum. A dyadic bound on the partial sums then controls the error made by dropping
the floors. Finally a difference of logarithms on a fixed multiplicative interval gives a
lower bound on the partial sums.

## References

* Manuel Eberl, [*Elementary Facts About the Distribution of Primes*](https://www.isa-afp.org/entries/Prime_Distribution_Elementary.html),
  Archive of Formal Proofs, February 2019, theory `Shapiro_Tauberian`, §4.1, locale
  `shapiro_tauberian`, lemmas `asymptotics`, `upper`, `lower`.
-/

open Filter Finset Real Asymptotics
open scoped Topology

namespace Shapiro

private noncomputable abbrev indices (x : ℝ) := Icc 1 ⌊x⌋₊
private noncomputable abbrev total (a : ℕ → ℝ) (x : ℝ) := ∑ n ∈ indices x, a n
private noncomputable abbrev reciprocal (a : ℕ → ℝ) (x : ℝ) := ∑ n ∈ indices x, a n / n
private noncomputable abbrev kernel (a : ℕ → ℝ) (x : ℝ) := ∑ n ∈ indices x, a n * ⌊x / n⌋₊

private lemma indices_mono {x y : ℝ} (h : y ≤ x) : indices y ⊆ indices x :=
  Icc_subset_Icc_right (Nat.floor_le_floor h)

private lemma total_mono {a : ℕ → ℝ} (ha : ∀ n > 0, 0 ≤ a n) : Monotone (total a) :=
  fun _ _ h ↦ sum_le_sum_of_subset_of_nonneg (indices_mono h) fun n hn _ ↦ ha n (mem_Icc.mp hn).1

-- Both error terms in the floor difference are nonnegative. On (x/2,x] the multiplier is one.
private lemma half_difference {a : ℕ → ℝ} (ha : ∀ n > 0, 0 ≤ a n) {x : ℝ} (hx : 0 ≤ x) :
    total a x - total a (x / 2) ≤ kernel a x - 2 * kernel a (x / 2) := by
  have hy : 0 ≤ x / 2 := by positivity
  have hsub : indices (x/2) ⊆ indices x := indices_mono (by linarith)
  have hl : 2 * kernel a (x / 2) ≤ ∑ n ∈ indices (x/2), a n * ⌊x / n⌋₊ := by
    rw [kernel, mul_sum]
    apply sum_le_sum
    intro n hn
    have hn' : 0 < n := (mem_Icc.mp hn).1
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn'
    have hf := Nat.floor_le (div_nonneg hy hnR.le)
    have hfloor : 2 * ⌊(x / 2) / n⌋₊ ≤ ⌊x / n⌋₊ := by
      apply (Nat.le_floor_iff (div_nonneg hx hnR.le)).mpr
      push_cast
      linarith [show (x / 2) / n = (x / n) / 2 by ring]
    have hh : (2 : ℝ) * ⌊(x/2) / n⌋₊ ≤ ⌊x / n⌋₊ := by exact_mod_cast hfloor
    calc
      _ = a n * (2 * ⌊(x/2) / n⌋₊) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (ha n hn')
  have htail : ∑ n ∈ indices x \ indices (x / 2), a n ≤
      ∑ n ∈ indices x \ indices (x / 2), a n * ⌊x / n⌋₊ := by
    apply sum_le_sum
    intro n hn
    have hmem := mem_Icc.mp (mem_sdiff.mp hn).1
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hmem.1
    have hdiv : 1 ≤ x / n := (one_le_div hn').mpr ((Nat.le_floor_iff hx).mp hmem.2)
    have h : 1 ≤ ⌊x / n⌋₊ := (Nat.le_floor_iff (div_nonneg hx hn'.le)).2 (by simpa using hdiv)
    exact le_mul_of_one_le_right (ha n hmem.1) (by exact_mod_cast h)
  have hs := sum_sdiff hsub (f := a)
  have hk := sum_sdiff hsub (f := fun n ↦ a n * (⌊x / n⌋₊ : ℝ))
  dsimp only [total, kernel] at *
  linarith

private lemma upper_bound {a : ℕ → ℝ} (ha : ∀ n > 0, 0 ≤ a n)
    {C X : ℝ} (hC : 0 ≤ C) (hX : 1 ≤ X)
    (h : ∀ x ≥ X, |kernel a x - x * log x| ≤ C * x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ≥ 0, total a x ≤ B * x := by
  let D := log 2 + 2 * C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let B := max (total a (2 * X)) (2 * D)
  have hB : 0 ≤ B := le_trans (by positivity : 0 ≤ 2 * D) (le_max_right ..)
  have step {x : ℝ} (hx : 2 * X ≤ x) : total a x ≤ total a (x/2) + D * x := by
    have hxpos : 0 < x := by linarith
    have h₁ := (abs_le.mp (h x (by linarith))).2
    have h₂ := (abs_le.mp (h (x/2) (by linarith))).1
    rw [Real.log_div hxpos.ne' (by norm_num)] at h₂
    have ht := half_difference ha hxpos.le
    dsimp [D]; linarith
  refine ⟨B, hB, fun x hx ↦ ?_⟩
  suffices H : ∀ m : ℕ, ∀ y : ℝ, ⌊y⌋₊ = m → 0 ≤ y → total a y ≤ B * y from H _ x rfl hx
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro y hm hy
    by_cases hy1 : y < 1
    · simp [total, indices, Nat.floor_eq_zero.mpr hy1, mul_nonneg hB hy]
    by_cases hys : y < 2 * X
    · exact (total_mono ha hys.le).trans ((le_max_left ..).trans
        (le_mul_of_one_le_right hB (le_of_not_gt hy1)))
    · have hlarge := le_of_not_gt hys
      have hsmall : ⌊y/2⌋₊ < m := by
        rw [← hm]
        have hf := Nat.floor_le (by positivity : 0 ≤ y/2)
        apply Nat.lt_of_succ_le
        apply (Nat.le_floor_iff hy).mpr
        push_cast; linarith
      have hhalf := ih _ hsmall (y/2) rfl (by positivity)
      have hxB : (2 * D) * y ≤ B * y := mul_le_mul_of_nonneg_right (le_max_right ..) hy
      linarith [step hlarge]

private lemma floor_error {a : ℕ → ℝ} (ha : ∀ n > 0, 0 ≤ a n) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x * reciprocal a x - kernel a x ∧ x * reciprocal a x - kernel a x ≤ total a x := by
  have he : x * reciprocal a x - kernel a x =
      ∑ n ∈ indices x, a n * (x / n - ⌊x / n⌋₊) := by
    rw [reciprocal, kernel, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [he]
  constructor
  · apply sum_nonneg
    intro n hn
    exact mul_nonneg (ha n (mem_Icc.mp hn).1) (sub_nonneg.mpr (Nat.floor_le (by positivity)))
  · apply sum_le_sum
    intro n hn
    have h := Nat.lt_floor_add_one (x / n)
    exact mul_le_of_le_one_right (ha n (mem_Icc.mp hn).1) (by linarith)

private lemma reciprocal_interval {a : ℕ → ℝ} (ha : ∀ n > 0, 0 ≤ a n) {y x : ℝ}
    (hy : 0 < y) (hyx : y ≤ x) : y * (reciprocal a x - reciprocal a y) ≤ total a x := by
  have hs := indices_mono hyx
  rw [reciprocal, reciprocal, ← sum_sdiff_eq_sub hs, mul_sum]
  calc
    _ ≤ ∑ n ∈ indices x \ indices y, a n := by
      apply sum_le_sum
      intro n hn
      have hn' := (mem_Icc.mp (mem_sdiff.mp hn).1).1
      have hny : y < n := lt_of_not_ge fun h ↦ (mem_sdiff.mp hn).2
        (mem_Icc.mpr ⟨hn', (Nat.le_floor_iff hy.le).2 h⟩)
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hny.le (ha n hn')]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset fun i h _ ↦ ha i (mem_Icc.mp h).1


-- A bounded error in the logarithmic sum leaves a positive increment on a sufficiently wide
-- multiplicative interval. Its left endpoint turns that increment into a lower bound on S.
private lemma lower_bound {a : ℕ → ℝ} (ha : ∀ n > 0, 0 ≤ a n) {D X : ℝ}
    (hD : 0 ≤ D) (hX : 1 ≤ X) (h : ∀ x ≥ X, |reciprocal a x - log x| ≤ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ≥ c⁻¹, c * x ≤ total a x := by
  let T := exp (2 * D + 1)
  have hT : 0 < T := exp_pos _
  have hT1 : 1 ≤ T := one_le_exp_iff.mpr (by linarith)
  have hX0 : 0 < X := by linarith
  refine ⟨(T * X)⁻¹, by positivity, ?_⟩
  intro x hx
  rw [inv_inv] at hx
  have hy : X ≤ x / T := (le_div_iff₀ hT).2 (by simpa [mul_comm] using hx)
  have hxp : 0 < x := (mul_pos hT hX0).trans_le hx
  have hyx : x / T ≤ x := div_le_self hxp.le hT1
  have h₁ := (abs_le.mp (h x (hy.trans hyx))).1
  have h₂ := (abs_le.mp (h (x/T) hy)).2
  rw [log_div hxp.ne' hT.ne', show log T = 2 * D + 1 from log_exp _] at h₂
  have hh : 1 ≤ reciprocal a x - reciprocal a (x / T) := by linarith
  calc
    (T * X)⁻¹ * x ≤ T⁻¹ * x := by
      gcongr
      exact le_mul_of_one_le_right hT.le hX
    _ = x / T := by ring
    _ ≤ (x / T) * (reciprocal a x - reciprocal a (x/T)) :=
      le_mul_of_one_le_right (div_pos hxp hT).le hh
    _ ≤ _ := reciprocal_interval ha (div_pos hxp hT) hyx

/-- **Shapiro's Tauberian theorem.** Let $a(n)\ge 0$ for every positive integer $n$. If
$\sum_{1\le n\le x}a(n)\lfloor x/n\rfloor=x\log x+O(x)$ as $x\to\infty$, then
$\sum_{1\le n\le x}a(n)/n=\log x+O(1)$. Moreover, writing $S(x)=\sum_{1\le n\le x}a(n)$,
there are constants $B\ge 0$ and $c>0$ such that $S(x)\le Bx$ for all $x\ge 0$ and
$S(x)\ge cx$ for all $x\ge 1/c$. See Eberl, *Elementary Facts About the Distribution of Primes*,
Archive of Formal Proofs, February 2019, theory `Shapiro_Tauberian`, §4.1, locale
`shapiro_tauberian`, lemmas `asymptotics`, `upper`, `lower`. -/
public theorem tauberian (a : ℕ → ℝ) (ha : ∀ n > 0, 0 ≤ a n)
    (h : (fun x : ℝ ↦ (∑ n ∈ Icc 1 ⌊x⌋₊, a n * ⌊x / n⌋₊) - x * log x) =O[atTop] id) :
    ((fun x : ℝ ↦ (∑ n ∈ Icc 1 ⌊x⌋₊, a n / n) - log x) =O[atTop] (fun _ ↦ (1 : ℝ))) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ x ≥ 0, (∑ n ∈ Icc 1 ⌊x⌋₊, a n) ≤ B * x) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ x ≥ c⁻¹, c * x ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, a n) := by
  obtain ⟨C, hC, hbound⟩ := h.exists_nonneg
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hbound.bound
  let X := max 1 X₀
  have hX : 1 ≤ X := le_max_left ..
  have hT (x : ℝ) (hx : X ≤ x) : |kernel a x - x * log x| ≤ C * x := by
    have hxp : 0 ≤ x := zero_le_one.trans (hX.trans hx)
    simpa only [Real.norm_eq_abs, id_eq, abs_of_nonneg hxp] using hX₀ x ((le_max_right ..).trans hx)
  obtain ⟨B, hB, hS⟩ := upper_bound ha hC hX hT
  have hA (x : ℝ) (hx : X ≤ x) : |reciprocal a x - log x| ≤ B + C := by
    have hxp : 0 < x := zero_lt_one.trans_le (hX.trans hx)
    have ht := abs_le.mp (hT x hx)
    have hF := floor_error ha hxp.le
    have hu := hS x hxp.le
    rw [abs_le]
    constructor
    · apply le_of_mul_le_mul_left (a := x) _ hxp
      nlinarith [mul_nonneg hB hxp.le, hF.1, ht.1]
    · apply le_of_mul_le_mul_left (a := x) _ hxp
      linarith [hF.2, ht.2]
  refine ⟨IsBigO.of_bound (B+C) ?_, ⟨B, hB, hS⟩, lower_bound ha (add_nonneg hB hC) hX hA⟩
  filter_upwards [eventually_ge_atTop X] with x hx
  simpa only [Real.norm_eq_abs, abs_one, mul_one] using hA x hx

end Shapiro
