/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.QuasispeciesLongGenome
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.ODE.Gronwall

/-!
# Long-genome limit of Eigen's quasispecies model: basins of the infinite system

For fitnesses `f : ℕ → ℝ` that are positive, with `f(k) < f(0)` for `k ≥ 1` and `f(k) → 1`, and
for `a > 0`, let `I(f)` be the set of `i` with `f(i) e^{-a} > 1` and `f(j) < f(i)` for all
`j > i` (`recordSet`), and let `y` solve the infinite class system of
`Domains.Biology.Dynamics.QuasispeciesLongGenome` started at a probability vector.

## Main statements

* `eigen_infinite_basins`: for every `i ∈ I(f)`, `y(t) → ρⁱ` coordinatewise iff `y(0)` lies in
  the basin of `i` (`InBasin`), and then `∑ₖ |yₖ(t) - ρⁱₖ| → 0`; if `f(i) e^{-a} ≠ 1` for every
  `i` with `f(j) < f(i)` for all `j > i`, and `y(0)` lies in no basin, every coordinate of `y(t)`
  tends to `0`.

## Proof outline

Let `m` be the leading index of `y(0)`. The coordinates below `m` vanish for all time and the
coordinates from `m` on become positive. The basin of `i` is entered exactly when `i` is the least
element of `I(f)` that is at least `m`; then `f(j) ≤ f(i)` for every `j ≥ m`. The ratios
`yₖ / yᵢ` solve a lower-triangular system in which `yᵢ` and the mean fitness cancel; by induction
on `k`, they tend to `0` for `k < i` (a quadratic damping) and to `ρⁱₖ / ρⁱᵢ` for `k > i` (a
linear damping with rate `f(i) e^{-a} - f(k) e^{-a}`). The reciprocal `1 / yᵢ` is bounded above
through a tail bound on the mean fitness and below by the partial sums of the ratios. Outside
every basin, all `f(j) e^{-a}`, `j ≥ m`, stay below some `μ < 1`; the ratios of the coordinates
to the tail mass `∑_{l ≥ K} y_l`, which grows at rate close to `1`, then tend to `0`.

## References

* J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1 (2017),
  Theorem 3.1 (basins of the infinite system).
-/

@[expose] public section

namespace WantedExt.Biology.Dynamics.QuasispeciesLongGenomeWanted

open Domains.Biology.Dynamics.QuasispeciesLongGenome Filter Topology
open scoped lp

/-- **Basin condition of the infinite quasispecies system.** For fitnesses `f : ℕ → ℝ`, a real
`a`, a sequence `y₀ : ℕ → ℝ` and an index `i`, let `I(f)` be the set of `j` with
`f(j) e^{-a} > 1` and `f(m) < f(j)` for all `m > j`, and let `i⁻` be the largest element of
`I(f)` smaller than `i`, or `-1` if there is none. The condition is that `y₀ₖ = 0` for every
`k ≤ i⁻` and `y₀ₘ > 0` for some `m` with `i⁻ < m ≤ i`.

Dalmau (2017), Theorem 3.1, uses this condition for `i = i_h ∈ I(f) = {i₁ < ⋯ < i_N}`, where
`i⁻ = i_{h-1}` with the convention `i₀ = -1`, for `a > 0` and fitnesses satisfying
Assumption (B): `f(0) > f(k) > 0` for `k ≥ 1` and `f(k) → 1`.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1
(2017), Theorem 3.1. -/
def InBasin (f : ℕ → ℝ) (a : ℝ) (y₀ : ℕ → ℝ) (i : ℕ) : Prop :=
  (∀ j ∈ recordSet f a, j < i → ∀ k ≤ j, y₀ k = 0) ∧
    ∃ m ≤ i, 0 < y₀ m ∧ ∀ j ∈ recordSet f a, j < i → j < m

variable {f : ℕ → ℝ} {a : ℝ}

/-! ### Scalar barrier arguments -/

-- If `u' ≤ -η < 0` wherever `u ≥ ε` (from some time on), then eventually `u ≤ ε`.
private theorem eventually_le_of_barrier {u u' : ℝ → ℝ} {T₀ : ℝ}
    (hu : ∀ t, T₀ ≤ t → HasDerivAt u (u' t) t)
    (h : ∀ ε > 0, ∃ T, ∃ η > 0, ∀ t, T ≤ t → ε ≤ u t → u' t ≤ -η) :
    ∀ ε > 0, ∀ᶠ t in atTop, u t ≤ ε := by
  intro ε hε
  obtain ⟨T, η, hη, hT⟩ := h ε hε
  have hT₁ : ∀ t, max T T₀ ≤ t → T₀ ≤ t := fun t ht => le_trans (le_max_right _ _) ht
  have hT₂ : ∀ t, max T T₀ ≤ t → T ≤ t := fun t ht => le_trans (le_max_left _ _) ht
  obtain ⟨t₁, ht₁, hut₁⟩ : ∃ t₁, max T T₀ ≤ t₁ ∧ u t₁ ≤ ε := by
    by_contra hcon
    push Not at hcon
    have hd : ∀ t, max T T₀ ≤ t → HasDerivAt (fun t => u t + η * t) (u' t + η * 1) t :=
      fun t ht => (hu t (hT₁ t ht)).add ((hasDerivAt_id' t).const_mul η)
    have hanti : AntitoneOn (fun t => u t + η * t) (Set.Ici (max T T₀)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici _)
        (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
      · rw [interior_Ici] at ht
        exact (hd t (le_of_lt ht)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at ht
        rw [(hd t (le_of_lt ht)).deriv]
        have := hT t (hT₂ t (le_of_lt ht)) (hcon t (le_of_lt ht)).le
        linarith
    obtain ⟨s, hs⟩ : ∃ s, s = max T T₀ + (|u (max T T₀)| + 1) / η := ⟨_, rfl⟩
    have hds : 0 ≤ (|u (max T T₀)| + 1) / η := by positivity
    have hsT : max T T₀ ≤ s := by linarith
    have h1 := hanti Set.self_mem_Ici hsT hsT
    have h2 := hcon s hsT
    have h3 : η * ((|u (max T T₀)| + 1) / η) = |u (max T T₀)| + 1 := by field_simp
    have h4 : η * s = η * max T T₀ + (|u (max T T₀)| + 1) := by rw [hs, mul_add, h3]
    simp only at h1
    linarith [le_abs_self (u (max T T₀))]
  refine eventually_atTop.2 ⟨t₁, fun t ht => ?_⟩
  exact image_le_of_deriv_right_lt_deriv_boundary' (f := u) (f' := u') (a := t₁) (b := t)
    (B := fun _ => ε) (B' := fun _ => 0)
    (fun s hs => (hu s (hT₁ s (le_trans ht₁ hs.1))).continuousAt.continuousWithinAt)
    (fun s hs => (hu s (hT₁ s (le_trans ht₁ hs.1))).hasDerivWithinAt) hut₁ continuousOn_const
    (fun s _ => hasDerivWithinAt_const _ _ _)
    (fun s hs heq => by
      have := hT s (hT₂ s (le_trans ht₁ hs.1)) heq.ge
      linarith) ⟨ht, le_rfl⟩

private theorem tendsto_zero_of_le_barrier {u : ℝ → ℝ} {T₀ : ℝ} (hnn : ∀ t, T₀ ≤ t → 0 ≤ u t)
    (hup : ∀ ε > 0, ∀ᶠ t in atTop, u t ≤ ε) : Tendsto u atTop (𝓝 0) :=
  tendsto_order.2 ⟨fun b hb => (eventually_ge_atTop T₀).mono fun t ht =>
      lt_of_lt_of_le hb (hnn t ht),
    fun b hb => (hup (b / 2) (by linarith)).mono fun t ht => by linarith⟩

private theorem tendsto_zero_of_two_barriers {v : ℝ → ℝ}
    (hup : ∀ ε > 0, ∀ᶠ t in atTop, v t ≤ ε) (hlo : ∀ ε > 0, ∀ᶠ t in atTop, -v t ≤ ε) :
    Tendsto v atTop (𝓝 0) :=
  tendsto_order.2 ⟨fun b hb => (hlo (-b / 2) (by linarith)).mono fun t ht => by linarith,
    fun b hb => (hup (b / 2) (by linarith)).mono fun t ht => by linarith⟩

-- If `u' ≥ -M u` from `T` on and `u(T) > 0`, then `u > 0` from `T` on.
private theorem pos_of_deriv_ge {u u' : ℝ → ℝ} {T M : ℝ}
    (hu : ∀ t, T ≤ t → HasDerivAt u (u' t) t) (hle : ∀ t, T ≤ t → -M * u t ≤ u' t)
    (hT : 0 < u T) : ∀ t, T ≤ t → 0 < u t := by
  have hd : ∀ t, T ≤ t → HasDerivAt (fun s => u s * Real.exp (M * s))
      (u' t * Real.exp (M * t) + u t * (Real.exp (M * t) * (M * 1))) t := fun t ht =>
    (hu t ht).mul (((hasDerivAt_id' t).const_mul M).exp)
  have hmono : MonotoneOn (fun s => u s * Real.exp (M * s)) (Set.Ici T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici T)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht
      exact (hd t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      rw [(hd t (le_of_lt ht)).deriv]
      have h1 := hle t (le_of_lt ht)
      have h2 := Real.exp_pos (M * t)
      nlinarith [mul_nonneg (show 0 ≤ u' t + M * u t by linarith) h2.le]
  intro t ht
  have h := hmono Set.self_mem_Ici ht ht
  simp only at h
  have h0 : 0 < u T * Real.exp (M * T) := mul_pos hT (Real.exp_pos _)
  exact (mul_pos_iff_of_pos_right (Real.exp_pos (M * t))).1 (lt_of_lt_of_le h0 h)

/-! ### The infinite class system -/

-- The Poisson weight `e^{-a} aᵐ / m!`.
private noncomputable def pw (a : ℝ) (m : ℕ) : ℝ := Real.exp (-a) * a ^ m / m.factorial

private theorem pw_pos (ha : 0 < a) (m : ℕ) : 0 < pw a m := by
  unfold pw
  positivity

private theorem field_eq (z : ℕ → ℝ) (k : ℕ) :
    infiniteField f a z k = f k * Real.exp (-a) * z k +
      ∑ i ∈ Finset.range k, z i * f i * pw a (k - i) - z k * ∑' i, z i * f i := by
  rw [infiniteField, Finset.sum_range_succ, Nat.sub_self]
  simp only [pw, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  ring

private theorem sum_pw_le (ha : 0 ≤ a) (n : ℕ) : ∑ m ∈ Finset.range n, pw a m ≤ 1 := by
  have h := Real.sum_le_exp_of_nonneg ha n
  have h2 : ∑ m ∈ Finset.range n, pw a m =
      Real.exp (-a) * ∑ m ∈ Finset.range n, a ^ m / m.factorial := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by unfold pw; ring
  rw [h2]
  calc Real.exp (-a) * ∑ m ∈ Finset.range n, a ^ m / m.factorial
      ≤ Real.exp (-a) * Real.exp a := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private theorem sum_conv_le_sum (ha : 0 ≤ a) {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j) (n : ℕ) :
    ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), g j * pw a (k - j) ≤
      ∑ j ∈ Finset.range n, g j := by
  rw [Finset.sum_range_diag_flip n (fun j m => g j * pw a m)]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum]
  calc g j * ∑ m ∈ Finset.range (n - j), pw a m ≤ g j * 1 :=
        mul_le_mul_of_nonneg_left (sum_pw_le ha _) (hg j)
    _ = g j := mul_one _

private theorem summable_lp (z : ℓ¹(ℕ, ℝ)) : Summable fun i => z i := by
  have h : Summable fun i => ‖z i‖ := by
    simpa using (lp.memℓp z).summable (by norm_num : 0 < (1 : ENNReal).toReal)
  exact h.of_norm

private theorem coord_hasDerivAt {y : ℝ → ℓ¹(ℕ, ℝ)} (hy : IsInfiniteSolution f a y) (k : ℕ)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fun s => y s k) (infiniteField f a (y t) k) t := by
  obtain ⟨v, hv, hvf⟩ := hy t ht
  have h := (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 k).hasFDerivAt.comp_hasDerivAt t hv
  rw [← congrFun hvf k]
  exact h

private theorem mean_le {z : ℕ → ℝ} (hz : HasSum z 1) (hz0 : ∀ k, 0 ≤ z k)
    (hf0 : ∀ k, 0 < f k) {B : ℝ} (hB : ∀ k, f k ≤ B) :
    Summable (fun k => z k * f k) ∧ 0 ≤ ∑' k, z k * f k ∧ ∑' k, z k * f k ≤ B := by
  have hs : Summable fun k => z k * f k :=
    (hz.summable.mul_right B).of_nonneg_of_le (fun k => mul_nonneg (hz0 k) (hf0 k).le)
      fun k => mul_le_mul_of_nonneg_left (hB k) (hz0 k)
  refine ⟨hs, tsum_nonneg fun k => mul_nonneg (hz0 k) (hf0 k).le, ?_⟩
  have := hasSum_le (fun k => mul_le_mul_of_nonneg_left (hB k) (hz0 k)) hs.hasSum
    (hz.mul_right B)
  simpa using this

private theorem hasSum_split {z : ℕ → ℝ} (hz : HasSum z 1) (c : ℝ) (K : ℕ) :
    HasSum (fun k => c * z k + if k < K then z k * (f k - c) else 0)
      (c + ∑ k ∈ Finset.range K, z k * (f k - c)) := by
  have h2 : HasSum (fun k => if k < K then z k * (f k - c) else 0)
      (∑ k ∈ Finset.range K, if k < K then z k * (f k - c) else 0) :=
    hasSum_sum_of_ne_finset_zero fun k hk => by
      rw [Finset.mem_range] at hk
      simp [hk]
  have h3 : (∑ k ∈ Finset.range K, if k < K then z k * (f k - c) else 0) =
      ∑ k ∈ Finset.range K, z k * (f k - c) :=
    Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.1 hk]
  rw [h3] at h2
  convert (hz.mul_left c).add h2 using 1
  rw [mul_one]

private theorem tsum_mul_le {z : ℕ → ℝ} (hz : HasSum z 1) (hz0 : ∀ k, 0 ≤ z k)
    (hs : Summable fun k => z k * f k) {c : ℝ} {K : ℕ} (hc : ∀ k, K ≤ k → f k ≤ c) :
    ∑' k, z k * f k ≤ c + ∑ k ∈ Finset.range K, z k * (f k - c) := by
  refine hasSum_le (fun k => ?_) hs.hasSum (hasSum_split hz c K)
  split_ifs with hk
  · exact le_of_eq (by ring)
  · rw [add_zero, mul_comm c]
    exact mul_le_mul_of_nonneg_left (hc k (not_lt.1 hk)) (hz0 k)

private theorem le_tsum_mul {z : ℕ → ℝ} (hz : HasSum z 1) (hz0 : ∀ k, 0 ≤ z k)
    (hs : Summable fun k => z k * f k) {c : ℝ} {K : ℕ} (hc : ∀ k, K ≤ k → c ≤ f k) :
    c + ∑ k ∈ Finset.range K, z k * (f k - c) ≤ ∑' k, z k * f k := by
  refine hasSum_le (fun k => ?_) (hasSum_split hz c K) hs.hasSum
  split_ifs with hk
  · exact le_of_eq (by ring)
  · rw [add_zero, mul_comm c]
    exact mul_le_mul_of_nonneg_left (hc k (not_lt.1 hk)) (hz0 k)

-- The coordinates below the leading index of `y(0)` vanish for all time.
private theorem eq_zero_below (hf0 : ∀ k, 0 < f k) {B : ℝ} (hB : ∀ k, f k ≤ B)
    {y : ℝ → ℓ¹(ℕ, ℝ)} (hy : IsInfiniteSolution f a y)
    (hE : ∀ t, 0 ≤ t → (∀ k, 0 ≤ y t k) ∧ HasSum (fun k => y t k) 1) {m : ℕ}
    (hm : ∀ k < m, y 0 k = 0) : ∀ k < m, ∀ t, 0 ≤ t → y t k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk t ht
    have hder : ∀ s, 0 ≤ s → HasDerivAt (fun s => y s k)
        ((f k * Real.exp (-a) - ∑' i, y s i * f i) * y s k) s := by
      intro s hs
      convert coord_hasDerivAt hy k hs using 1
      rw [field_eq, Finset.sum_eq_zero fun i hi => by
        rw [ih i (Finset.mem_range.1 hi) (by have := Finset.mem_range.1 hi; omega) s hs]; ring]
      ring
    have hbd : ∀ s, 0 ≤ s →
        |f k * Real.exp (-a) - ∑' i, y s i * f i| ≤ |f k * Real.exp (-a)| + B := by
      intro s hs
      obtain ⟨-, h0, h1⟩ := mean_le (hE s hs).2 (hE s hs).1 hf0 hB
      rw [abs_le]
      constructor <;>
        linarith [abs_nonneg (f k * Real.exp (-a)), le_abs_self (f k * Real.exp (-a)),
          neg_abs_le (f k * Real.exp (-a))]
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s => y s k)
      (f' := fun s => (f k * Real.exp (-a) - ∑' i, y s i * f i) * y s k) (δ := 0)
      (K := |f k * Real.exp (-a)| + B) (ε := 0) (a := 0) (b := t)
      (fun s hs => (hder s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hder s hs.1).hasDerivWithinAt)
      (by simp [hm k hk])
      (fun s hs => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, add_zero]
        exact mul_le_mul_of_nonneg_right (hbd s hs.1) (abs_nonneg _)) t ⟨ht, le_rfl⟩
    rw [gronwallBound_ε0_δ0] at h
    exact norm_le_zero_iff.1 h

-- The coordinates from the leading index of `y(0)` on are eventually positive.
private theorem eventually_pos (ha : 0 < a) (hf0 : ∀ k, 0 < f k) {B : ℝ} (hB : ∀ k, f k ≤ B)
    {y : ℝ → ℓ¹(ℕ, ℝ)} (hy : IsInfiniteSolution f a y)
    (hE : ∀ t, 0 ≤ t → (∀ k, 0 ≤ y t k) ∧ HasSum (fun k => y t k) 1) {m : ℕ}
    (hm : 0 < y 0 m) : ∀ n, ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → 0 < y t (m + n) := by
  have hge : ∀ k s, 0 ≤ s → -B * y s k ≤ infiniteField f a (y s) k := by
    intro k s hs
    obtain ⟨-, -, h1⟩ := mean_le (hE s hs).2 (hE s hs).1 hf0 hB
    rw [field_eq]
    have hsum : 0 ≤ ∑ i ∈ Finset.range k, y s i * f i * pw a (k - i) :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg ((hE s hs).1 i) (hf0 i).le) (pw_pos ha _).le
    have hyk := (hE s hs).1 k
    have hfk : 0 ≤ f k * Real.exp (-a) := mul_nonneg (hf0 k).le (Real.exp_pos _).le
    nlinarith [mul_nonneg hfk hyk, mul_le_mul_of_nonneg_left h1 hyk]
  intro n
  induction n with
  | zero =>
    exact ⟨0, le_rfl, pos_of_deriv_ge (fun t ht => coord_hasDerivAt hy _ ht)
      (fun t ht => hge _ t ht) hm⟩
  | succ n ih =>
    obtain ⟨T, hT0, hT⟩ := ih
    obtain ⟨t₁, ht₁, hpos⟩ : ∃ t₁, T ≤ t₁ ∧ 0 < y t₁ (m + (n + 1)) := by
      by_contra hcon
      push Not at hcon
      have hz : ∀ s, T < s → y s (m + (n + 1)) = 0 := fun s hs =>
        le_antisymm (hcon s hs.le) ((hE s (by linarith)).1 _)
      have hd0 : HasDerivAt (fun s => y s (m + (n + 1))) 0 (T + 1) :=
        (hasDerivAt_const (T + 1) (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : T < T + 1)) fun s hs => hz s hs)
      have hd := coord_hasDerivAt hy (m + (n + 1)) (by linarith : (0 : ℝ) ≤ T + 1)
      have heq := hd.unique hd0
      rw [field_eq, hz (T + 1) (by linarith)] at heq
      have hlt : 0 < ∑ i ∈ Finset.range (m + (n + 1)),
          y (T + 1) i * f i * pw a (m + (n + 1) - i) := by
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum
          (f := fun i => y (T + 1) i * f i * pw a (m + (n + 1) - i))
          (fun i _ => mul_nonneg (mul_nonneg ((hE _ (by linarith)).1 i) (hf0 i).le)
            (pw_pos ha _).le) (Finset.mem_range.2 (show m + n < m + (n + 1) by omega)))
        exact mul_pos (mul_pos (hT _ (by linarith)) (hf0 _)) (pw_pos ha _)
      simp only [mul_zero, zero_mul, sub_zero, zero_add] at heq
      linarith
    exact ⟨t₁, le_trans hT0 ht₁, pos_of_deriv_ge
      (fun t ht => coord_hasDerivAt hy _ (by linarith)) (fun t ht => hge _ t (by linarith)) hpos⟩

-- From `j` with `f(j) > 1` on, the last maximizer of `f` is a strict record from the right.
private theorem exists_record_ge (hlim : Tendsto f atTop (𝓝 1)) {j : ℕ} (hj : 1 < f j) :
    ∃ r, j ≤ r ∧ f j ≤ f r ∧ ∀ l, r < l → f l < f r := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hj))
  have hjN : j ≤ N := by
    by_contra h
    push Not at h
    exact lt_irrefl _ (hN j h.le)
  have hs : (Finset.Icc j N).Nonempty := ⟨j, Finset.mem_Icc.2 ⟨le_rfl, hjN⟩⟩
  obtain ⟨m, hm, hmax⟩ := (Finset.Icc j N).exists_max_image f hs
  have hs' : ((Finset.Icc j N).filter (fun l => f m ≤ f l)).Nonempty :=
    ⟨m, Finset.mem_filter.2 ⟨hm, le_rfl⟩⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ((Finset.Icc j N).filter (fun l => f m ≤ f l)).max' hs' := ⟨_, rfl⟩
  have hrmem : r ∈ (Finset.Icc j N).filter (fun l => f m ≤ f l) := by
    rw [hr]
    exact Finset.max'_mem _ _
  obtain ⟨hrs, hrm⟩ := Finset.mem_filter.1 hrmem
  have hrN := Finset.mem_Icc.1 hrs
  have hfj : f j ≤ f r := le_trans (hmax j (Finset.mem_Icc.2 ⟨le_rfl, hjN⟩)) hrm
  refine ⟨r, hrN.1, hfj, fun l hl => ?_⟩
  by_cases hlN : l ≤ N
  · have hls : l ∈ Finset.Icc j N := Finset.mem_Icc.2 ⟨by omega, hlN⟩
    by_contra hcon
    push Not at hcon
    have hl' : l ∈ (Finset.Icc j N).filter (fun l => f m ≤ f l) :=
      Finset.mem_filter.2 ⟨hls, le_trans hrm hcon⟩
    have := Finset.le_max' _ l hl'
    rw [← hr] at this
    omega
  · exact lt_of_lt_of_le (hN l (by omega)) hfj

private theorem exists_lt_one_bound (ha : 0 < a) (hlim : Tendsto f atTop (𝓝 1)) {m : ℕ}
    (hlt : ∀ j, m ≤ j → f j * Real.exp (-a) < 1) :
    ∃ μ, μ < 1 ∧ ∀ j, m ≤ j → f j * Real.exp (-a) ≤ μ := by
  have he : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have h1 : Tendsto (fun j => f j * Real.exp (-a)) atTop (𝓝 (Real.exp (-a))) := by
    simpa using hlim.mul_const (Real.exp (-a))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually
    (gt_mem_nhds (show Real.exp (-a) < (Real.exp (-a) + 1) / 2 by linarith)))
  have hfin : ∀ n, ∃ μ, μ < 1 ∧ ∀ j < n, m ≤ j → f j * Real.exp (-a) ≤ μ := by
    intro n
    induction n with
    | zero => exact ⟨0, zero_lt_one, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ n ih =>
      obtain ⟨μ, hμ, hμb⟩ := ih
      by_cases hn : m ≤ n
      · refine ⟨max μ (f n * Real.exp (-a)), max_lt hμ (hlt n hn), fun j hj hmj => ?_⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hj | hj
        · exact le_trans (hμb j hj hmj) (le_max_left _ _)
        · rw [hj]
          exact le_max_right _ _
      · exact ⟨μ, hμ, fun j hj hmj => hμb j (by omega) hmj⟩
  obtain ⟨μ, hμ, hμb⟩ := hfin N
  refine ⟨max μ ((Real.exp (-a) + 1) / 2), max_lt hμ (by linarith), fun j hj => ?_⟩
  by_cases hjN : j < N
  · exact le_trans (hμb j hjN hj) (le_max_left _ _)
  · exact le_trans (hN j (not_lt.1 hjN)).le (le_max_right _ _)

/-! ### Convergence inside a basin -/

private noncomputable def ratio (y : ℝ → ℓ¹(ℕ, ℝ)) (i k : ℕ) (t : ℝ) : ℝ := y t k / y t i

private noncomputable def feed (f : ℕ → ℝ) (a : ℝ) (y : ℝ → ℓ¹(ℕ, ℝ)) (i k : ℕ) (t : ℝ) : ℝ :=
  ∑ l ∈ Finset.range k, ratio y i l t * f l * pw a (k - l)

private theorem ratio_hasDerivAt {y : ℝ → ℓ¹(ℕ, ℝ)} {i k : ℕ} {t : ℝ}
    (hk : HasDerivAt (fun s => y s k) (infiniteField f a (y t) k) t)
    (hi : HasDerivAt (fun s => y s i) (infiniteField f a (y t) i) t) (hne : y t i ≠ 0) :
    HasDerivAt (ratio y i k) ((f k * Real.exp (-a) - f i * Real.exp (-a)) * ratio y i k t +
      feed f a y i k t - ratio y i k t * feed f a y i i t) t := by
  refine (hk.fun_div hi hne).congr_deriv ?_
  have hs : ∀ n, feed f a y i n t =
      (∑ l ∈ Finset.range n, y t l * f l * pw a (n - l)) / y t i := by
    intro n
    rw [feed, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => by simp only [ratio]; ring
  rw [hs, hs, field_eq, field_eq]
  simp only [ratio]
  field_simp
  ring

private theorem coreA (ha : 0 < a) (hf0 : ∀ k, 0 < f k) {B : ℝ} (hB : ∀ k, f k ≤ B)
    (hlim : Tendsto f atTop (𝓝 1)) {y : ℝ → ℓ¹(ℕ, ℝ)} (hy : IsInfiniteSolution f a y)
    (hE : ∀ t, 0 ≤ t → (∀ k, 0 ≤ y t k) ∧ HasSum (fun k => y t k) 1) {m i : ℕ}
    (hi : i ∈ recordSet f a) (hle : ∀ j, m ≤ j → f j ≤ f i)
    (hzero : ∀ k < m, ∀ t, 0 ≤ t → y t k = 0) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : ∀ t, T ≤ t → 0 < y t i) {ρ : ℕ → ℝ} (hρ : IsStationaryProb f a ρ)
    (hρz : ∀ k < i, ρ k = 0) (hρi : 0 < ρ i) :
    ∀ k, Tendsto (fun t => y t k) atTop (𝓝 (ρ k)) := by
  obtain ⟨hi1, hrec⟩ := hi
  obtain ⟨hρ0, hρ1, hρf⟩ := hρ
  have hρne := hρi.ne'
  have hd : ∀ k t, T ≤ t → HasDerivAt (fun s => y s k) (infiniteField f a (y t) k) t :=
    fun k t ht => coord_hasDerivAt hy k (le_trans hT0 ht)
  have hnn : ∀ k t, T ≤ t → 0 ≤ ratio y i k t := fun k t ht =>
    div_nonneg ((hE t (le_trans hT0 ht)).1 k) (hT t ht).le
  have hfeed_nn : ∀ k t, T ≤ t → 0 ≤ feed f a y i k t := fun k t ht =>
    Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (hnn l t ht) (hf0 l).le) (pw_pos ha _).le
  have hrd : ∀ k t, T ≤ t → HasDerivAt (ratio y i k)
      ((f k * Real.exp (-a) - f i * Real.exp (-a)) * ratio y i k t + feed f a y i k t -
        ratio y i k t * feed f a y i i t) t := fun k t ht =>
    ratio_hasDerivAt (hd k t ht) (hd i t ht) (hT t ht).ne'
  -- the ratios below `i` tend to `0`
  have hA1 : ∀ j, j < i → Tendsto (ratio y i j) atTop (𝓝 0) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      by_cases hjm : j < m
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 0] with t ht
        simp [ratio, hzero j hjm t ht]
      · push Not at hjm
        have hh : Tendsto (fun t => feed f a y i j t) atTop (𝓝 0) := by
          have := tendsto_finsetSum (Finset.range j) fun l hl =>
            ((ih l (Finset.mem_range.1 hl) (by have := Finset.mem_range.1 hl; omega)).mul_const
              (f l)).mul_const (pw a (j - l))
          simp only [zero_mul, Finset.sum_const_zero] at this
          exact this
        have hβ : 0 < f j * pw a (i - j) := mul_pos (hf0 j) (pw_pos ha _)
        have hfj : f j * Real.exp (-a) ≤ f i * Real.exp (-a) :=
          mul_le_mul_of_nonneg_right (hle j hjm) (Real.exp_pos _).le
        refine tendsto_zero_of_le_barrier (T₀ := T) (fun t ht => hnn j t ht)
          (eventually_le_of_barrier (fun t ht => hrd j t ht) fun ε hε => ?_)
        obtain ⟨T', hT'⟩ := eventually_atTop.1 (hh.eventually
          (gt_mem_nhds (show (0 : ℝ) < f j * pw a (i - j) * ε ^ 2 / 2 by positivity)))
        refine ⟨max T T', f j * pw a (i - j) * ε ^ 2 / 2, by positivity, fun t ht hεt => ?_⟩
        have htT : T ≤ t := le_trans (le_max_left _ _) ht
        have hg : ratio y i j t * f j * pw a (i - j) ≤ feed f a y i i t :=
          Finset.single_le_sum (f := fun l => ratio y i l t * f l * pw a (i - l))
            (fun l _ => mul_nonneg (mul_nonneg (hnn l t htT) (hf0 l).le) (pw_pos ha _).le)
            (Finset.mem_range.2 hj)
        have h1 := hT' t (le_trans (le_max_right _ _) ht)
        have h2 := hnn j t htT
        have e1 := mul_le_mul_of_nonneg_right hfj h2
        have e2 := mul_le_mul_of_nonneg_left hg h2
        have e3 : ε * ε ≤ ratio y i j t * ratio y i j t := mul_self_le_mul_self hε.le hεt
        have e4 := mul_le_mul_of_nonneg_left e3 hβ.le
        nlinarith
  -- the mean fitness of `ρ` and its stationary recursion
  have hmean : ∑' l, ρ l * f l = f i * Real.exp (-a) := by
    have h := hρf i
    rw [field_eq, Finset.sum_eq_zero fun l hl => by rw [hρz l (Finset.mem_range.1 hl)]; ring] at h
    have h2 : ρ i * (f i * Real.exp (-a) - ∑' l, ρ l * f l) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hρne
    · linarith
  have hstat : ∀ k, ∑ l ∈ Finset.range k, ρ l / ρ i * f l * pw a (k - l) =
      (f i * Real.exp (-a) - f k * Real.exp (-a)) * (ρ k / ρ i) := by
    intro k
    have h := hρf k
    rw [field_eq, hmean] at h
    have hs : ∑ l ∈ Finset.range k, ρ l / ρ i * f l * pw a (k - l) =
        (∑ l ∈ Finset.range k, ρ l * f l * pw a (k - l)) / ρ i := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hs, mul_div_assoc']
    congr 1
    linear_combination h
  have hg0 : Tendsto (fun t => feed f a y i i t) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range i) fun l hl =>
      ((hA1 l (Finset.mem_range.1 hl)).mul_const (f l)).mul_const (pw a (i - l))
    simp only [zero_mul, Finset.sum_const_zero] at this
    exact this
  -- all the ratios converge
  have hA2 : ∀ k, Tendsto (ratio y i k) atTop (𝓝 (ρ k / ρ i)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases lt_trichotomy k i with hk | hk | hk
      · rw [hρz k hk, zero_div]
        exact hA1 k hk
      · rw [hk, div_self hρne]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop T] with t ht
        simp only [ratio]
        exact (div_self (hT t ht).ne').symm
      · have hfk : f k * Real.exp (-a) < f i * Real.exp (-a) :=
          mul_lt_mul_of_pos_right (hrec k hk) (Real.exp_pos _)
        obtain ⟨γ, hγdef⟩ : ∃ γ, γ = f i * Real.exp (-a) - f k * Real.exp (-a) := ⟨_, rfl⟩
        have hγ : 0 < γ := by rw [hγdef]; linarith
        have hh : Tendsto (fun t => feed f a y i k t) atTop (𝓝 (γ * (ρ k / ρ i))) := by
          have := tendsto_finsetSum (Finset.range k) fun l hl =>
            ((ih l (Finset.mem_range.1 hl)).mul_const (f l)).mul_const (pw a (k - l))
          rw [hstat k, ← hγdef] at this
          exact this
        have e0 : ∀ t, (f k * Real.exp (-a) - f i * Real.exp (-a)) * ratio y i k t =
            -γ * ratio y i k t := fun t => by rw [hγdef]; ring
        have hup : ∀ ε > 0, ∀ᶠ t in atTop, ratio y i k t - ρ k / ρ i ≤ ε := by
          refine eventually_le_of_barrier (T₀ := T)
            (fun t ht => (hrd k t ht).sub_const (ρ k / ρ i)) fun ε hε => ?_
          have hγε : 0 < γ * ε / 2 := by positivity
          obtain ⟨T', hT'⟩ := eventually_atTop.1 (hh.eventually
            (gt_mem_nhds (show γ * (ρ k / ρ i) < γ * (ρ k / ρ i) + γ * ε / 2 by linarith)))
          refine ⟨max T T', γ * ε / 2, hγε, fun t ht hεt => ?_⟩
          have htT : T ≤ t := le_trans (le_max_left _ _) ht
          have h1 := hT' t (le_trans (le_max_right _ _) ht)
          have h2 := mul_nonneg (hnn k t htT) (hfeed_nn i t htT)
          have e1 : γ * (ρ k / ρ i + ε) ≤ γ * ratio y i k t :=
            mul_le_mul_of_nonneg_left (by linarith) hγ.le
          rw [e0]
          nlinarith
        obtain ⟨T1, hT1⟩ := eventually_atTop.1 (hup 1 one_pos)
        have hlo : ∀ ε > 0, ∀ᶠ t in atTop, -(ratio y i k t - ρ k / ρ i) ≤ ε := by
          refine eventually_le_of_barrier (T₀ := T)
            (fun t ht => ((hrd k t ht).sub_const (ρ k / ρ i)).neg) fun ε hε => ?_
          have hγε : 0 < γ * ε / 4 := by positivity
          have ev1 := hh.eventually
            (lt_mem_nhds (show γ * (ρ k / ρ i) - γ * ε / 4 < γ * (ρ k / ρ i) by linarith))
          have ev2 := (hg0.const_mul (ρ k / ρ i + 1)).eventually
            (gt_mem_nhds (show (ρ k / ρ i + 1) * 0 < γ * ε / 4 by rw [mul_zero]; exact hγε))
          obtain ⟨T', hT'⟩ := eventually_atTop.1 (ev1.and ev2)
          refine ⟨max (max T T1) T', γ * ε / 2, by positivity, fun t ht hεt => ?_⟩
          have htT : T ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
          have htT1 : T1 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
          obtain ⟨h1, h2⟩ := hT' t (le_trans (le_max_right _ _) ht)
          have h3 := hT1 t htT1
          have h4 : ratio y i k t * feed f a y i i t ≤ (ρ k / ρ i + 1) * feed f a y i i t :=
            mul_le_mul_of_nonneg_right (by linarith) (hfeed_nn i t htT)
          have e5 : γ * ratio y i k t ≤ γ * (ρ k / ρ i - ε) :=
            mul_le_mul_of_nonneg_left (by linarith) hγ.le
          rw [e0]
          nlinarith
        have hv := (tendsto_zero_of_two_barriers hup hlo).add_const (ρ k / ρ i)
        simp only [sub_add_cancel, zero_add] at hv
        exact hv
  -- the reciprocal of the leading coordinate
  have hQd : ∀ t, T ≤ t → HasDerivAt (fun s => 1 / y s i)
      ((0 * y t i - 1 * infiniteField f a (y t) i) / y t i ^ 2) t :=
    fun t ht => (hasDerivAt_const t (1 : ℝ)).fun_div (hd i t ht) (hT t ht).ne'
  obtain ⟨c, hc1, hcl⟩ : ∃ c, 1 < c ∧ c < f i * Real.exp (-a) :=
    ⟨(1 + f i * Real.exp (-a)) / 2, by linarith, by linarith⟩
  have hsρ : Summable fun k => ρ k * f k := (mean_le hρ1 hρ0 hf0 hB).1
  have hQup : ∀ ε > 0, ∀ᶠ t in atTop, 1 / y t i ≤ 1 / ρ i + ε := by
    intro ε hε
    obtain ⟨κ, hκdef⟩ : ∃ κ, κ = f i * Real.exp (-a) - c := ⟨_, rfl⟩
    have hκ : 0 < κ := by rw [hκdef]; linarith
    obtain ⟨δ, hδdef⟩ : ∃ δ, δ = κ * ε * ρ i / (2 * c) := ⟨_, rfl⟩
    have hc0 : 0 < c := by linarith
    have hδ : 0 < δ := by rw [hδdef]; exact div_pos (mul_pos (mul_pos hκ hε) hρi) (by linarith)
    have hcδ : c * δ = κ * ε * ρ i / 2 := by rw [hδdef]; field_simp
    obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hc1))
    obtain ⟨N2, hN2⟩ := eventually_atTop.1
      (hρ1.tendsto_sum_nat.eventually (lt_mem_nhds (show 1 - δ < 1 by linarith)))
    obtain ⟨K, hK1, hK2⟩ : ∃ K, N1 ≤ K ∧ N2 ≤ K := ⟨max N1 N2, le_max_left _ _, le_max_right _ _⟩
    have hfK : ∀ k, K ≤ k → f k ≤ c := fun k hk => (hN1 k (le_trans hK1 hk)).le
    have hρK := hN2 K hK2
    have hPK : ∑ k ∈ Finset.range K, ρ k * f k ≤ f i * Real.exp (-a) := by
      rw [← hmean]
      exact hsρ.sum_le_tsum _ (fun k _ => mul_nonneg (hρ0 k) (hf0 k).le)
    obtain ⟨H, hHdef⟩ : ∃ H, H = ∑ k ∈ Finset.range K, ρ k / ρ i * (f k - c) := ⟨_, rfl⟩
    have hH : H * ρ i ≤ κ + c * δ := by
      have e : H * ρ i = ∑ k ∈ Finset.range K, ρ k * f k - c * ∑ k ∈ Finset.range K, ρ k := by
        rw [hHdef, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by field_simp
      have := mul_le_mul_of_nonneg_left hρK.le hc0.le
      rw [e, hκdef]
      nlinarith
    have hHlim : Tendsto (fun t => ∑ k ∈ Finset.range K, ratio y i k t * (f k - c)) atTop
        (𝓝 H) := by
      rw [hHdef]
      exact tendsto_finsetSum _ fun k _ => (hA2 k).mul_const _
    have hW : ∀ ε' > 0, ∀ᶠ t in atTop, 1 / y t i - H / κ ≤ ε' := by
      refine eventually_le_of_barrier (T₀ := T) (fun t ht => (hQd t ht).sub_const (H / κ))
        fun ε' hε' => ?_
      have hκε : 0 < κ * ε' / 2 := by positivity
      obtain ⟨T', hT'⟩ := eventually_atTop.1 (hHlim.eventually
        (gt_mem_nhds (show H < H + κ * ε' / 2 by linarith)))
      refine ⟨max T T', κ * ε' / 2, hκε, fun t ht hεt => ?_⟩
      have htT : T ≤ t := le_trans (le_max_left _ _) ht
      have h1 := hT' t (le_trans (le_max_right _ _) ht)
      obtain ⟨hy0, hy1⟩ := hE t (le_trans hT0 htT)
      obtain ⟨hs, -, -⟩ := mean_le hy1 hy0 hf0 hB
      have hφ := tsum_mul_le hy1 hy0 hs hfK
      have hyi := hT t htT
      have hSi : 0 ≤ ∑ l ∈ Finset.range i, y t l * f l * pw a (i - l) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (hy0 l) (hf0 l).le) (pw_pos ha _).le
      have hsum : ∑ k ∈ Finset.range K, ratio y i k t * (f k - c) =
          (∑ k ∈ Finset.range K, y t k * (f k - c)) / y t i := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ => by simp only [ratio]; ring
      rw [hsum] at h1
      have h1' := (div_lt_iff₀ hyi).1 h1
      have hεt' : κ * ε' * y t i ≤ κ - H * y t i := by
        have h5 := mul_le_mul_of_nonneg_left hεt (le_of_lt (mul_pos hκ hyi))
        have e : κ * y t i * (1 / y t i - H / κ) = κ - H * y t i := by field_simp
        nlinarith
      have hk1 : ∑ k ∈ Finset.range K, y t k * (f k - c) - κ < -(κ * ε' / 2) * y t i := by
        nlinarith
      have hk2 := mul_lt_mul_of_pos_left hk1 hyi
      have hk3 := mul_le_mul_of_nonneg_left hφ hyi.le
      have hyκ : y t i * κ = y t i * (f i * Real.exp (-a)) - y t i * c := by rw [hκdef]; ring
      rw [field_eq, div_le_iff₀ (pow_pos hyi 2)]
      nlinarith
    have hWle : H / κ ≤ 1 / ρ i + ε / 2 := by
      rw [div_le_iff₀ hκ]
      have e : (1 / ρ i + ε / 2) * κ = (κ + κ * ε * ρ i / 2) / ρ i := by field_simp
      rw [e, le_div_iff₀ hρi]
      linarith
    filter_upwards [hW (ε / 2) (by linarith)] with t ht
    linarith
  have hQlo : ∀ ε > 0, ∀ᶠ t in atTop, 1 / ρ i - ε ≤ 1 / y t i := by
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hρ1.tendsto_sum_nat.eventually
      (lt_mem_nhds (show 1 - ε * ρ i / 2 < 1 by have := mul_pos hε hρi; linarith)))
    have hlimN : Tendsto (fun t => ∑ k ∈ Finset.range N, ratio y i k t) atTop
        (𝓝 (∑ k ∈ Finset.range N, ρ k / ρ i)) := tendsto_finsetSum _ fun k _ => hA2 k
    have hval : 1 / ρ i - ε < ∑ k ∈ Finset.range N, ρ k / ρ i := by
      rw [← Finset.sum_div, lt_div_iff₀ hρi]
      have := hN N le_rfl
      have e : (1 / ρ i - ε) * ρ i = 1 - ε * ρ i := by field_simp
      have := mul_pos hε hρi
      linarith
    filter_upwards [hlimN.eventually (lt_mem_nhds hval), eventually_ge_atTop T] with t h1 ht
    have hsum : ∑ k ∈ Finset.range N, ratio y i k t = (∑ k ∈ Finset.range N, y t k) / y t i := by
      rw [Finset.sum_div]
      rfl
    have hle1 : ∑ k ∈ Finset.range N, y t k ≤ 1 :=
      sum_le_hasSum _ (fun k _ => (hE t (le_trans hT0 ht)).1 k) (hE t (le_trans hT0 ht)).2
    rw [hsum] at h1
    have := div_le_div_of_nonneg_right hle1 (hT t ht).le
    linarith
  have hQ : Tendsto (fun t => 1 / y t i) atTop (𝓝 (1 / ρ i)) :=
    tendsto_order.2 ⟨fun b hb => (hQlo ((1 / ρ i - b) / 2) (by linarith)).mono fun t ht => by
        linarith,
      fun b hb => (hQup ((b - 1 / ρ i) / 2) (by linarith)).mono fun t ht => by linarith⟩
  have hyi : Tendsto (fun t => y t i) atTop (𝓝 (ρ i)) := by
    have := hQ.inv₀ (one_div_ne_zero hρne)
    simpa only [one_div, inv_inv] using this
  intro k
  have h := (hA2 k).mul hyi
  rw [div_mul_cancel₀ (ρ k) hρne] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop T] with t ht
  simp only [ratio]
  exact div_mul_cancel₀ (y t k) (hT t ht).ne'

/-! ### Convergence to `0` outside every basin -/

private theorem coreB (ha : 0 < a) (hf0 : ∀ k, 0 < f k) {B : ℝ} (hB : ∀ k, f k ≤ B)
    (hlim : Tendsto f atTop (𝓝 1)) {y : ℝ → ℓ¹(ℕ, ℝ)} (hy : IsInfiniteSolution f a y)
    (hE : ∀ t, 0 ≤ t → (∀ k, 0 ≤ y t k) ∧ HasSum (fun k => y t k) 1) {m : ℕ}
    (hzero : ∀ k < m, ∀ t, 0 ≤ t → y t k = 0)
    (hpos : ∀ k, m ≤ k → ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → 0 < y t k)
    {μ : ℝ} (hμ : μ < 1) (hμb : ∀ j, m ≤ j → f j * Real.exp (-a) ≤ μ) (k : ℕ) :
    Tendsto (fun t => y t k) atTop (𝓝 0) := by
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = (1 - μ) / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds (show 1 - δ < 1 by linarith)))
  obtain ⟨K, hKN, hKm, hKk⟩ : ∃ K, N ≤ K ∧ m ≤ K ∧ k < K :=
    ⟨max N (max m (k + 1)), le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      lt_of_lt_of_le (Nat.lt_succ_self k) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  have hfK : ∀ j, K ≤ j → 1 - δ ≤ f j := fun j hj => (hN j (le_trans hKN hj)).le
  obtain ⟨T, hT0, hT⟩ := hpos K hKm
  have hE' : ∀ t, T ≤ t → (∀ k, 0 ≤ y t k) ∧ HasSum (fun k => y t k) 1 :=
    fun t ht => hE t (le_trans hT0 ht)
  have hYpos : ∀ t, T ≤ t → 0 < 1 - ∑ j ∈ Finset.range K, y t j := by
    intro t ht
    have h := sum_le_hasSum (Finset.range (K + 1)) (fun j _ => (hE' t ht).1 j) (hE' t ht).2
    rw [Finset.sum_range_succ] at h
    linarith [hT t ht]
  have hYle : ∀ t, T ≤ t → 1 - ∑ j ∈ Finset.range K, y t j ≤ 1 := by
    intro t ht
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range K) => (hE' t ht).1 j]
  have hd : ∀ j t, T ≤ t → HasDerivAt (fun s => y s j) (infiniteField f a (y t) j) t :=
    fun j t ht => coord_hasDerivAt hy j (le_trans hT0 ht)
  have hYd : ∀ t, T ≤ t → HasDerivAt (fun s => 1 - ∑ j ∈ Finset.range K, y s j)
      (-∑ j ∈ Finset.range K, infiniteField f a (y t) j) t := fun t ht =>
    (HasDerivAt.fun_sum (u := Finset.range K) fun j _ => hd j t ht).const_sub 1
  -- the tail mass grows at rate at least `1 - δ` relative to the mean fitness
  have hYineq : ∀ t, T ≤ t → (1 - δ - ∑' j, y t j * f j) * (1 - ∑ j ∈ Finset.range K, y t j) ≤
      -∑ j ∈ Finset.range K, infiniteField f a (y t) j := by
    intro t ht
    obtain ⟨hy0, hy1⟩ := hE' t ht
    obtain ⟨hs, -, -⟩ := mean_le hy1 hy0 hf0 hB
    have h1 := le_tsum_mul hy1 hy0 hs hfK
    have h2 : ∑ j ∈ Finset.range K, ∑ l ∈ Finset.range (j + 1), y t l * f l * pw a (j - l) ≤
        ∑ j ∈ Finset.range K, y t j * f j :=
      sum_conv_le_sum ha.le (g := fun j => y t j * f j) (fun j => mul_nonneg (hy0 j) (hf0 j).le) K
    have h3 : ∑ j ∈ Finset.range K, infiniteField f a (y t) j =
        ∑ j ∈ Finset.range K, ∑ l ∈ Finset.range (j + 1), y t l * f l * pw a (j - l) -
          (∑ j ∈ Finset.range K, y t j) * ∑' l, y t l * f l := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      rfl
    have h4 : ∑ j ∈ Finset.range K, y t j * (f j - (1 - δ)) =
        ∑ j ∈ Finset.range K, y t j * f j - (1 - δ) * ∑ j ∈ Finset.range K, y t j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h3]
    nlinarith
  -- the ratios to the tail mass tend to `0`
  have hs : ∀ j, j < K →
      Tendsto (fun t => y t j / (1 - ∑ l ∈ Finset.range K, y t l)) atTop (𝓝 0) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hjK
      by_cases hjm : j < m
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 0] with t ht
        rw [hzero j hjm t ht, zero_div]
      · push Not at hjm
        have hh : Tendsto (fun t => ∑ l ∈ Finset.range j,
            y t l / (1 - ∑ l ∈ Finset.range K, y t l) * f l * pw a (j - l)) atTop (𝓝 0) := by
          have := tendsto_finsetSum (Finset.range j) fun l hl =>
            ((ih l (Finset.mem_range.1 hl) (by have := Finset.mem_range.1 hl; omega)).mul_const
              (f l)).mul_const (pw a (j - l))
          simp only [zero_mul, Finset.sum_const_zero] at this
          exact this
        refine tendsto_zero_of_le_barrier (T₀ := T)
          (fun t ht => div_nonneg ((hE' t ht).1 j) (hYpos t ht).le)
          (eventually_le_of_barrier
            (fun t ht => (hd j t ht).fun_div (hYd t ht) (hYpos t ht).ne') fun ε hε => ?_)
        obtain ⟨T', hT'⟩ := eventually_atTop.1 (hh.eventually
          (gt_mem_nhds (show (0 : ℝ) < δ * ε / 2 by positivity)))
        refine ⟨max T T', δ * ε / 2, by positivity, fun t ht hεt => ?_⟩
        have htT : T ≤ t := le_trans (le_max_left _ _) ht
        have h1 := hT' t (le_trans (le_max_right _ _) ht)
        obtain ⟨hy0, -⟩ := hE' t htT
        have hY := hYpos t htT
        have hsum : ∑ l ∈ Finset.range j,
            y t l / (1 - ∑ l ∈ Finset.range K, y t l) * f l * pw a (j - l) =
            (∑ l ∈ Finset.range j, y t l * f l * pw a (j - l)) /
              (1 - ∑ l ∈ Finset.range K, y t l) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun l _ => by ring
        rw [hsum] at h1
        have h1' := (div_lt_iff₀ hY).1 h1
        have hε' := (le_div_iff₀ hY).1 hεt
        have e1 := mul_le_mul_of_nonneg_left (hYineq t htT) (hy0 j)
        have hlj : f j * Real.exp (-a) ≤ 1 - 2 * δ := by
          have := hμb j hjm
          rw [hδdef]
          linarith
        have e2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlj (hy0 j)) hY.le
        have e3 := mul_le_mul_of_nonneg_left hε' hδ0.le
        have e4 := mul_lt_mul_of_pos_right h1' hY
        rw [field_eq, div_le_iff₀ (pow_pos hY 2)]
        nlinarith
  have hsk := hs k hKk
  refine squeeze_zero' ((eventually_ge_atTop T).mono fun t ht => (hE' t ht).1 k)
    ((eventually_ge_atTop T).mono fun t ht => le_div_self ((hE' t ht).1 k) (hYpos t ht)
      (hYle t ht)) hsk

/-! ### Convergence in `ℓ¹` -/

private theorem tendsto_l1 {y : ℝ → ℓ¹(ℕ, ℝ)}
    (hE : ∀ t, 0 ≤ t → (∀ k, 0 ≤ y t k) ∧ HasSum (fun k => y t k) 1)
    {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (h : ∀ k, Tendsto (fun t => y t k) atTop (𝓝 (ρ k))) :
    Tendsto (fun t => ∑' k, |y t k - ρ k|) atTop (𝓝 0) := by
  have hdom : Tendsto (fun t => ∑' k, max (ρ k - y t k) 0) atTop
      (𝓝 (∑' k, max (ρ k - ρ k) 0)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := ρ) hρ1.summable
      (fun k => (tendsto_const_nhds.sub (h k)).max tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht k
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [(hE t ht).1 k]) (hρ0 k)
  simp only [sub_self, max_self, tsum_zero] at hdom
  have h2 := hdom.const_mul 2
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  obtain ⟨hy0, hy1⟩ := hE t ht
  have hs : Summable fun k => max (ρ k - y t k) 0 :=
    hρ1.summable.of_nonneg_of_le (fun k => le_max_right _ _)
      fun k => max_le (by linarith [hy0 k]) (hρ0 k)
  have h3 : HasSum (fun k => (y t k - ρ k) + 2 * max (ρ k - y t k) 0)
      (1 - 1 + 2 * ∑' k, max (ρ k - y t k) 0) := (hy1.sub hρ1).add (hs.hasSum.mul_left 2)
  have h4 : (fun k => (y t k - ρ k) + 2 * max (ρ k - y t k) 0) = fun k => |y t k - ρ k| := by
    funext k
    rcases le_total (y t k) (ρ k) with hk | hk
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
      ring
  rw [h4, sub_self, zero_add] at h3
  exact h3.tsum_eq.symm

/-- **Basins of attraction of the infinite quasispecies system.** Let `a > 0`, let `f : ℕ → ℝ` be
positive fitnesses with `f(k) < f(0)` for `k ≥ 1` and `f(k) → 1`, and let `I(f)` be the set of `i`
with `f(i) e^{-a} > 1` and `f(j) < f(i)` for all `j > i`. For every `i ∈ I(f)` let `ρⁱ` be a
stationary probability vector of the infinite class system with `ρⁱ₀ = ⋯ = ρⁱ_{i-1} = 0 < ρⁱᵢ`,
and let `i⁻` be the largest element of `I(f)` smaller than `i`, or `-1` if there is none. Let `y`
solve the infinite class system with `y(0)` having nonnegative entries summing to one. Then, for
every `i ∈ I(f)`, `yₖ(t) → ρⁱₖ` as `t → ∞` for every `k` iff `yₖ(0) = 0` for every `k ≤ i⁻` and
`yₘ(0) > 0` for some `m` with `i⁻ < m ≤ i`; in that case `∑ₖ |yₖ(t) - ρⁱₖ| → 0`. If moreover
`f(i) e^{-a} ≠ 1` for every `i` with `f(j) < f(i)` for all `j > i`, and `y(0)` satisfies that
condition for no `i ∈ I(f)`, then `yₖ(t) → 0` for every `k`.

Dalmau (2017), Theorem 3.1, states the last clause without the condition on `f(i) e^{-a}`; the
condition corrects it.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1
(2017), Theorem 3.1. -/
public theorem eigen_infinite_basins {f : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hf0 : ∀ k, 0 < f k)
    (hmax : ∀ k, 0 < k → f k < f 0) (hlim : Tendsto f atTop (𝓝 1)) {ρ : ℕ → ℕ → ℝ}
    (hρ : ∀ i ∈ recordSet f a, IsStationaryProb f a (ρ i) ∧ (∀ k < i, ρ i k = 0) ∧ 0 < ρ i i)
    {y : ℝ → ℓ¹(ℕ, ℝ)} (hy : IsInfiniteSolution f a y) (hy0 : ∀ k, 0 ≤ y 0 k)
    (hy1 : ∑' k, y 0 k = 1) :
    (∀ i ∈ recordSet f a,
      ((∀ k, Tendsto (fun t => y t k) atTop (𝓝 (ρ i k))) ↔ InBasin f a (y 0) i) ∧
      (InBasin f a (y 0) i → Tendsto (fun t => ∑' k, |y t k - ρ i k|) atTop (𝓝 0))) ∧
    ((∀ i, (∀ j, i < j → f j < f i) → f i * Real.exp (-a) ≠ 1) →
      (∀ i ∈ recordSet f a, ¬ InBasin f a (y 0) i) →
      ∀ k, Tendsto (fun t => y t k) atTop (𝓝 0))
    := by
  classical
  -- The hypothesis `f(k) < f(0)` for `k ≥ 1` of Dalmau's Assumption (B) is not needed.
  have _ := hmax
  obtain ⟨B0, hB0⟩ := (Metric.isBounded_range_of_tendsto f hlim).exists_norm_le
  have hB : ∀ k, f k ≤ B0 := fun k => le_trans (le_abs_self _) (hB0 _ ⟨k, rfl⟩)
  have hE : ∀ t, 0 ≤ t → (∀ k, 0 ≤ y t k) ∧ HasSum (fun k => y t k) 1 := by
    intro t ht
    obtain ⟨h0, h1⟩ := isInfiniteSolution_mem_E ha.le hf0 hlim hy hy0 hy1 ht
    refine ⟨h0, ?_⟩
    rw [← h1]
    exact (summable_lp (y t)).hasSum
  have he : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hex : ∃ k, 0 < y 0 k := by
    by_contra hcon
    push Not at hcon
    have h0 : ∀ k, y 0 k = 0 := fun k => le_antisymm (hcon k) (hy0 k)
    rw [tsum_congr h0, tsum_zero] at hy1
    exact zero_ne_one hy1
  obtain ⟨m, hmdef⟩ : ∃ m, m = Nat.find hex := ⟨_, rfl⟩
  have hm0 : 0 < y 0 m := by rw [hmdef]; exact Nat.find_spec hex
  have hbelow : ∀ k < m, y 0 k = 0 := fun k hk =>
    le_antisymm (not_lt.1 (Nat.find_min hex (hmdef ▸ hk))) (hy0 k)
  have hmle : ∀ k, 0 < y 0 k → m ≤ k := fun k hk => hmdef ▸ Nat.find_min' hex hk
  have hzero := eq_zero_below hf0 hB hy hE hbelow
  have hpos : ∀ k, m ≤ k → ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → 0 < y t k := by
    intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact eventually_pos ha hf0 hB hy hE hm0 n
  have hbasin : ∀ i, InBasin f a (y 0) i ↔ m ≤ i ∧ ∀ j ∈ recordSet f a, j < i → j < m := by
    intro i
    constructor
    · rintro ⟨h1, mm, hmm, hpos', h2⟩
      refine ⟨le_trans (hmle mm hpos') hmm, fun j hj hji => ?_⟩
      by_contra hcon
      push Not at hcon
      have := h1 j hj hji m hcon
      linarith
    · rintro ⟨h1, h2⟩
      exact ⟨fun j hj hji k hk => hbelow k (lt_of_le_of_lt hk (h2 j hj hji)), m, h1, hm0, h2⟩
  have hA : ∀ i ∈ recordSet f a, InBasin f a (y 0) i →
      ∀ k, Tendsto (fun t => y t k) atTop (𝓝 (ρ i k)) := by
    intro i hi hb
    obtain ⟨hmi, hmin⟩ := (hbasin i).1 hb
    have hle : ∀ j, m ≤ j → f j ≤ f i := by
      intro j hj
      by_contra hcon
      push Not at hcon
      have hfi1 : 1 < f i := by
        have := mul_lt_of_lt_one_right (hf0 i) he
        linarith [hi.1]
      obtain ⟨r, hjr, hfjr, hrec⟩ := exists_record_ge hlim (lt_trans hfi1 hcon)
      have hr : r ∈ recordSet f a := by
        refine ⟨?_, hrec⟩
        have := mul_lt_mul_of_pos_right (lt_of_lt_of_le hcon hfjr) (Real.exp_pos (-a))
        linarith [hi.1]
      rcases lt_trichotomy r i with hri | hri | hri
      · have := hmin r hr hri
        omega
      · rw [hri] at hfjr
        linarith
      · have := hi.2 r hri
        linarith
    obtain ⟨T, hT0, hT⟩ := hpos i hmi
    obtain ⟨hρs, hρz, hρi⟩ := hρ i hi
    exact coreA ha hf0 hB hlim hy hE hi hle hzero hT0 hT hρs hρz hρi
  refine ⟨fun i hi => ⟨⟨fun hconv => ?_, hA i hi⟩, fun hb => ?_⟩, fun hne hnot => ?_⟩
  · by_contra hnb
    rw [hbasin] at hnb
    by_cases hmi : m ≤ i
    · have hj : ∃ j, j ∈ recordSet f a ∧ m ≤ j ∧ j < i := by
        by_contra h
        push Not at h
        exact hnb ⟨hmi, fun j hj hji => by
          by_contra h'
          push Not at h'
          exact absurd hji (not_lt.2 (h j hj h'))⟩
      have hex2 : ∃ j, j ∈ recordSet f a ∧ m ≤ j :=
        let ⟨j, hj, hmj, _⟩ := hj
        ⟨j, hj, hmj⟩
      obtain ⟨hi', hmi'⟩ := Nat.find_spec hex2
      have hi'i : Nat.find hex2 < i := by
        obtain ⟨j, hj, hmj, hji⟩ := hj
        exact lt_of_le_of_lt (Nat.find_min' hex2 ⟨hj, hmj⟩) hji
      have hb' : InBasin f a (y 0) (Nat.find hex2) := (hbasin _).2 ⟨hmi', fun j hj hji' => by
        by_contra h'
        push Not at h'
        exact Nat.find_min hex2 hji' ⟨hj, h'⟩⟩
      have heq := tendsto_nhds_unique (hA _ hi' hb' (Nat.find hex2)) (hconv (Nat.find hex2))
      rw [(hρ i hi).2.1 _ hi'i] at heq
      exact (hρ _ hi').2.2.ne' heq
    · push Not at hmi
      have h2 : Tendsto (fun t => y t i) atTop (𝓝 0) := tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop 0] with t ht
        exact (hzero i hmi t ht).symm)
      have heq := tendsto_nhds_unique (hconv i) h2
      exact (hρ i hi).2.2.ne' heq
  · obtain ⟨⟨hρ0, hρ1, -⟩, -, -⟩ := hρ i hi
    exact tendsto_l1 hE hρ0 hρ1 (hA i hi hb)
  · have hnone : ∀ j ∈ recordSet f a, j < m := by
      intro j hj
      by_contra hcon
      push Not at hcon
      have hex2 : ∃ j, j ∈ recordSet f a ∧ m ≤ j := ⟨j, hj, hcon⟩
      obtain ⟨hi', hmi'⟩ := Nat.find_spec hex2
      exact hnot _ hi' ((hbasin _).2 ⟨hmi', fun l hl hli => by
        by_contra h'
        push Not at h'
        exact Nat.find_min hex2 hli ⟨hl, h'⟩⟩)
    have hlt : ∀ j, m ≤ j → f j * Real.exp (-a) < 1 := by
      intro j hj
      by_contra hcon
      push Not at hcon
      have hfj : 1 < f j := by
        have := mul_lt_of_lt_one_right (hf0 j) he
        linarith
      obtain ⟨r, hjr, hfjr, hrec⟩ := exists_record_ge hlim hfj
      have hr1 : 1 ≤ f r * Real.exp (-a) :=
        le_trans hcon (mul_le_mul_of_nonneg_right hfjr (Real.exp_pos _).le)
      have hr : r ∈ recordSet f a := ⟨lt_of_le_of_ne hr1 (Ne.symm (hne r hrec)), hrec⟩
      have := hnone r hr
      omega
    obtain ⟨μ, hμ, hμb⟩ := exists_lt_one_bound ha hlim hlt
    exact coreB ha hf0 hB hlim hy hE hzero hpos hμ hμb

end WantedExt.Biology.Dynamics.QuasispeciesLongGenomeWanted
