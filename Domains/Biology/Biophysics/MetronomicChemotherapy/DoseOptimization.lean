/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Equal fractionated doses under fast clearance

Under fast clearance each dose `d_i` of an Emax drug contributes the factor `1 + d_i / k` to the
product `f̂₁(N, d) = ∏ (1 + d_i / k)` (`fastClearanceObjective`), whose logarithm is the
cumulative effect up to the factor `k₁ / λ`. With doses in `[d_min, d_max]`, `0 < d_min`:

* **Curative problem.** Maximize `f̂₁(N, d)` for a fixed total dose `∑ d_i = D`. For each
  feasible `N` the unique optimum is the equal split `d_i = D / N`
  (`curative_optimum_fixed`), and over `N` the optimum is `N̂ = ⌊D / d_min⌋`, `d̂_i = D / N̂`
  (`curative_optimum`).
* **Palliative problem.** Minimize `∑ d_i` subject to `f̂₁(N, d) ≥ e^{T̃_R}`. With
  `N_min = ⌈T̃_R / log (1 + d_max / k)⌉` and `N_max = ⌈T̃_R / log (1 + d_min / k)⌉`, for each
  `N ∈ [N_min, N_max - 1]` the unique optimum is `d_i = k (e^{T̃_R / N} - 1)`
  (`palliative_optimum_fixed`); the global optimum is `N_max - 1` doses of
  `d* = k (e^{T̃_R / (N_max - 1)} - 1)` or `N_max` doses of `d_min`
  (`palliative_optimum`), and a single dose `d_min` when `N_max = 1`
  (`palliative_single_dose`).

The equal split comes from the arithmetic–geometric mean inequality, and the choice of `N` from
the monotonicity of `(1 + a / N)^N` (concavity of `log`) and of `N (e^{a / N} - 1)` (convexity of
`exp`).

## References

* L. A. Fernández, C. Pola, J. Sáinz-Pardo, "A mathematical justification for metronomic
  chemotherapy in oncology", Math. Model. Nat. Phenom. 17 (2022), 12; arXiv:2110.07250,
  problems (17), (20), (24), (26), Theorems 2–3 and Corollaries 1–2.
-/

@[expose] public section

open Real Finset

namespace Domains.Biology.Biophysics.MetronomicChemotherapy

/-- **Fast-clearance objective of an Emax bolus schedule.** For doses `d : Fin N → ℝ` and a
constant `k`, the product `∏ i, (1 + d i / k)`, that is `f̂₁(N, d) = ∏_{i=1}^N (1 + d_i / k)`,
with `x / 0 = 0`.

Source: Fernández, Pola and Sáinz-Pardo, Math. Model. Nat. Phenom. 17 (2022), 12;
arXiv:2110.07250, (16)–(17). -/
noncomputable def fastClearanceObjective {N : ℕ} (k : ℝ) (d : Fin N → ℝ) : ℝ :=
  ∏ i, (1 + d i / k)

/-! ### The arithmetic–geometric mean inequality in power form -/

private lemma prod_le_mean_pow {n : ℕ} (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ ((∑ i, z i) / n) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hsum : (0 : ℝ) < ∑ _i : Fin n, (1 : ℝ) := by simpa using hn
  have h := Real.geom_mean_le_arith_mean (univ : Finset (Fin n)) (fun _ => (1 : ℝ)) z
    (fun _ _ => zero_le_one) hsum (fun i _ => hz i)
  simp only [Real.rpow_one, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  have hprod : 0 ≤ ∏ i, z i := prod_nonneg fun i _ => hz i
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod _) h n
  rwa [Real.rpow_inv_natCast_pow hprod hn.ne'] at hpow

private lemma eq_of_prod_eq_mean_pow {n : ℕ} (z : Fin n → ℝ) (hz : ∀ i, 0 < z i)
    (h : ∏ i, z i = ((∑ i, z i) / n) ^ n) (i j : Fin n) : z i = z j := by
  have hn : 0 < n := Fin.pos i
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hprod : 0 ≤ ∏ i, z i := prod_nonneg fun i _ => (hz i).le
  have hmean : 0 ≤ (∑ i, z i) / n := div_nonneg (sum_nonneg fun i _ => (hz i).le) hnR.le
  have hw : ∑ _i : Fin n, (1 / (n : ℝ)) = 1 := by simp; field_simp
  have hroot : (∏ i, z i) ^ ((n : ℝ)⁻¹) = (∑ i, z i) / n := by
    rw [h, ← Real.rpow_natCast, ← Real.rpow_mul hmean, mul_inv_cancel₀ hnR.ne', Real.rpow_one]
  have hgeom : ∏ i, z i ^ (1 / (n : ℝ)) = ∑ i, 1 / (n : ℝ) * z i := by
    rw [Real.finsetProd_rpow _ _ (fun i _ => (hz i).le), one_div, hroot, ← mul_sum]
    ring
  exact (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos univ (fun _ => 1 / (n : ℝ)) z
    (fun _ _ => by positivity) hw (fun i _ => (hz i).le)).1 hgeom i (mem_univ _) j (mem_univ _)

private lemma fastClearanceObjective_const {N : ℕ} (k x : ℝ) :
    fastClearanceObjective k (fun _ : Fin N => x) = (1 + x / k) ^ N := by
  simp [fastClearanceObjective]

-- The arithmetic–geometric mean bound for the objective: `f̂₁(N, d) ≤ (1 + (∑ d_i) / (N k))^N`
-- for doses with `1 + d_i / k ≥ 0`.
private lemma fastClearanceObjective_le_mean_pow {N : ℕ} {k : ℝ} (hk : 0 < k) {d : Fin N → ℝ}
    (hd : ∀ i, 0 ≤ 1 + d i / k) :
    fastClearanceObjective k d ≤ (1 + (∑ i, d i) / N / k) ^ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [fastClearanceObjective]
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h := prod_le_mean_pow (fun i => 1 + d i / k) hd
  have hmean : (∑ i, (1 + d i / k)) / N = 1 + (∑ i, d i) / N / k := by
    rw [sum_add_distrib, ← sum_div]
    simp
    field_simp
  rwa [hmean] at h

-- Equality in `fastClearanceObjective_le_mean_pow` forces equal doses.
private lemma eq_of_fastClearanceObjective_eq_mean_pow {N : ℕ} {k : ℝ} (hk : 0 < k)
    {d : Fin N → ℝ} (hd : ∀ i, 0 < 1 + d i / k)
    (h : fastClearanceObjective k d = (1 + (∑ i, d i) / N / k) ^ N) (i : Fin N) :
    d i = (∑ j, d j) / N := by
  have hN : 0 < N := Fin.pos i
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hmean : (∑ i, (1 + d i / k)) / N = 1 + (∑ i, d i) / N / k := by
    rw [sum_add_distrib, ← sum_div]
    simp
    field_simp
  have heq := eq_of_prod_eq_mean_pow (fun i => 1 + d i / k) hd (by
    rw [hmean]; exact h)
  have hall : ∀ j, d j = d i := fun j => by
    have := heq j i
    field_simp at this
    linarith
  rw [sum_congr rfl fun j _ => hall j]
  simp
  field_simp

/-! ### Monotonicity in the number of doses -/

-- `(1 + a / N)^N` is strictly increasing in `N` for `a > 0`.
private lemma strictMono_one_add_div_pow {a : ℝ} (ha : 0 < a) :
    StrictMono fun n : ℕ => (1 + a / n) ^ n := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ha]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1R : (0 : ℝ) < n + 1 := by linarith
  have hy₁ : 0 < a / (n + 1) := div_pos ha hn1R
  have hy₂ : 0 < a / n := div_pos ha hnR
  have hy : a / (n + 1) < a / n := div_lt_div_of_pos_left ha hnR (by linarith)
  have key := strictConcaveOn_log_Ioi.secant_strict_mono (a := 1) (x := 1 + a / (n + 1))
    (y := 1 + a / n) (by norm_num) (by simp only [Set.mem_Ioi]; linarith)
    (by simp only [Set.mem_Ioi]; linarith) (by linarith) (by linarith) (by linarith)
  simp only [log_one, sub_zero, add_sub_cancel_left] at key
  -- `n log (1 + a / n) < (n + 1) log (1 + a / (n + 1))`
  have hlog : (n : ℝ) * log (1 + a / n) < ((n + 1 : ℕ) : ℝ) * log (1 + a / ((n + 1 : ℕ) : ℝ)) := by
    push_cast
    have e₁ : (n : ℝ) * log (1 + a / n) = a * (log (1 + a / n) / (a / n)) := by
      field_simp
    have e₂ : ((n : ℝ) + 1) * log (1 + a / (n + 1)) =
        a * (log (1 + a / (n + 1)) / (a / (n + 1))) := by
      field_simp
    rw [e₁, e₂]
    exact mul_lt_mul_of_pos_left key ha
  have hb₁ : 0 < 1 + a / n := by positivity
  have hb₂ : 0 < 1 + a / ((n + 1 : ℕ) : ℝ) := by positivity
  rw [← exp_log (pow_pos hb₁ n), ← exp_log (pow_pos hb₂ (n + 1)), log_pow, log_pow]
  exact exp_lt_exp.2 hlog

-- `N (e^{a / N} - 1)` is antitone in `N ≥ 1` for `a > 0`.
private lemma mul_exp_div_sub_one_anti {a : ℝ} (ha : 0 < a) {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    (m : ℝ) * (exp (a / m) - 1) ≤ n * (exp (a / n) - 1) := by
  rcases hnm.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hn.trans hlt
  have hx₁ : 0 < a / m := div_pos ha hmR
  have hx : a / m < a / n := div_lt_div_of_pos_left ha hnR (by exact_mod_cast hlt)
  have key := strictConvexOn_exp.secant_strict_mono (a := 0) (x := a / m) (y := a / n)
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hx₁.ne' (hx₁.trans hx).ne' hx
  simp only [exp_zero, sub_zero] at key
  have e₁ : (m : ℝ) * (exp (a / m) - 1) = a * ((exp (a / m) - 1) / (a / m)) := by field_simp
  have e₂ : (n : ℝ) * (exp (a / n) - 1) = a * ((exp (a / n) - 1) / (a / n)) := by field_simp
  rw [e₁, e₂]
  exact (mul_lt_mul_of_pos_left key ha).le

/-! ### The curative problem -/

-- For each feasible `N`, the equal split `D / N` is feasible and the unique maximizer of the
-- fast-clearance objective among the doses in `[dmin, dmax]` with total `D`.
theorem curative_optimum_fixed {k dmin dmax D : ℝ} (hk : 0 < k) (hdmin : 0 < dmin)
    {N : ℕ} (hN₁ : D / dmax ≤ N) (hN₂ : (N : ℝ) ≤ D / dmin) (hdmax : 0 < dmax) :
    (∑ _i : Fin N, D / N = D ∧ ∀ _i : Fin N, dmin ≤ D / N ∧ D / N ≤ dmax) ∧
      ∀ d : Fin N → ℝ, ∑ i, d i = D → (∀ i, dmin ≤ d i ∧ d i ≤ dmax) →
        fastClearanceObjective k d ≤ fastClearanceObjective k (fun _ : Fin N => D / N) ∧
          (fastClearanceObjective k d = fastClearanceObjective k (fun _ : Fin N => D / N) →
            d = fun _ => D / N) := by
  have hD₁ : D ≤ N * dmax := by rwa [div_le_iff₀ hdmax] at hN₁
  have hD₂ : N * dmin ≤ D := by rwa [le_div_iff₀ hdmin] at hN₂
  refine ⟨⟨?_, fun _ => ?_⟩, fun d hsum hd => ?_⟩
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Nat.cast_zero, zero_mul] at hD₁ hD₂
      simp only [univ_eq_empty, sum_empty]
      linarith
    · have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      simp
      field_simp
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact (Fin.elim0 ‹_›)
    · have hNR : (0 : ℝ) < N := by exact_mod_cast hN
      exact ⟨by rw [le_div_iff₀ hNR]; linarith, by rw [div_le_iff₀ hNR]; linarith⟩
  · have hz : ∀ i, 0 < 1 + d i / k := fun i => by
      have := div_pos (hdmin.trans_le (hd i).1) hk
      linarith
    have hle := fastClearanceObjective_le_mean_pow hk fun i => (hz i).le
    rw [hsum] at hle
    refine ⟨by rwa [fastClearanceObjective_const], fun heq => funext fun i => ?_⟩
    rw [fastClearanceObjective_const] at heq
    have := eq_of_fastClearanceObjective_eq_mean_pow hk hz (by rw [hsum]; exact heq) i
    rwa [hsum] at this

-- Over all `N`, the optimum is `N̂ = ⌊D / dmin⌋₊` equal doses `D / N̂`, and it is the unique
-- maximizer.
theorem curative_optimum {k dmin dmax D : ℝ} (hk : 0 < k) (hdmin : 0 < dmin)
    (hdmax : 0 < dmax) (hfeas : ∃ n : ℕ, D / dmax ≤ n ∧ (n : ℝ) ≤ D / dmin) :
    D / dmax ≤ ⌊D / dmin⌋₊ ∧ (⌊D / dmin⌋₊ : ℝ) ≤ D / dmin ∧
      ∀ (N : ℕ) (d : Fin N → ℝ), ∑ i, d i = D → (∀ i, dmin ≤ d i ∧ d i ≤ dmax) →
        fastClearanceObjective k d ≤
            fastClearanceObjective k (fun _ : Fin ⌊D / dmin⌋₊ => D / ⌊D / dmin⌋₊) ∧
          (fastClearanceObjective k d =
              fastClearanceObjective k (fun _ : Fin ⌊D / dmin⌋₊ => D / ⌊D / dmin⌋₊) →
            N = ⌊D / dmin⌋₊ ∧ ∀ i, d i = D / ⌊D / dmin⌋₊) := by
  obtain ⟨n, hn₁, hn₂⟩ := hfeas
  have hD : 0 ≤ D := by
    have : 0 ≤ D / dmin := (Nat.cast_nonneg n).trans hn₂
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 hdmin)
  set Nh := ⌊D / dmin⌋₊ with hNh
  have hNh₂ : (Nh : ℝ) ≤ D / dmin := Nat.floor_le (div_nonneg hD hdmin.le)
  have hnNh : n ≤ Nh := Nat.le_floor hn₂
  have hNh₁ : D / dmax ≤ Nh := hn₁.trans (by exact_mod_cast hnNh)
  refine ⟨hNh₁, hNh₂, fun N d hsum hd => ?_⟩
  -- the number of doses of a feasible schedule is feasible, and at most `N̂`
  have hN₁ : D / dmax ≤ N := by
    rw [div_le_iff₀ hdmax, ← hsum]
    calc ∑ i, d i ≤ ∑ _i : Fin N, dmax := sum_le_sum fun i _ => (hd i).2
      _ = N * dmax := by simp
  have hN₂ : (N : ℝ) ≤ D / dmin := by
    rw [le_div_iff₀ hdmin, ← hsum]
    calc (N : ℝ) * dmin = ∑ _i : Fin N, dmin := by simp
      _ ≤ ∑ i, d i := sum_le_sum fun i _ => (hd i).1
  have hNNh : N ≤ Nh := Nat.le_floor hN₂
  obtain ⟨-, hopt⟩ := curative_optimum_fixed hk hdmin hN₁ hN₂ hdmax
  obtain ⟨hle, heq⟩ := hopt d hsum hd
  rw [fastClearanceObjective_const] at hle heq
  rw [fastClearanceObjective_const]
  rcases hD.eq_or_lt with rfl | hDpos
  · -- no dose at all
    have hN0 : N = 0 := by
      have : (N : ℝ) ≤ 0 := by simpa using hN₂
      exact_mod_cast le_antisymm this (Nat.cast_nonneg N)
    subst hN0
    have hNh0 : Nh = 0 := by simp [hNh]
    refine ⟨by simp [hNh0, fastClearanceObjective], fun _ => ⟨hNh0.symm, fun i => Fin.elim0 i⟩⟩
  have hmono := strictMono_one_add_div_pow (div_pos hDpos hk)
  have hg : ∀ m : ℕ, (1 + D / m / k) ^ m = (1 + D / k / m) ^ m := fun m => by
    rw [div_div, div_div, mul_comm]
  have hgle : (1 + D / N / k) ^ N ≤ (1 + D / Nh / k) ^ Nh := by
    rw [hg, hg]; exact hmono.monotone hNNh
  refine ⟨hle.trans hgle, fun h => ?_⟩
  have hNeq : N = Nh := by
    by_contra hne
    have hlt : (1 + D / N / k) ^ N < (1 + D / Nh / k) ^ Nh := by
      rw [hg, hg]; exact hmono (lt_of_le_of_ne hNNh hne)
    exact absurd (h.symm ▸ hle) (not_le.2 hlt)
  subst hNeq
  exact ⟨rfl, fun i => congrFun (heq h) i⟩

/-! ### The palliative problem -/

-- The arithmetic–geometric mean lower bound for the total dose under the constraint
-- `f̂₁(N, d) ≥ e^{T̃_R}`, and its equality case.
private lemma total_ge_of_exp_le {k TR : ℝ} (hk : 0 < k) {N : ℕ} (hN : 0 < N)
    {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i) (h : exp TR ≤ fastClearanceObjective k d) :
    N * (k * (exp (TR / N) - 1)) ≤ ∑ i, d i ∧
      (∑ i, d i = N * (k * (exp (TR / N) - 1)) → d = fun _ => k * (exp (TR / N) - 1)) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hz : ∀ i, 0 < 1 + d i / k := fun i => by
    have := div_nonneg (hd i) hk.le
    linarith
  have hle := fastClearanceObjective_le_mean_pow hk fun i => (hz i).le
  have hmean0 : 0 ≤ 1 + (∑ i, d i) / N / k := by
    have h0 : 0 ≤ (∑ i, d i) / N / k :=
      div_nonneg (div_nonneg (sum_nonneg fun i _ => hd i) hNR.le) hk.le
    linarith
  have hexp : exp TR = exp (TR / N) ^ N := by
    rw [← exp_nat_mul]; congr 1; field_simp
  have hroot : exp (TR / N) ≤ 1 + (∑ i, d i) / N / k := by
    have := h.trans hle
    rw [hexp] at this
    exact (pow_le_pow_iff_left₀ (exp_pos _).le hmean0 hN.ne').1 this
  have hbound : N * (k * (exp (TR / N) - 1)) ≤ ∑ i, d i := by
    have h2 : k * (exp (TR / N) - 1) ≤ (∑ i, d i) / N := by
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right hroot 1) hk.le
      rwa [add_sub_cancel_left, mul_div_cancel₀ _ hk.ne'] at this
    rw [le_div_iff₀ hNR] at h2
    linarith
  refine ⟨hbound, fun hs => funext fun i => ?_⟩
  have hmean : 1 + (∑ i, d i) / N / k = exp (TR / N) := by
    rw [hs]
    field_simp
    ring
  have heq : fastClearanceObjective k d = (1 + (∑ i, d i) / N / k) ^ N := by
    refine le_antisymm hle ?_
    rw [hmean, ← hexp]
    exact h
  have := eq_of_fastClearanceObjective_eq_mean_pow hk hz heq i
  rw [this, hs]
  field_simp

private lemma log_one_add_div_pos {k x : ℝ} (hk : 0 < k) (hx : 0 < x) : 0 < log (1 + x / k) :=
  log_pos (by have := div_pos hx hk; linarith)

-- A schedule satisfying the constraint with doses at most `dmax` has at least `N_min` doses.
private lemma Nmin_le_of_feasible {k dmax TR : ℝ} (hk : 0 < k) (hdmax : 0 < dmax) {N : ℕ}
    {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i ∧ d i ≤ dmax) (h : exp TR ≤ fastClearanceObjective k d) :
    ⌈TR / log (1 + dmax / k)⌉ ≤ (N : ℤ) := by
  have hℓ := log_one_add_div_pos hk hdmax
  have hprod : fastClearanceObjective k d ≤ (1 + dmax / k) ^ N := by
    rw [← fastClearanceObjective_const]
    refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
    · have := div_nonneg (hd i).1 hk.le; linarith
    · have := div_le_div_of_nonneg_right (hd i).2 hk.le; linarith
  have h1 := h.trans hprod
  rw [← exp_log (by positivity : (0 : ℝ) < (1 + dmax / k) ^ N), log_pow, exp_le_exp] at h1
  rw [Int.ceil_le, Int.cast_natCast, div_le_iff₀ hℓ]
  exact h1

-- For each `N ∈ [N_min, N_max - 1]` the doses `k (e^{T̃_R / N} - 1)` are feasible and the unique
-- minimizer of the total dose.
theorem palliative_optimum_fixed {k dmin dmax TR : ℝ} (hk : 0 < k) (hdmin : 0 < dmin)
    (hdmax : 0 < dmax) {N : ℕ} (hN₁ : ⌈TR / log (1 + dmax / k)⌉ ≤ (N : ℤ))
    (hN₂ : (N : ℤ) ≤ ⌈TR / log (1 + dmin / k)⌉ - 1) :
    (exp TR ≤ fastClearanceObjective k (fun _ : Fin N => k * (exp (TR / N) - 1)) ∧
        ∀ _i : Fin N, dmin ≤ k * (exp (TR / N) - 1) ∧ k * (exp (TR / N) - 1) ≤ dmax) ∧
      ∀ d : Fin N → ℝ, exp TR ≤ fastClearanceObjective k d → (∀ i, dmin ≤ d i ∧ d i ≤ dmax) →
        ∑ _i : Fin N, k * (exp (TR / N) - 1) ≤ ∑ i, d i ∧
          (∑ i, d i = ∑ _i : Fin N, k * (exp (TR / N) - 1) →
            d = fun _ => k * (exp (TR / N) - 1)) := by
  have hℓmin := log_one_add_div_pos hk hdmin
  have hℓmax := log_one_add_div_pos hk hdmax
  -- `T̃_R > 0` and `N ≥ 1`
  have hTR : 0 < TR := by
    have h1 : (0 : ℤ) < ⌈TR / log (1 + dmin / k)⌉ := by omega
    exact (div_pos_iff_of_pos_right hℓmin).1 (Int.ceil_pos.1 h1)
  have hN : 0 < N := by
    have h1 : (0 : ℤ) < ⌈TR / log (1 + dmax / k)⌉ := Int.ceil_pos.2 (div_pos hTR hℓmax)
    omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum_const : ∑ _i : Fin N, k * (exp (TR / N) - 1) = N * (k * (exp (TR / N) - 1)) := by
    simp
  refine ⟨⟨?_, fun _ => ⟨?_, ?_⟩⟩, fun d hfeas hd => ?_⟩
  · rw [fastClearanceObjective_const, mul_div_cancel_left₀ _ hk.ne', add_sub_cancel, ← exp_nat_mul,
      mul_div_cancel₀ _ hNR.ne']
  · -- `d_min ≤ k (e^{T̃_R / N} - 1)` since `N < T̃_R / log (1 + d_min / k)`
    have hlt : (N : ℝ) < TR / log (1 + dmin / k) := by
      have : (N : ℤ) < ⌈TR / log (1 + dmin / k)⌉ := by omega
      exact_mod_cast Int.lt_ceil.1 this
    have h1 : log (1 + dmin / k) < TR / N := by
      rw [lt_div_iff₀ hNR, mul_comm]; rwa [lt_div_iff₀ hℓmin] at hlt
    have h2 := exp_lt_exp.2 h1
    rw [exp_log (by have := div_pos hdmin hk; linarith)] at h2
    have := mul_lt_mul_of_pos_left (sub_lt_sub_right h2 1) hk
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hk.ne'] at this
    exact this.le
  · have hle : TR / log (1 + dmax / k) ≤ N := by
      have := Int.le_ceil (TR / log (1 + dmax / k))
      exact this.trans (by exact_mod_cast hN₁)
    have h1 : TR / N ≤ log (1 + dmax / k) := by
      rw [div_le_iff₀ hNR, mul_comm]; rwa [div_le_iff₀ hℓmax] at hle
    have h2 := exp_le_exp.2 h1
    rw [exp_log (by have := div_pos hdmax hk; linarith)] at h2
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right h2 1) hk.le
    rwa [add_sub_cancel_left, mul_div_cancel₀ _ hk.ne'] at this
  · obtain ⟨hbound, heq⟩ := total_ge_of_exp_le hk hN (fun i => hdmin.le.trans (hd i).1) hfeas
    rw [hsum_const]
    exact ⟨hbound, fun hs => heq hs⟩

-- `T̃_R > log (1 + dmin / k)` exactly when `N_max ≥ 2`.
theorem lt_TR_iff_two_le_Nmax {k dmin TR : ℝ} (hk : 0 < k) (hdmin : 0 < dmin) :
    log (1 + dmin / k) < TR ↔ 2 ≤ ⌈TR / log (1 + dmin / k)⌉ := by
  have hℓ := log_one_add_div_pos hk hdmin
  rw [show (2 : ℤ) = 1 + 1 by norm_num, Int.add_one_le_iff, Int.lt_ceil, Int.cast_one,
    one_lt_div hℓ]

-- The global optimum of the palliative problem: for `T̃_R > log (1 + dmin / k)`,
-- `N_max - 1` doses of `d*` when `N_min ≤ N_max - 1` and `(N_max - 1) d* ≤ N_max dmin`, and
-- `N_max` doses of `dmin` otherwise.
theorem palliative_optimum {k dmin dmax TR : ℝ} (hk : 0 < k) (hdmin : 0 < dmin)
    (hdminmax : dmin < dmax) (hTR : log (1 + dmin / k) < TR) :
    (⌈TR / log (1 + dmax / k)⌉ ≤ ⌈TR / log (1 + dmin / k)⌉ - 1 ∧
        ((⌈TR / log (1 + dmin / k)⌉ : ℝ) - 1) *
            (k * (exp (TR / ((⌈TR / log (1 + dmin / k)⌉ : ℝ) - 1)) - 1)) ≤
          ⌈TR / log (1 + dmin / k)⌉ * dmin →
      (exp TR ≤ fastClearanceObjective k (fun _ : Fin (⌈TR / log (1 + dmin / k)⌉ - 1).toNat =>
            k * (exp (TR / ((⌈TR / log (1 + dmin / k)⌉ : ℝ) - 1)) - 1)) ∧
          dmin ≤ k * (exp (TR / ((⌈TR / log (1 + dmin / k)⌉ : ℝ) - 1)) - 1) ∧
          k * (exp (TR / ((⌈TR / log (1 + dmin / k)⌉ : ℝ) - 1)) - 1) ≤ dmax) ∧
        ∀ (N : ℕ) (d : Fin N → ℝ), exp TR ≤ fastClearanceObjective k d →
          (∀ i, dmin ≤ d i ∧ d i ≤ dmax) →
          ∑ _i : Fin (⌈TR / log (1 + dmin / k)⌉ - 1).toNat,
              k * (exp (TR / ((⌈TR / log (1 + dmin / k)⌉ : ℝ) - 1)) - 1) ≤ ∑ i, d i) ∧
    (¬ (⌈TR / log (1 + dmax / k)⌉ ≤ ⌈TR / log (1 + dmin / k)⌉ - 1 ∧
        ((⌈TR / log (1 + dmin / k)⌉ : ℝ) - 1) *
            (k * (exp (TR / ((⌈TR / log (1 + dmin / k)⌉ : ℝ) - 1)) - 1)) ≤
          ⌈TR / log (1 + dmin / k)⌉ * dmin) →
      exp TR ≤ fastClearanceObjective k (fun _ : Fin (⌈TR / log (1 + dmin / k)⌉).toNat => dmin) ∧
        ∀ (N : ℕ) (d : Fin N → ℝ), exp TR ≤ fastClearanceObjective k d →
          (∀ i, dmin ≤ d i ∧ d i ≤ dmax) →
          ∑ _i : Fin (⌈TR / log (1 + dmin / k)⌉).toNat, dmin ≤ ∑ i, d i) := by
  have hdmax : 0 < dmax := hdmin.trans hdminmax
  have hℓmin := log_one_add_div_pos hk hdmin
  have hℓmax := log_one_add_div_pos hk hdmax
  set Nmax := ⌈TR / log (1 + dmin / k)⌉ with hNmax
  set Nmin := ⌈TR / log (1 + dmax / k)⌉ with hNmin
  have h2 := (lt_TR_iff_two_le_Nmax hk hdmin).1 hTR
  have hTRpos : 0 < TR := hℓmin.trans hTR
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℕ, (n₁ : ℤ) = Nmax - 1 := ⟨(Nmax - 1).toNat, by omega⟩
  have hn₁toNat : (Nmax - 1).toNat = n₁ := by omega
  have hn₁R : (n₁ : ℝ) = (Nmax : ℝ) - 1 := by exact_mod_cast hn₁
  have hn₁pos : 0 < n₁ := by omega
  -- `N_max` doses of `dmin` are feasible
  have hfeasmax : exp TR ≤ (1 + dmin / k) ^ Nmax.toNat := by
    have hle : TR / log (1 + dmin / k) ≤ (Nmax.toNat : ℝ) := by
      have := Int.le_ceil (TR / log (1 + dmin / k))
      rw [← hNmax] at this
      have hc : ((Nmax.toNat : ℤ) : ℝ) = (Nmax : ℝ) := by
        congr 1; omega
      exact_mod_cast this.trans_eq hc.symm
    rw [div_le_iff₀ hℓmin] at hle
    rw [← exp_log (by positivity : (0 : ℝ) < (1 + dmin / k) ^ Nmax.toNat), log_pow, exp_le_exp]
    linarith
  -- lower bound for schedules with at least `N_max` doses
  have hbig : ∀ (N : ℕ) (d : Fin N → ℝ), (∀ i, dmin ≤ d i ∧ d i ≤ dmax) → Nmax ≤ (N : ℤ) →
      (Nmax.toNat : ℝ) * dmin ≤ ∑ i, d i := fun N d hd hN => by
    have hle : (Nmax.toNat : ℝ) ≤ N := by exact_mod_cast (by omega : Nmax.toNat ≤ N)
    calc (Nmax.toNat : ℝ) * dmin ≤ N * dmin := mul_le_mul_of_nonneg_right hle hdmin.le
      _ = ∑ _i : Fin N, dmin := by simp
      _ ≤ ∑ i, d i := sum_le_sum fun i _ => (hd i).1
  -- lower bound for schedules with at most `N_max - 1` doses
  have hsmall : ∀ (N : ℕ) (d : Fin N → ℝ), exp TR ≤ fastClearanceObjective k d →
      (∀ i, dmin ≤ d i ∧ d i ≤ dmax) → (N : ℤ) ≤ Nmax - 1 →
      Nmin ≤ Nmax - 1 ∧ (n₁ : ℝ) * (k * (exp (TR / n₁) - 1)) ≤ ∑ i, d i := fun N d hfeas hd hN => by
    have hNmin := Nmin_le_of_feasible hk hdmax (fun i => ⟨hdmin.le.trans (hd i).1, (hd i).2⟩) hfeas
    have hNpos : 0 < N := by
      have : (0 : ℤ) < Nmin := Int.ceil_pos.2 (div_pos hTRpos hℓmax)
      omega
    refine ⟨hNmin.trans hN, ?_⟩
    have hb := (total_ge_of_exp_le hk hNpos (fun i => hdmin.le.trans (hd i).1) hfeas).1
    have hanti := mul_exp_div_sub_one_anti hTRpos hNpos (by omega : N ≤ n₁)
    calc (n₁ : ℝ) * (k * (exp (TR / n₁) - 1)) = k * (n₁ * (exp (TR / n₁) - 1)) := by ring
      _ ≤ k * (N * (exp (TR / N) - 1)) := mul_le_mul_of_nonneg_left hanti hk.le
      _ = N * (k * (exp (TR / N) - 1)) := by ring
      _ ≤ ∑ i, d i := hb
  rw [hn₁toNat, ← hn₁R]
  refine ⟨fun ⟨hmin, hcmp⟩ => ?_, fun hnot => ?_⟩
  · obtain ⟨⟨hf, hbounds⟩, -⟩ := palliative_optimum_fixed (N := n₁) hk hdmin hdmax
      (by rw [hn₁]; exact hmin) (by rw [hn₁])
    obtain ⟨hlo, hhi⟩ := hbounds ⟨0, hn₁pos⟩
    refine ⟨⟨hf, hlo, hhi⟩, fun N d hfeas hd => ?_⟩
    have hconst : ∑ _i : Fin n₁, k * (exp (TR / n₁) - 1) = n₁ * (k * (exp (TR / n₁) - 1)) := by
      simp
    rw [hconst]
    rcases le_or_gt (N : ℤ) (Nmax - 1) with hN | hN
    · exact (hsmall N d hfeas hd hN).2
    · have hb := hbig N d hd (by omega)
      have hc : ((Nmax.toNat : ℕ) : ℝ) = (Nmax : ℝ) := by
        exact_mod_cast (by omega : ((Nmax.toNat : ℕ) : ℤ) = Nmax)
      rw [hc] at hb
      rw [hn₁R] at hcmp ⊢
      linarith
  · refine ⟨by rw [fastClearanceObjective_const]; exact hfeasmax, fun N d hfeas hd => ?_⟩
    have hconst : ∑ _i : Fin Nmax.toNat, dmin = (Nmax.toNat : ℝ) * dmin := by simp
    rw [hconst]
    rcases le_or_gt (N : ℤ) (Nmax - 1) with hN | hN
    · obtain ⟨hmin, hb⟩ := hsmall N d hfeas hd hN
      have hcmp : ¬ ((n₁ : ℝ) * (k * (exp (TR / n₁) - 1)) ≤ Nmax * dmin) :=
        fun h => hnot ⟨hmin, h⟩
      have hc : ((Nmax.toNat : ℕ) : ℝ) = (Nmax : ℝ) := by
        exact_mod_cast (by omega : ((Nmax.toNat : ℕ) : ℤ) = Nmax)
      rw [hc]
      linarith [not_le.1 hcmp]
    · exact hbig N d hd (by omega)

-- When `0 < T̃_R ≤ log (1 + dmin / k)`, `N_max = 1` and the optimum is the single dose `dmin`.
theorem palliative_single_dose {k dmin dmax TR : ℝ} (hk : 0 < k) (hdmin : 0 < dmin)
    (hTR₀ : 0 < TR) (hTR : TR ≤ log (1 + dmin / k)) :
    ⌈TR / log (1 + dmin / k)⌉ = 1 ∧
      exp TR ≤ fastClearanceObjective k (fun _ : Fin 1 => dmin) ∧
      ∀ (N : ℕ) (d : Fin N → ℝ), exp TR ≤ fastClearanceObjective k d →
        (∀ i, dmin ≤ d i ∧ d i ≤ dmax) → dmin ≤ ∑ i, d i ∧
          (∑ i, d i = dmin → N = 1 ∧ ∀ i, d i = dmin) := by
  have hℓ := log_one_add_div_pos hk hdmin
  refine ⟨?_, ?_, fun N d hfeas hd => ?_⟩
  · rw [Int.ceil_eq_iff]
    constructor
    · norm_num; exact div_pos hTR₀ hℓ
    · norm_num; rwa [div_le_one hℓ]
  · rw [fastClearanceObjective_const, pow_one, ← exp_log (by have := div_pos hdmin hk; linarith :
      (0 : ℝ) < 1 + dmin / k)]
    exact exp_le_exp.2 hTR
  · have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with rfl | h
      · simp [fastClearanceObjective] at hfeas
        linarith
      · exact h
    have hsum : (N : ℝ) * dmin ≤ ∑ i, d i := by
      calc (N : ℝ) * dmin = ∑ _i : Fin N, dmin := by simp
        _ ≤ ∑ i, d i := sum_le_sum fun i _ => (hd i).1
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    refine ⟨by nlinarith, fun hs => ?_⟩
    have hN1' : N = 1 := by
      by_contra hne
      have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
      nlinarith
    subst hN1'
    refine ⟨rfl, fun i => ?_⟩
    have : ∑ j, d j = d i := by
      rw [Fin.sum_univ_one]; exact congrArg d (Subsingleton.elim _ _)
    linarith

-- For `T̃_R ≤ 0` every schedule of nonnegative doses satisfies the constraint and `N_max ≤ 0`.
theorem palliative_nonpos {k dmin TR : ℝ} (hk : 0 < k) (hdmin : 0 < dmin) (hTR : TR ≤ 0) :
    (∀ (N : ℕ) (d : Fin N → ℝ), (∀ i, 0 ≤ d i) → exp TR ≤ fastClearanceObjective k d) ∧
      ⌈TR / log (1 + dmin / k)⌉ ≤ 0 := by
  have hℓ := log_one_add_div_pos hk hdmin
  refine ⟨fun N d hd => ?_, ?_⟩
  · calc exp TR ≤ 1 := exp_le_one_iff.2 hTR
      _ = ∏ _i : Fin N, (1 : ℝ) := by simp
      _ ≤ fastClearanceObjective k d := prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => by
          have := div_nonneg (hd i) hk.le; linarith
  · rw [Int.ceil_le, Int.cast_zero]
    exact div_nonpos_of_nonpos_of_nonneg hTR hℓ.le

-- When `N_max ≥ 2` and `N_max - 1 < N_min`, the dose `d*` exceeds `dmax`.
theorem dmax_lt_dstar {k dmax TR : ℝ} (hk : 0 < k) (hdmax : 0 < dmax) {Nmax : ℤ}
    (h2 : 2 ≤ Nmax) (hlt : Nmax - 1 < ⌈TR / log (1 + dmax / k)⌉) :
    dmax < k * (exp (TR / ((Nmax : ℝ) - 1)) - 1) := by
  have hℓ := log_one_add_div_pos hk hdmax
  have hpos : (0 : ℝ) < (Nmax : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Nmax := by exact_mod_cast h2
    linarith
  have h1 : (Nmax : ℝ) - 1 < TR / log (1 + dmax / k) := by
    have := Int.lt_ceil.1 hlt
    push_cast at this
    exact this
  have h3 : log (1 + dmax / k) < TR / ((Nmax : ℝ) - 1) := by
    rw [lt_div_iff₀ hpos, mul_comm]; rwa [lt_div_iff₀ hℓ] at h1
  have h4 := exp_lt_exp.2 h3
  rw [exp_log (by have := div_pos hdmax hk; linarith)] at h4
  have := mul_lt_mul_of_pos_left (sub_lt_sub_right h4 1) hk
  rwa [add_sub_cancel_left, mul_div_cancel₀ _ hk.ne'] at this

-- The example of the source note: `k = 1`, `dmin = 1`, `dmax = 1.1`, `T̃_R = 1` give
-- `N_min = N_max = 2`, `d* = e - 1 > dmax` with `(N_max - 1) d* < N_max dmin = 2`, and two doses
-- of `dmin` are feasible and optimal.
theorem palliative_example :
    ⌈(1 : ℝ) / log (1 + 11 / 10 / 1)⌉ = 2 ∧ ⌈(1 : ℝ) / log (1 + 1 / 1)⌉ = 2 ∧
      (11 / 10 : ℝ) < 1 * (exp (1 / ((2 : ℝ) - 1)) - 1) ∧
      ((2 : ℝ) - 1) * (1 * (exp (1 / ((2 : ℝ) - 1)) - 1)) < 2 * 1 ∧
      exp 1 ≤ fastClearanceObjective 1 (fun _ : Fin 2 => (1 : ℝ)) ∧
      ∀ (N : ℕ) (d : Fin N → ℝ), exp 1 ≤ fastClearanceObjective 1 d →
        (∀ i, 1 ≤ d i ∧ d i ≤ 11 / 10) → ∑ _i : Fin 2, (1 : ℝ) ≤ ∑ i, d i := by
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have hlog21 : log (21 / 10 : ℝ) < 1 := by
    rw [← exp_lt_exp, exp_log (by norm_num)]
    linarith
  have hlog21' : log 2 < log (21 / 10 : ℝ) := log_lt_log (by norm_num) (by norm_num)
  have hpos21 : 0 < log (21 / 10 : ℝ) := by linarith
  have hpos2 : 0 < log (2 : ℝ) := by linarith
  have hNmin : ⌈(1 : ℝ) / log (1 + 11 / 10 / 1)⌉ = 2 := by
    rw [show (1 + 11 / 10 / 1 : ℝ) = 21 / 10 by norm_num, Int.ceil_eq_iff]
    refine ⟨?_, ?_⟩
    · rw [show ((2 : ℤ) : ℝ) - 1 = 1 by norm_num, lt_div_iff₀ hpos21, one_mul]
      exact hlog21
    · rw [show ((2 : ℤ) : ℝ) = 2 by norm_num, div_le_iff₀ hpos21]
      linarith
  have hNmax : ⌈(1 : ℝ) / log (1 + 1 / 1)⌉ = 2 := by
    rw [show (1 + 1 / 1 : ℝ) = 2 by norm_num, Int.ceil_eq_iff]
    refine ⟨?_, ?_⟩
    · rw [show ((2 : ℤ) : ℝ) - 1 = 1 by norm_num, lt_div_iff₀ hpos2, one_mul]
      linarith
    · rw [show ((2 : ℤ) : ℝ) = 2 by norm_num, div_le_iff₀ hpos2]
      linarith
  refine ⟨hNmin, hNmax, by norm_num; linarith, by norm_num; linarith, ?_, ?_⟩
  · rw [fastClearanceObjective_const]
    norm_num
    linarith
  · intro N d hfeas hd
    have hopt := (palliative_optimum (k := 1) (dmin := 1) (dmax := 11 / 10) (TR := 1) one_pos
      one_pos (by norm_num) (by rw [show (1 + 1 / 1 : ℝ) = 2 by norm_num]; linarith)).2
    have hnot : ¬ (⌈(1 : ℝ) / log (1 + 11 / 10 / 1)⌉ ≤ ⌈(1 : ℝ) / log (1 + 1 / 1)⌉ - 1 ∧
        ((⌈(1 : ℝ) / log (1 + 1 / 1)⌉ : ℝ) - 1) *
            (1 * (exp (1 / ((⌈(1 : ℝ) / log (1 + 1 / 1)⌉ : ℝ) - 1)) - 1)) ≤
          ⌈(1 : ℝ) / log (1 + 1 / 1)⌉ * 1) := by
      rw [hNmin, hNmax]
      norm_num
    have := (hopt hnot).2 N d hfeas hd
    rw [hNmax] at this
    simpa using this

end Domains.Biology.Biophysics.MetronomicChemotherapy
