/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-!
# Analytic Lagrange inversion

For functions analytic at the center, we prove local existence and uniqueness for
`w = z₀ + α * f w` and its Lagrange series. Finite Taylor expansion and the chain rule
identify the coefficients; an analytic inverse supplies convergence when `f z₀ ≠ 0`,
and analytic order gives vanishing coefficients when `f z₀ = 0`.

Statements from Bakir Farhi, *Some Applications of the Lagrange Inversion Formula for the
k-Fibonacci Numbers*, Journal of Integer Sequences 27 (2024), Article 24.1.1
(arXiv `2307.14763`).
-/

namespace MetaMathlibExt

open scoped Topology
open Filter

private theorem local_solution (z₀ : ℂ) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f z₀) :
    ∃ ε > 0, ∃ δ > 0, ∀ α : ℂ, ‖α‖ < δ →
      ∃! w, w ∈ Metric.ball z₀ ε ∧ w = z₀ + α * f w := by
  let F : ℂ × ℂ → ℂ := fun v => v.2 - z₀ - v.1 * f v.2
  let L : ℂ × ℂ →L[ℂ] ℂ :=
    ContinuousLinearMap.snd ℂ ℂ ℂ - f z₀ • ContinuousLinearMap.fst ℂ ℂ ℂ
  have hfst : HasStrictFDerivAt (fun v : ℂ × ℂ => v.1)
      (ContinuousLinearMap.fst ℂ ℂ ℂ) (0, z₀) := hasStrictFDerivAt_fst
  have hsnd : HasStrictFDerivAt (fun v : ℂ × ℂ => v.2)
      (ContinuousLinearMap.snd ℂ ℂ ℂ) (0, z₀) := hasStrictFDerivAt_snd
  have hfc := hf.hasStrictFDerivAt.comp ((0 : ℂ), z₀) hsnd
  have hF : HasStrictFDerivAt F L (0, z₀) := by
    apply ((hsnd.sub_const z₀).sub (hfst.mul hfc)).congr_fderiv
    ext <;> simp [L]
  have hL : (L ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    have heq : L ∘L ContinuousLinearMap.inr ℂ ℂ ℂ = ContinuousLinearMap.id ℂ ℂ := by
      ext
      simp [L]
    rw [heq]
    exact ⟨ContinuousLinearEquiv.refl ℂ ℂ, rfl⟩
  let ψ := hF.implicitFunctionOfProdDomain hL
  have hi := hF.eventually_apply_eq_iff_implicitFunctionOfProdDomain hL
  have ht := hF.tendsto_implicitFunctionOfProdDomain hL
  obtain ⟨r, hr, hi⟩ := Metric.eventually_nhds_iff.mp hi
  have hball := ht.eventually (Metric.ball_mem_nhds z₀ hr)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hball
  refine ⟨r, hr, min r δ, lt_min hr hδ, ?_⟩
  intro α hα
  have hαr : ‖α‖ < r := lt_of_lt_of_le hα (min_le_left _ _)
  have hαδ : ‖α‖ < δ := lt_of_lt_of_le hα (min_le_right _ _)
  have hp : ψ α ∈ Metric.ball z₀ r := hball (by simpa using hαδ)
  have heq (w : ℂ) (hw : w ∈ Metric.ball z₀ r) :
      w = z₀ + α * f w ↔ ψ α = w := by
    have hdist : dist (α, w) (0, z₀) < r := by
      simpa [Prod.dist_eq, max_lt_iff, Metric.mem_ball] using And.intro hαr hw
    have hiff := hi hdist
    have hiff : w - z₀ - α * f w = 0 ↔ ψ α = w := by
      simpa [F, ψ] using hiff
    rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm] at hiff
    exact hiff
  refine ⟨ψ α, ⟨hp, (heq _ hp).mpr rfl⟩, ?_⟩
  intro w hw
  exact ((heq w hw.1).mp hw.2).symm

private theorem lagrange_coefficient_eq_zero (z₀ : ℂ) (f g : ℂ → ℂ)
    (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀) (hf₀ : f z₀ = 0) (m : ℕ) :
    iteratedDeriv m (fun z => f z ^ (m + 1) * deriv g z) z₀ = 0 := by
  have horder : 1 ≤ analyticOrderAt f z₀ :=
    Order.one_le_iff_ne_zero.mpr (hf.analyticOrderAt_ne_zero.mpr hf₀)
  have hprod : AnalyticAt ℂ (fun z => f z ^ (m + 1) * deriv g z) z₀ :=
    (hf.pow (m + 1)).mul hg.deriv
  have hbound : ((m + 1 : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z => f z ^ (m + 1) * deriv g z) z₀ := by
    calc
      ((m + 1 : ℕ) : ℕ∞) = (m + 1) • (1 : ℕ∞) := by simp
      _ ≤ (m + 1) • analyticOrderAt f z₀ := nsmul_le_nsmul_right horder (m + 1)
      _ ≤ (m + 1) • analyticOrderAt f z₀ + analyticOrderAt (deriv g) z₀ :=
        le_self_add
      _ = analyticOrderAt (fun z => f z ^ (m + 1) * deriv g z) z₀ := by
        change _ = analyticOrderAt (f ^ (m + 1) * deriv g) z₀
        rw [analyticOrderAt_mul (hf.pow (m + 1)) hg.deriv, analyticOrderAt_pow hf]
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hprod).mp hbound m
    (Nat.lt_succ_self m)

private theorem analytic_solution_branch (z₀ : ℂ) (f : ℂ → ℂ)
    (hf : AnalyticAt ℂ f z₀) (hf₀ : f z₀ ≠ 0) :
    ∃ φ : ℂ → ℂ, φ 0 = z₀ ∧ AnalyticAt ℂ φ 0 ∧
      ∀ᶠ α in 𝓝 0, φ α = z₀ + α * f (φ α) := by
  let R : ℂ → ℂ := fun z => (z - z₀) / f z
  have hR : AnalyticAt ℂ R z₀ :=
    (analyticAt_id.sub analyticAt_const).div hf hf₀
  have hR₀ : R z₀ = 0 := by simp [R]
  have hRd : deriv R z₀ = 1 / f z₀ := by
    simpa [R, pow_two, mul_inv_rev, div_eq_mul_inv, ← mul_assoc, hf₀] using
      (((hasDerivAt_id z₀).sub_const z₀).fun_div hf.hasStrictDerivAt.hasDerivAt hf₀).deriv
  have hRn : deriv R z₀ ≠ 0 := by rw [hRd]; exact one_div_ne_zero hf₀
  let φ := hR.hasStrictDerivAt.localInverse R (deriv R z₀) z₀ hRn
  have hleft := hR.hasStrictDerivAt.eventually_left_inverse hRn
  have hφ₀ : φ 0 = z₀ := by simpa [φ, hR₀] using hleft.self_of_nhds
  have hφ : AnalyticAt ℂ φ 0 := by
    simpa [φ, hR₀] using hR.analyticAt_localInverse hRn
  have hright : ∀ᶠ α in 𝓝 0, R (φ α) = α := by
    simpa [φ, hR₀] using hR.hasStrictDerivAt.eventually_right_inverse hRn
  have hne : ∀ᶠ α in 𝓝 0, f (φ α) ≠ 0 := by
    have hc : ContinuousAt (fun α => f (φ α)) 0 :=
      (hφ₀.symm ▸ hf.continuousAt).comp hφ.continuousAt
    exact hc.eventually_ne (by simpa [hφ₀] using hf₀)
  refine ⟨φ, hφ₀, hφ, ?_⟩
  filter_upwards [hright, hne] with α hα hne
  change (φ α - z₀) / f (φ α) = α at hα
  exact sub_eq_iff_eq_add.mp ((div_eq_iff hne).mp hα) |>.trans (add_comm _ _)

private theorem solution_taylor_hasSum (z₀ : ℂ) (g φ : ℂ → ℂ)
    (hg : AnalyticAt ℂ g z₀) (hφ : AnalyticAt ℂ φ 0) (hφ₀ : φ 0 = z₀) :
    ∀ᶠ α in 𝓝 0,
      HasSum (fun m : ℕ => α ^ (m + 1) / ((m + 1).factorial : ℂ) *
        iteratedDeriv (m + 1) (fun β => g (φ β)) 0) (g (φ α) - g z₀) := by
  have hgc : AnalyticAt ℂ (fun α => g (φ α)) 0 :=
    (hφ₀.symm ▸ hg).comp hφ
  filter_upwards [hgc.hasFPowerSeriesAt.eventually_hasSum] with α hsum
  simp only [zero_add] at hsum
  have htaylor : HasSum (fun n : ℕ => α ^ n / (n.factorial : ℂ) *
      iteratedDeriv n (fun β => g (φ β)) 0) (g (φ α)) := by
    apply hsum.congr_fun
    intro n
    simp [mul_comm, mul_assoc, div_eq_mul_inv]
  have htail := (hasSum_nat_add_iff' 1).mpr htaylor
  simpa [hφ₀] using htail

private theorem deriv_pow_mul_zero (n k : ℕ) (u : ℂ → ℂ) (hu : AnalyticAt ℂ u 0) :
    iteratedDeriv n (fun z => z ^ k * u z) 0 =
      if k ≤ n then (n.choose k : ℂ) * (k.factorial : ℂ) * iteratedDeriv (n - k) u 0
      else 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hu.contDiffAt]
  simp only [iteratedDeriv_fun_pow_zero]
  simp [Finset.sum_ite_eq', Finset.mem_range]

private theorem deriv_euler_zero (n : ℕ) (hn : 0 < n) (u : ℂ → ℂ)
    (hu : AnalyticAt ℂ u 0) :
    iteratedDeriv n (fun z => u z - z * deriv u z / (n : ℂ)) 0 = 0 := by
  have hmul := deriv_pow_mul_zero n 1 (deriv u) hu.deriv
  simp only [pow_one, Nat.choose_one_right, Nat.factorial_one, Nat.cast_one, mul_one] at hmul
  rw [ite_eq_left (Nat.succ_le_iff.mpr hn)] at hmul
  have hshift : iteratedDeriv (n - 1) (deriv u) 0 = iteratedDeriv n u 0 := by
    rw [← iteratedDeriv_succ', Nat.sub_add_cancel hn]
  have hdu : AnalyticAt ℂ (fun z => z * deriv u z / (n : ℂ)) 0 :=
    (analyticAt_id.mul hu.deriv).div analyticAt_const (Nat.cast_ne_zero.mpr (ne_of_gt hn))
  rw [iteratedDeriv_fun_sub hu.contDiffAt hdu.contDiffAt, iteratedDeriv_div_const,
    hmul, hshift]
  have hn₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  field_simp
  ring

private theorem deriv_term_zero (m k : ℕ) (hk : k < m) (v : ℂ → ℂ)
    (hv : AnalyticAt ℂ v 0) (hv₀ : v 0 ≠ 0) :
    iteratedDeriv m (fun z => z ^ k *
      ((v z)⁻¹ ^ (m - k) + z * deriv v z * (v z)⁻¹ ^ (m - k + 1))) 0 = 0 := by
  let u : ℂ → ℂ := fun z => (v z)⁻¹ ^ (m - k)
  have hu : AnalyticAt ℂ u 0 := (hv.inv hv₀).fun_pow _
  have hdu : ∀ᶠ z in 𝓝 0, deriv u z =
      -((m - k : ℕ) : ℂ) * deriv v z * (v z)⁻¹ ^ (m - k + 1) := by
    filter_upwards [hv.eventually_analyticAt, hv.continuousAt.eventually_ne hv₀] with z hz hne
    dsimp [u]
    rw [((hz.hasStrictDerivAt.hasDerivAt.fun_inv hne).fun_pow (m - k)).deriv]
    rw [show m - k + 1 = (m - k - 1) + 2 by omega, pow_add, pow_two]
    simp only [div_eq_mul_inv]
    ring
  have heq : (fun z => z ^ k *
      ((v z)⁻¹ ^ (m - k) + z * deriv v z * (v z)⁻¹ ^ (m - k + 1))) =ᶠ[𝓝 0]
      (fun z => z ^ k * (u z - z * deriv u z / ((m - k : ℕ) : ℂ))) := by
    filter_upwards [hdu] with z hz
    rw [hz]
    have hq : ((m - k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [u]
    field_simp
    ring
  have hA : AnalyticAt ℂ (fun z => u z - z * deriv u z / ((m - k : ℕ) : ℂ)) 0 :=
    hu.fun_sub ((analyticAt_id.fun_mul hu.deriv).div_const)
  rw [heq.iteratedDeriv_eq m, deriv_pow_mul_zero m k
    (fun z => u z - z * deriv u z / ((m - k : ℕ) : ℂ)) hA]
  rw [ite_eq_left (Nat.le_of_lt hk), deriv_euler_zero (m - k) (by omega) u hu, mul_zero]

private theorem change_term (m k : ℕ) (hk : k ≤ m) (v b : ℂ) (hv : v ≠ 0) :
    v ^ k * (v + b) / v ^ (m + 1) =
      v⁻¹ ^ (m - k) + b * v⁻¹ ^ (m - k + 1) := by
  have hmk : m + 1 = k + (m - k + 1) := by omega
  rw [hmk, pow_add, mul_div_mul_left _ _ (pow_ne_zero _ hv)]
  rw [pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  calc
    (v + b) * (v⁻¹ * v⁻¹ ^ (m - k)) =
        (v * v⁻¹) * v⁻¹ ^ (m - k) + b * v⁻¹ * v⁻¹ ^ (m - k) := by ring
    _ = v⁻¹ ^ (m - k) + b * v⁻¹ ^ (m - k + 1) := by
      rw [mul_inv_cancel₀ hv, one_mul, pow_succ]
      ring

private theorem analytic_change_coefficient (H v : ℂ → ℂ)
    (hH : AnalyticAt ℂ H 0) (hv : AnalyticAt ℂ v 0) (hv₀ : v 0 ≠ 0) (m : ℕ) :
    iteratedDeriv m (fun z => H (z * v z) * (v z + z * deriv v z) / v z ^ (m + 1)) 0 =
      iteratedDeriv m H 0 := by
  classical
  obtain ⟨R, hR, hTaylor⟩ := hH.exists_eventuallyEq_sum_add_pow_mul (m + 1)
  let T : ℕ → ℂ → ℂ := fun k z => z ^ k *
    ((v z)⁻¹ ^ (m - k) + z * deriv v z * (v z)⁻¹ ^ (m - k + 1)) *
      (iteratedDeriv k H 0 / (k.factorial : ℂ))
  let E : ℂ → ℂ := fun z => R (z * v z) * (v z + z * deriv v z)
  have harg : AnalyticAt ℂ (fun z => z * v z) 0 := analyticAt_id.mul hv
  have hRc : AnalyticAt ℂ (fun z => R (z * v z)) 0 := by
    have hR' : AnalyticAt ℂ R (0 * v 0) := by simpa using hR
    exact hR'.fun_comp (f := fun z : ℂ => z * v z) harg
  have hE : AnalyticAt ℂ E 0 := hRc.fun_mul (hv.fun_add (analyticAt_id.fun_mul hv.deriv))
  have hvi := hv.fun_inv hv₀
  have hT (k : ℕ) : AnalyticAt ℂ (T k) 0 :=
    ((analyticAt_id.fun_pow k).fun_mul ((hvi.fun_pow (m - k)).fun_add
      ((analyticAt_id.fun_mul hv.deriv).fun_mul
        (hvi.fun_pow (m - k + 1))))).fun_mul analyticAt_const
  have heq : (fun z => H (z * v z) * (v z + z * deriv v z) / v z ^ (m + 1)) =ᶠ[𝓝 0]
      (fun z => (∑ k ∈ Finset.range (m + 1), T k z) + z ^ (m + 1) * E z) := by
    have ht := (harg.continuousAt.tendsto).eventually (by simpa using hTaylor)
    filter_upwards [ht, hv.continuousAt.eventually_ne hv₀] with z hz hne
    rw [hz]
    simp only [add_mul, div_eq_mul_inv, Finset.sum_mul, mul_pow]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      dsimp [T]
      calc
        _ = z ^ k * (v z ^ k * (v z + z * deriv v z) / v z ^ (m + 1)) *
            (iteratedDeriv k H 0 / (k.factorial : ℂ)) := by ring
        _ = _ := by rw [change_term m k hkm _ _ hne]
    · dsimp [E]
      field_simp
  rw [heq.iteratedDeriv_eq m, iteratedDeriv_fun_add
    (by exact (Finset.analyticAt_fun_sum _ fun k _ => hT k).contDiffAt)
    (by exact (analyticAt_id.fun_pow (m + 1) |>.mul hE).contDiffAt),
    iteratedDeriv_fun_sum (fun k _ => (hT k).contDiffAt),
    deriv_pow_mul_zero m (m + 1) E hE, ite_eq_right (by omega), add_zero]
  rw [Finset.sum_eq_single m]
  · dsimp [T]
    rw [iteratedDeriv_mul_const_field, deriv_pow_mul_zero m m _ (by
      simpa only [Nat.sub_self, pow_zero, Nat.zero_add, pow_one, Function.id_def] using
        (analyticAt_const.fun_add ((analyticAt_id.fun_mul hv.deriv).fun_mul (hvi.fun_pow 1))))]
    simp only [le_refl, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul,
      iteratedDeriv_zero, Nat.sub_self, pow_zero, zero_mul, add_zero]
    have hfact : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp
  · intro k hk hkm
    dsimp [T]
    rw [iteratedDeriv_mul_const_field, deriv_term_zero m k (by
      have := Finset.mem_range.mp hk; omega) v hv hv₀, zero_mul]
  · intro hm
    exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_self m)))

private theorem analytic_solution_coefficient (z₀ : ℂ) (f g φ : ℂ → ℂ)
    (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀)
    (hφ : AnalyticAt ℂ φ 0) (hφ₀ : φ 0 = z₀) (hf₀ : f z₀ ≠ 0)
    (heq : ∀ᶠ α in 𝓝 0, φ α = z₀ + α * f (φ α)) (m : ℕ) :
    iteratedDeriv (m + 1) (fun α => g (φ α)) 0 =
      iteratedDeriv m (fun z => f z ^ (m + 1) * deriv g z) z₀ := by
  let v : ℂ → ℂ := fun α => f (φ α)
  let H : ℂ → ℂ := fun z => f (z + z₀) ^ (m + 1) * deriv g (z + z₀)
  have hv : AnalyticAt ℂ v 0 := hf.fun_comp_of_eq hφ hφ₀
  have hv₀ : v 0 ≠ 0 := by simpa [v, hφ₀] using hf₀
  have hH : AnalyticAt ℂ H 0 :=
    ((hf.fun_pow (m + 1)).fun_mul hg.deriv).fun_comp_of_eq
      (analyticAt_id.fun_add analyticAt_const) (by simp)
  have hEq : φ =ᶠ[𝓝 0] (fun α => z₀ + α * v α) := heq
  have hφd : ∀ᶠ α in 𝓝 0, deriv φ α = v α + α * deriv v α := by
    filter_upwards [hEq.deriv, hv.eventually_analyticAt] with α hα hvα
    change deriv φ α = deriv (fun β => z₀ + β * v β) α at hα
    simpa only [id_eq, one_mul] using hα.trans
      (((hasDerivAt_id α).fun_mul hvα.hasStrictDerivAt.hasDerivAt).const_add z₀).deriv
  have hgc : ∀ᶠ α in 𝓝 0, deriv (fun β => g (φ β)) α =
      H (α * v α) * (v α + α * deriv v α) / v α ^ (m + 1) := by
    have hga : ∀ᶠ α in 𝓝 0, AnalyticAt ℂ g (φ α) :=
      (hφ.continuousAt.tendsto).eventually (by simpa [hφ₀] using hg.eventually_analyticAt)
    filter_upwards [heq, hφd, hga, hφ.eventually_analyticAt,
      hv.continuousAt.eventually_ne hv₀] with α hα hd hgα hφα hne
    have hc : deriv (fun β => g (φ β)) α = deriv g (φ α) * deriv φ α := by
      simpa only [Function.comp_def] using
        (hgα.hasStrictDerivAt.hasDerivAt.comp α hφα.hasStrictDerivAt.hasDerivAt).deriv
    rw [hc, hd]
    have hz : α * v α + z₀ = φ α := by simpa [v, add_comm] using hα.symm
    dsimp [H]
    rw [hz]
    change deriv g (φ α) * (v α + α * deriv v α) =
      (v α ^ (m + 1) * deriv g (φ α)) * (v α + α * deriv v α) / v α ^ (m + 1)
    field_simp
  have hEqDeriv : deriv (fun β => g (φ β)) =ᶠ[𝓝 0]
      (fun α => H (α * v α) * (v α + α * deriv v α) / v α ^ (m + 1)) := hgc
  rw [iteratedDeriv_succ', hEqDeriv.iteratedDeriv_eq m,
    analytic_change_coefficient H v hH hv hv₀ m]
  change iteratedDeriv m (fun z => (fun z => f z ^ (m + 1) * deriv g z) (z + z₀)) 0 = _
  simpa only [zero_add] using congrFun
    (iteratedDeriv_comp_add_const (n := m)
      (f := fun z => f z ^ (m + 1) * deriv g z) (s := z₀)) 0

@[expose] public section

/-- **Lagrange inversion formula.** Let $f, g : \mathbb{C} \to \mathbb{C}$ be analytic at $z_0$.
There are $\varepsilon > 0$ and $\delta > 0$ such that for every $\alpha \in \mathbb{C}$ with
$|\alpha| < \delta$ the equation $w = z_0 + \alpha f(w)$ has exactly one solution $w$ with
$|w - z_0| < \varepsilon$, and for this solution the series
$\sum_{n \ge 1} \frac{\alpha^n}{n!} \frac{d^{n-1}}{dz^{n-1}} \bigl(f(z)^n g'(z)\bigr)\big|_{z=z_0}$
converges absolutely to $g(w) - g(z_0)$.

Source: Bakir Farhi, *Some Applications of the Lagrange Inversion Formula for the
k-Fibonacci Numbers*, Journal of Integer Sequences 27 (2024), Article 24.1.1, Theorem 1
(`jis-2024-24.1.1-thm-1`). -/
public theorem lagrange_inversion_formula_analytic (z₀ : ℂ) (f g : ℂ → ℂ)
    (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀) :
    ∃ ε > 0, ∃ δ > 0, ∀ α : ℂ, ‖α‖ < δ →
      (∃! w, w ∈ Metric.ball z₀ ε ∧ w = z₀ + α * f w) ∧
      ∀ w ∈ Metric.ball z₀ ε, w = z₀ + α * f w →
        HasSum (fun m : ℕ => α ^ (m + 1) / ((m + 1).factorial : ℂ) *
            iteratedDeriv m (fun z => f z ^ (m + 1) * deriv g z) z₀)
          (g w - g z₀)
    := by
  obtain ⟨ε, hε, δ₀, hδ₀, hlocal⟩ := local_solution z₀ f hf
  by_cases hf₀ : f z₀ = 0
  · refine ⟨ε, hε, δ₀, hδ₀, ?_⟩
    intro α hα
    refine ⟨hlocal α hα, ?_⟩
    intro w hw heq
    have hw₀ : w = z₀ := (hlocal α hα).unique ⟨hw, heq⟩
      ⟨Metric.mem_ball_self hε, by simp [hf₀]⟩
    subst w
    have hs : HasSum (fun _ : ℕ => (0 : ℂ)) 0 := hasSum_zero
    simpa only [sub_self] using hs.congr_fun (fun m => by
      rw [lagrange_coefficient_eq_zero z₀ f g hf hg hf₀ m, mul_zero])
  · obtain ⟨φ, hφ₀, hφ, heq⟩ := analytic_solution_branch z₀ f hf hf₀
    have hsum := solution_taylor_hasSum z₀ g φ hg hφ hφ₀
    have ht : Tendsto φ (𝓝 0) (𝓝 z₀) := by
      simpa only [hφ₀] using hφ.continuousAt.tendsto
    have hball : ∀ᶠ α in 𝓝 0, φ α ∈ Metric.ball z₀ ε :=
      ht.eventually (Metric.ball_mem_nhds z₀ hε)
    have hall : ∀ᶠ α in 𝓝 0,
        φ α ∈ Metric.ball z₀ ε ∧ φ α = z₀ + α * f (φ α) ∧
          HasSum (fun m : ℕ => α ^ (m + 1) / ((m + 1).factorial : ℂ) *
            iteratedDeriv (m + 1) (fun β => g (φ β)) 0) (g (φ α) - g z₀) :=
      hball.and (heq.and hsum)
    obtain ⟨δ₁, hδ₁, hall⟩ := Metric.eventually_nhds_iff.mp hall
    refine ⟨ε, hε, min δ₀ δ₁, lt_min hδ₀ hδ₁, ?_⟩
    intro α hα
    have hα₀ : ‖α‖ < δ₀ := lt_of_lt_of_le hα (min_le_left _ _)
    have hα₁ : ‖α‖ < δ₁ := lt_of_lt_of_le hα (min_le_right _ _)
    obtain ⟨hmem, hsol, hsum⟩ := hall (by simpa using hα₁)
    refine ⟨hlocal α hα₀, ?_⟩
    intro w hw heqw
    have hwφ : w = φ α := (hlocal α hα₀).unique ⟨hw, heqw⟩ ⟨hmem, hsol⟩
    rw [hwφ]
    exact hsum.congr_fun fun m => by
      rw [analytic_solution_coefficient z₀ f g φ hf hg hφ hφ₀ hf₀ heq m]

end

end MetaMathlibExt
