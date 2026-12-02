/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Hamilton's fecundity sensitivity

Assume that the survival factor `p a` is positive and the fecundity `m a` is nonnegative at every
natural age `a` (survivorship uses `p 0`), and that at least one age in `1, …, N` has positive
fecundity. Given a root `r` of the Euler–Lotka equation and an age `a` in `1, …, N`, an additive
change `ε` in fecundity at `a` admits a local root branch through `r`. The derivative at `ε = 0` is
the discounted survivorship at `a` divided by the generation time at `r`. This is the finite-age
form of the fecundity indicator, with the positive generation time made explicit by the hypotheses.

The proof solves for the perturbation as a function of the growth rate, then uses the
one-dimensional inverse function theorem at the unperturbed root. Under the same survival,
fecundity and root assumptions, a log shift of survival at any natural age `a` also admits a local
root branch through `r`. Its slope is the discounted fecundity after age `a`, divided by generation
time. If no fecundity occurs after age `a`, the original root is unchanged.

## References

* W. D. Hamilton, *The moulding of senescence by natural selection*, Journal of Theoretical
  Biology 12 (1966), 12–45, age-specific fecundity sensitivity and Eq. (8) for survival.
  https://doi.org/10.1016/0022-5193(66)90184-6
* Annette Baudisch, *Hamilton's indicators of the force of selection*, Proceedings of the
  National Academy of Sciences 102 (2005), 8263–8268, Eqs. (4a) and (9).
  https://doi.org/10.1073/pnas.0502155102
* `hasDerivAt_root_fecundity` in this module: the log-survival proof adapts its argument of
  solving for the perturbation and locally inverting that function at the unperturbed root.
-/

@[expose] public section

namespace Domains.Biology.Ecology.HamiltonFecunditySensitivity

open Finset Filter Topology Real

/-- **Survivorship** to age `x`: `l_x = ∏_{a < x} p_a`. -/
def survivorship (p : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∏ a ∈ range x, p a

/-- The **discrete Euler–Lotka sum** `∑_{x=1}^N e^{-rx} l_x m_x`. -/
noncomputable def lotkaSum (N : ℕ) (p m : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑ x ∈ Icc 1 N, exp (-(r * x)) * survivorship p x * m x

/-- The **generation time** `T = ∑_{x=1}^N x e^{-rx} l_x m_x`. -/
noncomputable def generationTime (N : ℕ) (p m : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑ x ∈ Icc 1 N, (x : ℝ) * exp (-(r * x)) * survivorship p x * m x

/-- **Constant survival factor.** If the survival factor is the same real number `p` at every
age, survivorship to natural age `x` is `p ^ x`. -/
theorem survivorship_const (p : ℝ) (x : ℕ) : survivorship (fun _ ↦ p) x = p ^ x := by
  simp [survivorship]

/-- **Fecundity at a single age.** If `a` is in `1, …, N` and fecundity vanishes at every
other age in that interval, the Euler–Lotka sum is its term at `a`, and generation time is
`a` times that sum. -/
theorem lotkaSum_generationTime_of_single_fecundity (N : ℕ) (p m : ℕ → ℝ) (r : ℝ)
    (a : ℕ) (ha : a ∈ Icc 1 N) (hm : ∀ x ∈ Icc 1 N, x ≠ a → m x = 0) :
    lotkaSum N p m r = exp (-(r * a)) * survivorship p a * m a ∧
      generationTime N p m r = (a : ℝ) * lotkaSum N p m r := by
  have hS : lotkaSum N p m r = exp (-(r * a)) * survivorship p a * m a := by
    unfold lotkaSum
    exact sum_eq_single_of_mem a ha (fun x hx hxa ↦ by rw [hm x hx hxa, mul_zero])
  refine ⟨hS, ?_⟩
  unfold generationTime
  rw [sum_eq_single_of_mem a ha (fun x hx hxa ↦ by rw [hm x hx hxa, mul_zero]), hS]
  simp only [mul_assoc]

private theorem lotkaSum_update (N : ℕ) (p m : ℕ → ℝ) (a : ℕ) (ha : a ∈ Icc 1 N)
    (ε s : ℝ) :
    lotkaSum N p (Function.update m a (m a + ε)) s =
      lotkaSum N p m s + ε * (exp (-(s * a)) * survivorship p a) := by
  rw [← sub_eq_iff_eq_add']
  simp only [lotkaSum, ← sum_sub_distrib]
  rw [sum_eq_single_of_mem a ha]
  · rw [Function.update_self]
    ring
  · intro x _ hxa
    rw [Function.update_of_ne hxa, sub_self]

private theorem hasStrictDerivAt_discount (x : ℕ) (r : ℝ) :
    HasStrictDerivAt (fun s : ℝ ↦ exp (-(s * x))) (exp (-(r * x)) * -(x : ℝ)) r := by
  simpa only [one_mul, Pi.neg_apply, id_eq] using
    (((hasStrictDerivAt_id r).mul_const (x : ℝ)).neg).exp

private theorem hasStrictDerivAt_lotkaSum (N : ℕ) (p m : ℕ → ℝ) (r : ℝ) :
    HasStrictDerivAt (lotkaSum N p m) (-generationTime N p m r) r := by
  unfold lotkaSum generationTime
  rw [← sum_neg_distrib]
  refine HasStrictDerivAt.fun_sum fun x _ ↦ ?_
  convert ((hasStrictDerivAt_discount x r).mul_const (survivorship p x)).mul_const (m x) using 1
  ring

/-- **Positive generation time.** If every survival factor is positive, every fecundity is
nonnegative, and some age in `1, …, N` has positive fecundity, then the generation time is
positive at any real growth rate `r`. -/
theorem generationTime_pos (N : ℕ) (p m : ℕ → ℝ) (hp : ∀ i, 0 < p i)
    (hm : ∀ x, 0 ≤ m x) (hrep : ∃ x ∈ Icc 1 N, 0 < m x) (r : ℝ) :
    0 < generationTime N p m r := by
  have hweight (x : ℕ) (hx : x ∈ Icc 1 N) :
      0 < (x : ℝ) * exp (-(r * x)) * survivorship p x :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (mem_Icc.mp hx).1) (exp_pos _)) (prod_pos fun i _ ↦ hp i)
  obtain ⟨x, hx, hxm⟩ := hrep
  unfold generationTime
  exact sum_pos' (fun y hy ↦ mul_nonneg (hweight y hy).le (hm y))
    ⟨x, hx, mul_pos (hweight x hx) hxm⟩

/-- **Hamilton's fecundity sensitivity** (Hamilton 1966). With `p_a > 0` for all `a`, `m_x ≥ 0`
for all `x`, some `m_x > 0` with `1 ≤ x ≤ N`, and `r` solving the discrete Euler–Lotka equation
`lotkaSum N p m r = 1`, for an age `1 ≤ a ≤ N` the root `R(ε)` after changing `m_a` to `m_a + ε`
exists near `ε = 0`, equals `r` at `0`, and has derivative `e^{-ra} l_a / T` there.

Sources: Hamilton (1966); Baudisch (2005), eq. (9). -/
theorem hasDerivAt_root_fecundity (N : ℕ) (p m : ℕ → ℝ)
    (hp : ∀ a, 0 < p a) (hm : ∀ x, 0 ≤ m x) (hrep : ∃ x ∈ Icc 1 N, 0 < m x) (r : ℝ)
    (hr : lotkaSum N p m r = 1) (a : ℕ) (ha : a ∈ Icc 1 N) :
    ∃ R : ℝ → ℝ, R 0 = r ∧
      (∀ᶠ ε in 𝓝 0, lotkaSum N p (Function.update m a (m a + ε)) (R ε) = 1) ∧
      HasDerivAt R (exp (-(r * a)) * survivorship p a / generationTime N p m r) 0 := by
  let w (s : ℝ) := exp (-(s * a)) * survivorship p a
  have hw (s : ℝ) : 0 < w s := mul_pos (exp_pos _) (prod_pos fun i _ ↦ hp i)
  -- At each growth rate, `q` is the unique perturbation making the sum equal to one.
  let q (s : ℝ) := (1 - lotkaSum N p m s) / w s
  have hq0 : q r = 0 := by simp [q, hr]
  have hq : HasStrictDerivAt q (generationTime N p m r / w r) r := by
    have hw' := (hasStrictDerivAt_discount a r).mul_const (survivorship p a)
    convert ((hasStrictDerivAt_lotkaSum N p m r).const_sub 1).div hw' (hw r).ne' using 1
    rw [hr, sub_self, zero_mul, sub_zero, neg_neg, pow_two]
    exact (mul_div_mul_right _ _ (hw r).ne').symm
  have hq' : generationTime N p m r / w r ≠ 0 :=
    (div_pos (generationTime_pos N p m hp hm hrep r) (hw r)).ne'
  let R := hq.localInverse q _ r hq'
  refine ⟨R, ?_, ?_, ?_⟩
  · simpa only [R, hq0] using (hq.eventually_left_inverse hq').self_of_nhds
  · have hR : ∀ᶠ ε in 𝓝 0, q (R ε) = ε := by
      simpa only [R, hq0] using hq.eventually_right_inverse hq'
    filter_upwards [hR] with ε hε
    have he : 1 - lotkaSum N p m (R ε) = ε * w (R ε) := (div_eq_iff (hw (R ε)).ne').mp hε
    rw [lotkaSum_update N p m a ha]
    change lotkaSum N p m (R ε) + ε * w (R ε) = 1
    rw [add_comm, ← he, sub_add_cancel]
  · simpa only [R, hq0, inv_div, w] using (hq.to_localInverse hq').hasDerivAt

end Domains.Biology.Ecology.HamiltonFecunditySensitivity

namespace Domains.Biology.Ecology.HamiltonForceOfSelection

open Finset Real Domains.Biology.Ecology.HamiltonFecunditySensitivity

/-- **Hamilton's survival indicator** at age `a`: `(∑_{x=a+1}^N e^{-rx} l_x m_x) / T`. -/
noncomputable def survivalIndicator (N : ℕ) (p m : ℕ → ℝ) (r : ℝ) (a : ℕ) : ℝ :=
  (∑ x ∈ Icc (a + 1) N, exp (-(r * x)) * survivorship p x * m x) / generationTime N p m r

/-- **One-step decomposition of the survival indicator.** At age `a`, if `a + 1 ≤ N`,
add the normalized discounted fecundity at age `a + 1` to the indicator at that age.
If `a + 1 > N`, the tail is empty and the indicator is zero. -/
theorem survivalIndicator_eq_ite (N : ℕ) (p m : ℕ → ℝ) (r : ℝ) (a : ℕ) :
    survivalIndicator N p m r a = if a + 1 ≤ N then
      survivalIndicator N p m r (a + 1) +
        exp (-(r * (a + 1 : ℕ))) * survivorship p (a + 1) * m (a + 1) /
          generationTime N p m r else 0 := by
  split
  · rename_i ha
    have hI : Icc (a + 1) N = insert (a + 1) (Icc (a + 1 + 1) N) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : a + 1 ∉ Icc (a + 1 + 1) N := by simp
    simp only [survivalIndicator, hI, sum_insert hnot, add_div]
    rw [add_comm]
  · rename_i ha
    have hI : Icc (a + 1) N = ∅ := Icc_eq_empty ha
    simp [survivalIndicator, hI]

/-- **The force of selection on survival declines with age** (Hamilton 1966). With `p_a > 0` for
all `a`, `m_x ≥ 0` for all `x`, some `m_x > 0` with `1 ≤ x ≤ N`, and `r` solving the discrete
Euler–Lotka equation `lotkaSum N p m r = 1`: the survival indicator equals `1/T` at every age
`a` with no reproduction at ages `1, …, a`; it never increases from `a` to `a + 1`; and it
strictly decreases from `a` to `a + 1` whenever `a + 1 ≤ N` and `m_{a+1} > 0`.

Sources: Hamilton (1966); Jones, "Notes on Hamilton (1966)". -/
theorem survivalIndicator_antitone (N : ℕ) (p m : ℕ → ℝ)
    (hp : ∀ a, 0 < p a) (hm : ∀ x, 0 ≤ m x) (hrep : ∃ x ∈ Icc 1 N, 0 < m x) (r : ℝ)
    (hr : lotkaSum N p m r = 1) :
    (∀ a, (∀ x ∈ Icc 1 a, m x = 0) →
        survivalIndicator N p m r a = (generationTime N p m r)⁻¹) ∧
      (∀ a, survivalIndicator N p m r (a + 1) ≤ survivalIndicator N p m r a) ∧
      ∀ a, a + 1 ≤ N → 0 < m (a + 1) →
        survivalIndicator N p m r (a + 1) < survivalIndicator N p m r a := by
  have hT := generationTime_pos N p m hp hm hrep r
  have hweight (x : ℕ) : 0 < exp (-(r * x)) * survivorship p x :=
    mul_pos (exp_pos _) (prod_pos fun i _ ↦ hp i)
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have htail : (∑ x ∈ Icc (a + 1) N, exp (-(r * x)) * survivorship p x * m x) =
        lotkaSum N p m r := by
      unfold lotkaSum
      refine sum_subset (fun x hx ↦ ?_) (fun x hx hnot ↦ ?_)
      · obtain ⟨hl, hu⟩ := mem_Icc.mp hx
        exact mem_Icc.mpr ⟨by omega, hu⟩
      · obtain ⟨hl, hu⟩ := mem_Icc.mp hx
        have hxa : x ≤ a := by
          simp only [mem_Icc, hu, and_true] at hnot
          omega
        rw [ha x (mem_Icc.mpr ⟨hl, hxa⟩), mul_zero]
    rw [survivalIndicator, htail, hr, one_div]
  · intro a
    by_cases ha : a + 1 ≤ N
    · rw [survivalIndicator_eq_ite N p m r a, ite_eq_left ha]
      exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (hweight _).le (hm _)) hT.le)
    · rw [survivalIndicator_eq_ite N p m r a, ite_eq_right ha,
        survivalIndicator_eq_ite N p m r (a + 1),
        ite_eq_right (show ¬ a + 1 + 1 ≤ N by omega)]
  · intro a ha hma
    rw [survivalIndicator_eq_ite N p m r a, ite_eq_left ha]
    exact lt_add_of_pos_right _ (div_pos (mul_pos (hweight _) hma) hT)

end Domains.Biology.Ecology.HamiltonForceOfSelection

namespace Domains.Biology.Ecology.HamiltonFecunditySensitivity

open Finset Filter Topology Real Domains.Biology.Ecology.HamiltonForceOfSelection

/-- Survival probabilities with `p_a` multiplied by `e^u` (a shift of `ln p_a` by `u`). -/
noncomputable def scaleSurvival (p : ℕ → ℝ) (a : ℕ) (u : ℝ) : ℕ → ℝ :=
  Function.update p a (exp u * p a)

private theorem survivorship_scaleSurvival (p : ℕ → ℝ) (a x : ℕ) (u : ℝ) :
    survivorship (scaleSurvival p a u) x =
      (if a < x then exp u else 1) * survivorship p x := by
  by_cases h : a < x
  · have ha : a ∈ range x := mem_range.mpr h
    rw [ite_eq_left h, survivorship, scaleSurvival, prod_update_of_mem ha, survivorship,
      ← prod_sdiff (singleton_subset_iff.mpr ha), prod_singleton]
    ring
  · rw [ite_eq_right h, one_mul]
    unfold survivorship scaleSurvival
    exact prod_update_of_notMem (fun ha ↦ h (mem_range.mp ha)) p _

/-- **Euler–Lotka sum under a log-survival shift.** Multiplying the survival factor at `a` by
`exp u` adds `exp u - 1` times the discounted fecundity at ages `a + 1, …, N` to the sum. -/
theorem lotkaSum_scaleSurvival (N : ℕ) (p m : ℕ → ℝ) (a : ℕ) (u s : ℝ) :
    lotkaSum N (scaleSurvival p a u) m s = lotkaSum N p m s +
      (exp u - 1) * ∑ x ∈ Icc (a + 1) N, exp (-(s * x)) * survivorship p x * m x := by
  have htail : (Icc 1 N).filter (a < ·) = Icc (a + 1) N := by
    ext x
    simp only [mem_filter, mem_Icc]
    omega
  rw [← htail]
  simp only [lotkaSum, mul_sum, survivorship_scaleSurvival]
  rw [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : a < x <;> simp only [hx, ite_true, ite_false, one_mul, add_zero]; ring

/-- **Hamilton's survival sensitivity** (Hamilton 1966, eq. (8)). With `p_x > 0` for every age
`x`, `m_x ≥ 0`, some `m_x > 0` for `1 ≤ x ≤ N`, and `r` a root of the Euler–Lotka equation, the
root `R(u)` of the equation after shifting `ln p_a` by `u` exists near `u = 0`, equals `r` at
`0`, and has derivative `(∑_{x=a+1}^N e^{-rx} l_x m_x) / T` there.

Sources: Hamilton (1966), eq. (8); Baudisch (2005), eq. (4a). -/
public theorem hasDerivAt_root_log_survival (N : ℕ) (p m : ℕ → ℝ)
    (hp : ∀ a, 0 < p a) (hm : ∀ x, 0 ≤ m x) (hrep : ∃ x ∈ Icc 1 N, 0 < m x) (r : ℝ)
    (hr : lotkaSum N p m r = 1) (a : ℕ) :
    ∃ R : ℝ → ℝ, R 0 = r ∧ (∀ᶠ u in 𝓝 0, lotkaSum N (scaleSurvival p a u) m (R u) = 1) ∧
      HasDerivAt R (survivalIndicator N p m r a) 0 := by
  let B (s : ℝ) := ∑ x ∈ Icc (a + 1) N, exp (-(s * x)) * survivorship p x * m x
  have hweight (s : ℝ) (x : ℕ) : 0 < exp (-(s * x)) * survivorship p x :=
    mul_pos (exp_pos _) (prod_pos fun i _ ↦ hp i)
  by_cases hex : ∃ x ∈ Icc (a + 1) N, 0 < m x
  · have hB (s : ℝ) : 0 < B s := by
      obtain ⟨x, hx, hmx⟩ := hex
      exact sum_pos' (fun y _ ↦ mul_nonneg (hweight s y).le (hm y))
        ⟨x, hx, mul_pos (hweight s x) hmx⟩
    have hB' : HasStrictDerivAt B
        (∑ x ∈ Icc (a + 1) N, exp (-(r * x)) * -(x : ℝ) * survivorship p x * m x) r :=
      HasStrictDerivAt.fun_sum fun x _ ↦
        ((hasStrictDerivAt_discount x r).mul_const (survivorship p x)).mul_const (m x)
    -- First invert the shift in the survival multiplier, then substitute exp u - 1.
    let q (s : ℝ) := (1 - lotkaSum N p m s) / B s
    have hq0 : q r = 0 := by simp [q, hr]
    have hq : HasStrictDerivAt q (generationTime N p m r / B r) r := by
      convert ((hasStrictDerivAt_lotkaSum N p m r).const_sub 1).div hB' (hB r).ne' using 1
      rw [hr, sub_self, zero_mul, sub_zero, neg_neg, pow_two]
      exact (mul_div_mul_right _ _ (hB r).ne').symm
    have hq' : generationTime N p m r / B r ≠ 0 :=
      (div_pos (generationTime_pos N p m hp hm hrep r) (hB r)).ne'
    let I := hq.localInverse q _ r hq'
    let shift (u : ℝ) := exp u - 1
    have hshift : HasDerivAt shift 1 0 := by
      simpa only [shift, exp_zero] using (hasDerivAt_exp 0).sub_const 1
    have hshift0 : shift 0 = 0 := by simp [shift]
    refine ⟨I ∘ shift, ?_, ?_, ?_⟩
    · simpa only [Function.comp_apply, I, hshift0, hq0] using
        (hq.eventually_left_inverse hq').self_of_nhds
    · have hI : ∀ᶠ t in 𝓝 0, q (I t) = t := by
        simpa only [I, hq0] using hq.eventually_right_inverse hq'
      have htend : Tendsto shift (𝓝 0) (𝓝 0) := by
        simpa only [ContinuousAt, hshift0] using hshift.continuousAt
      filter_upwards [htend.eventually hI] with u hu
      have he := (div_eq_iff (hB (I (shift u))).ne').mp hu
      rw [Function.comp_apply, lotkaSum_scaleSurvival]
      change lotkaSum N p m (I (shift u)) + shift u * B (I (shift u)) = 1
      rw [← he, add_sub_cancel]
    · have hI' : HasDerivAt I (B r / generationTime N p m r) (shift 0) := by
        simpa only [I, hshift0, hq0, inv_div] using (hq.to_localInverse hq').hasDerivAt
      simpa only [mul_one, survivalIndicator, B] using hI'.comp 0 hshift
  · have hB (s : ℝ) : B s = 0 := by
      apply sum_eq_zero
      intro x hx
      rw [show m x = 0 from le_antisymm (le_of_not_gt fun hm' ↦ hex ⟨x, hx, hm'⟩) (hm x),
        mul_zero]
    refine ⟨fun _ ↦ r, rfl, Eventually.of_forall fun u ↦ ?_, ?_⟩
    · rw [lotkaSum_scaleSurvival, show (∑ x ∈ Icc (a + 1) N,
        exp (-(r * x)) * survivorship p x * m x) = 0 from hB r, mul_zero, add_zero, hr]
    · change HasDerivAt (fun _ : ℝ ↦ r) (B r / generationTime N p m r) 0
      rw [hB r, zero_div]
      exact hasDerivAt_const (0 : ℝ) r

end Domains.Biology.Ecology.HamiltonFecunditySensitivity
