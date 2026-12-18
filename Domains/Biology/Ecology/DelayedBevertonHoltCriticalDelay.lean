/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Critical delay in a delayed Beverton–Holt recurrence

The delayed Beverton–Holt model has positive parameters `a`, `b`, and `c`,
a delay of at least one, and nonnegative initial populations. This module
defines its update, critical delay, equilibria, solutions, and Lyapunov stability,
and proves equilibrium classification, global extinction, global persistence
for nonzero initial histories, and strict decrease of the positive equilibrium
with delay.

The threshold is converted to a comparison with the delay compounding factor.
Equilibria follow from a quadratic and a strictly increasing equilibrium product.
Extinction uses a decreasing weighted sum of the delayed history. Persistence
uses nested enclosing intervals whose endpoint limits coincide with the positive
equilibrium. Local contraction proves its Lyapunov stability; persistence from
arbitrarily small positive histories proves instability of zero.

Sources: S. H. Streipert and G. S. K. Wolkowicz, "An alternative delayed
population growth difference equation model", arXiv:2010.04378 (2020),
Section 2 (model, equations for `H`, `m`, `M`, `τ_c`), Theorems 3.2, 3.6, 3.7,
3.11 and 3.14, Propositions 3.8, 3.12 and 3.13,
https://doi.org/10.48550/arXiv.2010.04378.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.DelayedBevertonHoltCriticalDelayWanted

open Filter Topology

/-- `β = (1 + b)^τ`, the delay compounding factor. -/
noncomputable def beta (b : ℝ) (τ : ℕ) : ℝ := (1 + b) ^ τ

/-- `m(x) = 1 + b + c x`, the denominator of the undelayed part of `H`. -/
noncomputable def mFun (b c x : ℝ) : ℝ := 1 + b + c * x

/-- `M(x) = b β + (β - 1) c x`, the denominator of the delayed part of `H`. -/
noncomputable def MFun (b c : ℝ) (τ : ℕ) (x : ℝ) : ℝ :=
  b * beta b τ + (beta b τ - 1) * c * x

/-- The delayed Beverton–Holt update `H(x, y) = (x + a b y / M(y)) / m(x)`. -/
noncomputable def recMap (a b c : ℝ) (τ : ℕ) (x y : ℝ) : ℝ :=
  (x + a * b * y / MFun b c τ y) / mFun b c x

/-- The critical delay `τ_c = log (a / b) / log (1 + b)`. -/
noncomputable def tauCrit (a b : ℝ) : ℝ := Real.log (a / b) / Real.log (1 + b)

/-- The candidate equilibrium `z̃₊`, which `critical_delay` states is the unique positive
equilibrium exactly when `τ < ⌈τ_c⌉`:
`(-b (2 β - 1) + √(b² (2 β - 1)² + 4 b (a - b β) (β - 1))) / (2 c (β - 1))`. -/
noncomputable def posEq (a b c : ℝ) (τ : ℕ) : ℝ :=
  (-b * (2 * beta b τ - 1) +
    Real.sqrt (b ^ 2 * (2 * beta b τ - 1) ^ 2 + 4 * b * (a - b * beta b τ) * (beta b τ - 1))) /
    (2 * c * (beta b τ - 1))

/-- `z` solves the delayed recurrence: `z_{t+τ} = H(z_{t+τ-1}, z_t)` for all `t`. For `τ ≥ 1`,
with `s = t + τ - 1`, this is the model's recurrence `z_{s+1} = H(z_s, z_{s-τ+1})`. -/
def IsSolution (a b c : ℝ) (τ : ℕ) (z : ℕ → ℝ) : Prop :=
  ∀ t, z (t + τ) = recMap a b c τ (z (t + τ - 1)) (z t)

/-- `z⋆` is an equilibrium: the constant sequence at `z⋆` solves the recurrence,
equivalently `z⋆ = H(z⋆, z⋆)`. -/
def IsEquilibrium (a b c : ℝ) (τ : ℕ) (zstar : ℝ) : Prop :=
  zstar = recMap a b c τ zstar zstar

/-- `z⋆` is **Lyapunov stable** for nonnegative initial histories: for every
`ε > 0` there is `δ > 0` such that every solution whose initial segment
`(z_0, …, z_{τ-1})` is nonnegative and within `δ` of `z⋆` stays within `ε`
of `z⋆` for all `t`. -/
def IsStable (a b c : ℝ) (τ : ℕ) (zstar : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ z : ℕ → ℝ, IsSolution a b c τ z →
    (∀ i, i < τ → 0 ≤ z i) → (∀ i, i < τ → |z i - zstar| < δ) →
    ∀ t, |z t - zstar| < ε

private theorem beta_gt_one (b : ℝ) (hb : 0 < b) (τ : ℕ) (hτ : 1 ≤ τ) :
    1 < beta b τ := by
  exact one_lt_pow₀ (by linarith : 1 < 1 + b) (by omega)

private theorem threshold_iff (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (τ : ℕ) :
    (τ : ℤ) ≥ ⌈tauCrit a b⌉ ↔ a ≤ b * beta b τ := by
  have hl : 0 < Real.log (1 + b) := Real.log_pos (by linarith)
  have hp : 0 < beta b τ := pow_pos (by linarith : 0 < 1 + b) τ
  change ⌈tauCrit a b⌉ ≤ (τ : ℤ) ↔ _
  unfold beta at hp
  rw [Int.ceil_le]
  simp only [Int.cast_natCast]
  unfold tauCrit
  rw [div_le_iff₀ hl, ← Real.log_pow, Real.log_le_log_iff (div_pos ha hb) hp]
  simpa only [beta, mul_comm] using (div_le_iff₀ hb : a / b ≤ (1 + b) ^ τ ↔ _)

private theorem persistence_iff (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (τ : ℕ) :
    (τ : ℤ) < ⌈tauCrit a b⌉ ↔ b * beta b τ < a := by
  rw [← not_le]
  change ¬ ((τ : ℤ) ≥ ⌈tauCrit a b⌉) ↔ _
  rw [threshold_iff a b ha hb, not_le]

private theorem mFun_pos (b c x : ℝ) (hb : 0 < b) (hc : 0 < c) (hx : 0 ≤ x) :
    0 < mFun b c x := by
  unfold mFun
  positivity

private theorem MFun_pos (b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (x : ℝ) (hx : 0 ≤ x) : 0 < MFun b c τ x := by
  have hβ := beta_gt_one b hb τ hτ
  unfold MFun
  positivity

private theorem equilibrium_iff (a b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (x : ℝ) (hx : 0 ≤ x) :
    IsEquilibrium a b c τ x ↔ x = 0 ∨ (b + c * x) * MFun b c τ x = a * b := by
  have hm := mFun_pos b c x hb hc hx
  have hM := MFun_pos b c hb hc τ hτ x hx
  unfold IsEquilibrium recMap
  rw [eq_div_iff hm.ne']
  constructor
  · intro h
    have hh := congrArg (fun y : ℝ => y * MFun b c τ x) h
    simp only [add_mul, div_mul_cancel₀ _ hM.ne'] at hh
    have hz : x * ((b + c * x) * MFun b c τ x - a * b) = 0 := by
      unfold mFun at hh
      nlinarith only [hh]
    rcases mul_eq_zero.mp hz with hz | hz
    · exact Or.inl hz
    · exact Or.inr (sub_eq_zero.mp hz)
  · rintro (rfl | h)
    · simp
    · apply (mul_right_cancel₀ hM.ne')
      simp only [add_mul, div_mul_cancel₀ _ hM.ne']
      unfold mFun
      calc
        x * (1 + b + c * x) * MFun b c τ x =
            x * MFun b c τ x + x * ((b + c * x) * MFun b c τ x) := by ring
        _ = x * MFun b c τ x + a * b * x := by rw [h]; ring

private theorem zero_equilibrium (a b c : ℝ) (τ : ℕ) :
    IsEquilibrium a b c τ 0 := by
  simp [IsEquilibrium, recMap]

private theorem equilibrium_product_strictMono (b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) :
    (b + c * x) * MFun b c τ x < (b + c * y) * MFun b c τ y := by
  have hβ := beta_gt_one b hb τ hτ
  have hMx := MFun_pos b c hb hc τ hτ x hx
  have hlin : b + c * x < b + c * y := by nlinarith
  have hM : MFun b c τ x ≤ MFun b c τ y := by
    unfold MFun
    nlinarith [mul_pos (sub_pos.mpr hβ) hc]
  exact mul_lt_mul hlin hM hMx (by nlinarith)

private theorem extinction_equilibria (a b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (haβ : a ≤ b * beta b τ) :
    IsEquilibrium a b c τ 0 ∧
      ∀ x, 0 ≤ x → IsEquilibrium a b c τ x → x = 0 := by
  refine ⟨zero_equilibrium a b c τ, ?_⟩
  intro x hx heq
  rcases (equilibrium_iff a b c hb hc τ hτ x hx).mp heq with h | h
  · exact h
  · by_contra hx0
    have hprod := equilibrium_product_strictMono b c hb hc τ hτ 0 x
      (by rfl) (lt_of_le_of_ne hx (Ne.symm hx0))
    have haβ' := mul_le_mul_of_nonneg_right haβ hb.le
    simp only [MFun, mul_zero, add_zero] at hprod
    unfold MFun at h
    nlinarith only [h, hprod, haβ']

private theorem positive_equilibrium (a b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (haβ : b * beta b τ < a) :
    IsEquilibrium a b c τ (posEq a b c τ) ∧ 0 < posEq a b c τ := by
  let B := beta b τ
  let L := b * (2 * B - 1)
  let R := b * (a - b * B)
  let S := Real.sqrt (L ^ 2 + 4 * R * (B - 1))
  have hB : 1 < B := beta_gt_one b hb τ hτ
  have hR : 0 < R := mul_pos hb (sub_pos.mpr haβ)
  have hD : 0 ≤ L ^ 2 + 4 * R * (B - 1) := by positivity
  have hS : L < S := Real.lt_sqrt_of_sq_lt (by nlinarith [mul_pos hR (sub_pos.mpr hB)])
  have hd : 0 < 2 * c * (B - 1) := by positivity
  have hform : posEq a b c τ = (-L + S) / (2 * c * (B - 1)) := by
    dsimp [posEq, B, L, R, S]
    congr 2 <;> try apply congrArg Real.sqrt
    all_goals ring
  have hz : 0 < posEq a b c τ := by rw [hform]; exact div_pos (by linarith) hd
  refine ⟨(equilibrium_iff a b c hb hc τ hτ _ hz.le).mpr (Or.inr ?_), hz⟩
  have hmul := (eq_div_iff hd.ne').mp hform
  have hs : S = 2 * c * (B - 1) * posEq a b c τ + L := by linarith only [hmul]
  have hsq : S ^ 2 = L ^ 2 + 4 * R * (B - 1) := Real.sq_sqrt hD
  rw [hs] at hsq
  have hfac : (4 * (B - 1)) *
      ((B - 1) * (c * posEq a b c τ) ^ 2 + L * (c * posEq a b c τ) - R) = 0 := by
    nlinarith only [hsq]
  have hpoly := (mul_eq_zero.mp hfac).resolve_left (by positivity : 4 * (B - 1) ≠ 0)
  dsimp [L, R, B] at hpoly
  unfold MFun
  nlinarith only [hpoly]

private theorem persistence_equilibria (a b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (haβ : b * beta b τ < a) :
    IsEquilibrium a b c τ 0 ∧
      IsEquilibrium a b c τ (posEq a b c τ) ∧ 0 < posEq a b c τ ∧
      ∀ x, 0 ≤ x → IsEquilibrium a b c τ x → x = 0 ∨ x = posEq a b c τ := by
  obtain ⟨heq, hz⟩ := positive_equilibrium a b c hb hc τ hτ haβ
  refine ⟨zero_equilibrium a b c τ, heq, hz, ?_⟩
  intro x hx hxEq
  rcases (equilibrium_iff a b c hb hc τ hτ x hx).mp hxEq with hx0 | hprod
  · exact Or.inl hx0
  · right
    have hp := (equilibrium_iff a b c hb hc τ hτ _ hz.le).mp heq
    have hp' : (b + c * posEq a b c τ) * MFun b c τ (posEq a b c τ) = a * b :=
      hp.resolve_left hz.ne'
    rcases lt_trichotomy x (posEq a b c τ) with hlt | he | hgt
    · have := equilibrium_product_strictMono b c hb hc τ hτ x _ hx hlt
      linarith only [this, hprod, hp']
    · exact he
    · have := equilibrium_product_strictMono b c hb hc τ hτ _ x hz.le hgt
      linarith only [this, hprod, hp']

private theorem posEq_delay_strictAnti (a b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (τ₁ τ₂ : ℕ) (hτ₁ : 1 ≤ τ₁) (hτ : τ₁ < τ₂) (haβ : b * beta b τ₂ < a) :
    posEq a b c τ₂ < posEq a b c τ₁ := by
  have hτ₂ : 1 ≤ τ₂ := by omega
  have hβ : beta b τ₁ < beta b τ₂ := pow_lt_pow_right₀ (by linarith : 1 < 1 + b) hτ
  have haβ₁ : b * beta b τ₁ < a := (mul_lt_mul_of_pos_left hβ hb).trans haβ
  obtain ⟨heq₁, hz₁⟩ := positive_equilibrium a b c hb hc τ₁ hτ₁ haβ₁
  obtain ⟨heq₂, hz₂⟩ := positive_equilibrium a b c hb hc τ₂ hτ₂ haβ
  have hp₁ := ((equilibrium_iff a b c hb hc τ₁ hτ₁ _ hz₁.le).mp heq₁).resolve_left hz₁.ne'
  have hp₂ := ((equilibrium_iff a b c hb hc τ₂ hτ₂ _ hz₂.le).mp heq₂).resolve_left hz₂.ne'
  have hM : MFun b c τ₁ (posEq a b c τ₂) < MFun b c τ₂ (posEq a b c τ₂) := by
    unfold MFun
    nlinarith [mul_pos (sub_pos.mpr hβ) (show 0 < b + c * posEq a b c τ₂ by positivity)]
  have hp : (b + c * posEq a b c τ₂) * MFun b c τ₁ (posEq a b c τ₂) < a * b := by
    rw [← hp₂]
    exact mul_lt_mul_of_pos_left hM (by positivity)
  by_contra h
  rcases lt_or_eq_of_le (le_of_not_gt h) with hlt | he
  · have hm := equilibrium_product_strictMono b c hb hc τ₁ hτ₁ _ _ hz₁.le hlt
    linarith only [hp, hp₁, hm]
  · rw [he] at hp₁
    linarith only [hp, hp₁]

private theorem recMap_nonneg (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ recMap a b c τ x y := by
  have hm := mFun_pos b c x hb hc hx
  have hM := MFun_pos b c hb hc τ hτ y hy
  unfold recMap
  positivity

/-- Induction along the delayed recurrence: for `τ ≥ 1`, if a property `P` holds at
the initial terms `z i` with `i < τ` of a solution `z`, and `P x` and `P y` imply
`P (recMap a b c τ x y)`, then `P (z t)` holds for every `t`. -/
private theorem solution_invariant (a b c : ℝ) (τ : ℕ) (hτ : 1 ≤ τ) (z : ℕ → ℝ)
    (hsol : IsSolution a b c τ z) (P : ℝ → Prop) (hinit : ∀ i, i < τ → P (z i))
    (hstep : ∀ x y, P x → P y → P (recMap a b c τ x y)) (t : ℕ) : P (z t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
      by_cases ht : t < τ
      · exact hinit t ht
      · have he : t = (t - τ) + τ := by omega
        rw [he, hsol]
        exact hstep _ _ (ih (t - τ + τ - 1) (by omega)) (ih (t - τ) (by omega))

private theorem solution_nonneg (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (z : ℕ → ℝ) (hsol : IsSolution a b c τ z)
    (hinit : ∀ i, i < τ → 0 ≤ z i) (t : ℕ) : 0 ≤ z t :=
  solution_invariant a b c τ hτ z hsol (fun v => 0 ≤ v) hinit
    (fun x y hx hy => recMap_nonneg a b c ha hb hc τ hτ x y hx hy) t

private theorem recMap_le_linear (a b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (haβ : a ≤ b * beta b τ)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    recMap a b c τ x y ≤ (x + b * y) / (1 + b) := by
  have hm := mFun_pos b c x hb hc hx
  have hM := MFun_pos b c hb hc τ hτ y hy
  have hβ := beta_gt_one b hb τ hτ
  have haM : a ≤ MFun b c τ y := by
    unfold MFun
    nlinarith [mul_nonneg (by positivity : 0 ≤ (beta b τ - 1) * c) hy]
  have hg : a * b * y / MFun b c τ y ≤ b * y := by
    rw [div_le_iff₀ hM]
    nlinarith only [mul_le_mul_of_nonneg_right haM (mul_nonneg hb.le hy)]
  calc
    recMap a b c τ x y ≤ (x + b * y) / mFun b c x :=
      div_le_div_of_nonneg_right (add_le_add le_rfl hg) hm.le
    _ ≤ (x + b * y) / (1 + b) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith)
        (by unfold mFun; linarith [mul_nonneg hc.le hx])

private theorem extinction_bound (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (haβ : a ≤ b * beta b τ) (z : ℕ → ℝ)
    (hsol : IsSolution a b c τ z) (hinit : ∀ i, i < τ → 0 ≤ z i)
    (B : ℝ) (hB : ∀ i, i < τ → z i < B) (t : ℕ) : z t < B := by
  have hstep (x y : ℝ) (hx : 0 ≤ x ∧ x < B) (hy : 0 ≤ y ∧ y < B) :
      0 ≤ recMap a b c τ x y ∧ recMap a b c τ x y < B := by
    refine ⟨recMap_nonneg a b c ha hb hc τ hτ x y hx.1 hy.1, ?_⟩
    apply lt_of_le_of_lt (recMap_le_linear a b c hb hc τ hτ haβ x y hx.1 hy.1)
    rw [div_lt_iff₀ (by linarith : 0 < 1 + b)]
    nlinarith [hx.2, hy.2]
  exact (solution_invariant a b c τ hτ z hsol (fun v => 0 ≤ v ∧ v < B)
    (fun i hi => ⟨hinit i hi, hB i hi⟩) hstep t).2

private theorem extinction_stable (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (haβ : a ≤ b * beta b τ) : IsStable a b c τ 0 := by
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro z hsol hinit hclose t
  have hz := solution_nonneg a b c ha hb hc τ hτ z hsol hinit
  simp only [sub_zero, abs_of_nonneg (hz t)]
  apply extinction_bound a b c ha hb hc τ hτ haβ z hsol hinit ε
  intro i hi
  simpa only [sub_zero, abs_of_nonneg (hinit i hi)] using hclose i hi

private theorem extinction_dissipation (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (τ : ℕ) (hτ : 1 ≤ τ) (haβ : a ≤ b * beta b τ)
    (B x y : ℝ) (hB : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y) (hyB : y ≤ B) :
    b * (beta b τ - 1) * c / MFun b c τ B * y ^ 2 ≤
      x + b * y - (1 + b) * recMap a b c τ x y := by
  have hβ := beta_gt_one b hb τ hτ
  have hm := mFun_pos b c x hb hc hx
  have hM := MFun_pos b c hb hc τ hτ y hy
  have hMB := MFun_pos b c hb hc τ hτ B hB
  have hden : MFun b c τ y ≤ MFun b c τ B := by
    unfold MFun
    nlinarith [mul_nonneg (by positivity : 0 ≤ (beta b τ - 1) * c) (sub_nonneg.mpr hyB)]
  have hg : b * (beta b τ - 1) * c * y ^ 2 / MFun b c τ y ≤
      b * y - a * b * y / MFun b c τ y := by
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hM]
    unfold MFun
    nlinarith [mul_nonneg (mul_nonneg hb.le hy) (sub_nonneg.mpr haβ)]
  have hrec : recMap a b c τ x y * mFun b c x =
      x + a * b * y / MFun b c τ y := div_mul_cancel₀ _ hm.ne'
  have hn := recMap_nonneg a b c ha hb hc τ hτ x y hx hy
  have hlast : b * y - a * b * y / MFun b c τ y ≤
      x + b * y - (1 + b) * recMap a b c τ x y := by
    unfold mFun at hrec
    nlinarith [mul_nonneg (mul_nonneg hc.le hx) hn]
  calc
    b * (beta b τ - 1) * c / MFun b c τ B * y ^ 2 =
        b * (beta b τ - 1) * c * y ^ 2 / MFun b c τ B := by ring
    _ ≤ b * (beta b τ - 1) * c * y ^ 2 / MFun b c τ y :=
      div_le_div_of_nonneg_left (by positivity) hM hden
    _ ≤ b * y - a * b * y / MFun b c τ y := hg
    _ ≤ x + b * y - (1 + b) * recMap a b c τ x y := hlast

private theorem extinction_converges (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (haβ : a ≤ b * beta b τ) (z : ℕ → ℝ)
    (hsol : IsSolution a b c τ z) (hinit : ∀ i, i < τ → 0 ≤ z i) :
    Tendsto z atTop (𝓝 0) := by
  have hz := solution_nonneg a b c ha hb hc τ hτ z hsol hinit
  let B := 1 + ∑ i ∈ Finset.range τ, z i
  have hB : 0 ≤ B := add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hz i)
  have hinitB (i : ℕ) (hi : i < τ) : z i < B := by
    have hle := Finset.single_le_sum (fun j hj => hinit j (Finset.mem_range.mp hj))
      (Finset.mem_range.mpr hi)
    dsimp [B]
    linarith only [hle]
  have hbound (t : ℕ) : z t ≤ B :=
    (extinction_bound a b c ha hb hc τ hτ haβ z hsol hinit B hinitB t).le
  let d := b * (beta b τ - 1) * c / MFun b c τ B
  have hd : 0 < d := by
    have hβ := beta_gt_one b hb τ hτ
    have hM := MFun_pos b c hb hc τ hτ B hB
    dsimp [d]
    positivity
  let V (t : ℕ) := z (t + τ - 1) + b * ∑ i ∈ Finset.range τ, z (t + i)
  have hVpos (t : ℕ) : 0 ≤ V t :=
    add_nonneg (hz _) (mul_nonneg hb.le (Finset.sum_nonneg fun i _ => hz (t + i)))
  have hshift (t : ℕ) : (∑ i ∈ Finset.range τ, z (t + 1 + i)) =
      (∑ i ∈ Finset.range τ, z (t + i)) + z (t + τ) - z t := by
    have h₁ := Finset.sum_range_succ (fun i => z (t + i)) τ
    have h₂ := Finset.sum_range_succ' (fun i => z (t + i)) τ
    have he : (∑ i ∈ Finset.range τ, z (t + (i + 1))) =
        ∑ i ∈ Finset.range τ, z (t + 1 + i) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      omega
    simp only [Nat.add_zero] at h₂
    rw [he] at h₂
    linarith only [h₁, h₂]
  have hdiff (t : ℕ) : V t - V (t + 1) =
      z (t + τ - 1) + b * z t - (1 + b) * z (t + τ) := by
    dsimp [V]
    rw [show t + 1 + τ - 1 = t + τ by omega, hshift]
    ring
  have hdiss (t : ℕ) : d * (z t) ^ 2 ≤ V t - V (t + 1) := by
    rw [hdiff, hsol]
    exact extinction_dissipation a b c ha hb hc τ hτ haβ B _ _ hB (hz _) (hz _) (hbound t)
  have hanti : Antitone V := antitone_nat_of_succ_le fun t => by
    have hnonneg := mul_nonneg hd.le (sq_nonneg (z t))
    linarith only [hdiss t, hnonneg]
  have hV := tendsto_atTop_ciInf hanti (show BddBelow (Set.range V) from
    ⟨0, by rintro _ ⟨t, rfl⟩; exact hVpos t⟩)
  have hdiff0 : Tendsto (fun t => V t - V (t + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self] using hV.sub (hV.comp (tendsto_add_atTop_nat 1))
  have hweighted := squeeze_zero (fun t => mul_nonneg hd.le (sq_nonneg (z t))) hdiss hdiff0
  have hsquare : Tendsto (fun t => (z t) ^ 2) atTop (𝓝 0) := by
    simpa only [mul_div_cancel_left₀ _ hd.ne', zero_div] using hweighted.div_const d
  have hroot := Real.continuous_sqrt.tendsto (0 : ℝ) |>.comp hsquare
  change Tendsto (fun t => Real.sqrt ((z t) ^ 2)) atTop (𝓝 (Real.sqrt 0)) at hroot
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (hz _), Real.sqrt_zero] using hroot

private theorem recMap_sub_equilibrium (a b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (K x y : ℝ) (hK : 0 < K)
    (heq : IsEquilibrium a b c τ K) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    recMap a b c τ x y - K =
      ((1 - c * K) * (x - K) +
        (b * beta b τ * (b + c * K) / MFun b c τ y) * (y - K)) / mFun b c x := by
  have hm := mFun_pos b c x hb hc hx
  have hM := MFun_pos b c hb hc τ hτ y hy
  have hp := ((equilibrium_iff a b c hb hc τ hτ K hK.le).mp heq).resolve_left hK.ne'
  have hpy := congrArg (fun v : ℝ => v * y) hp
  unfold recMap
  field_simp [hm.ne', hM.ne']
  unfold mFun MFun at *
  nlinarith only [hpy]

private theorem positive_contraction (b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (K : ℝ) (hK : 0 < K) :
    (|1 - c * K| + b * beta b τ * (b + c * K) / MFun b c τ K) /
      mFun b c K < 1 := by
  have hβ := beta_gt_one b hb τ hτ
  have hβb : 1 + b ≤ beta b τ := by
    simpa only [beta, pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ 1 + b) hτ
  have hm := mFun_pos b c K hb hc hK.le
  have hM := MFun_pos b c hb hc τ hτ K hK.le
  have hsmall : b * beta b τ * (b + c * K) / MFun b c τ K ≤ b + c * K := by
    rw [div_le_iff₀ hM]
    unfold MFun
    nlinarith [mul_nonneg (by positivity : 0 ≤ (beta b τ - 1) * c * K)
      (by positivity : 0 ≤ b + c * K)]
  have hlarge : b * beta b τ * (b + c * K) / MFun b c τ K < 1 + b := by
    rw [div_lt_iff₀ hM]
    unfold MFun
    nlinarith [mul_nonneg (sub_nonneg.mpr hβb) (mul_nonneg hc.le hK.le)]
  rw [div_lt_iff₀ hm, one_mul]
  unfold mFun
  by_cases hs : c * K ≤ 1
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - c * K)]
    nlinarith [mul_pos hc hK]
  · rw [abs_of_neg (by linarith : 1 - c * K < 0)]
    linarith only [hlarge]

private theorem positive_step_bound (a b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (K x y d : ℝ) (hK : 0 < K)
    (heq : IsEquilibrium a b c τ K) (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 < d)
    (hxd : |x - K| < d) (hyd : |y - K| < d)
    (hq : (|1 - c * K| + b * beta b τ * (b + c * K) / MFun b c τ y) /
      mFun b c x < 1) : |recMap a b c τ x y - K| < d := by
  have hm := mFun_pos b c x hb hc hx
  have hM := MFun_pos b c hb hc τ hτ y hy
  have hβ := beta_gt_one b hb τ hτ
  have hB : 0 ≤ b * beta b τ * (b + c * K) / MFun b c τ y := by positivity
  rw [recMap_sub_equilibrium a b c hb hc τ hτ K x y hK heq hx hy,
    abs_div, abs_of_pos hm]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (abs_add_le _ _) hm.le)
  rw [abs_mul, abs_mul, abs_of_nonneg hB]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hxd.le (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hyd.le hB)) hm.le)
  rw [div_lt_iff₀ hm] at hq ⊢
  nlinarith only [mul_lt_mul_of_pos_right hq hd]

private theorem positive_stable (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (haβ : b * beta b τ < a) :
    IsStable a b c τ (posEq a b c τ) := by
  obtain ⟨heq, hK⟩ := positive_equilibrium a b c hb hc τ hτ haβ
  let K := posEq a b c τ
  let q (p : ℝ × ℝ) := (|1 - c * K| +
    b * beta b τ * (b + c * K) / MFun b c τ p.2) / mFun b c p.1
  have hMy : ContinuousAt (fun p : ℝ × ℝ => MFun b c τ p.2) (K, K) := by
    unfold MFun
    fun_prop
  have hmx : ContinuousAt (fun p : ℝ × ℝ => mFun b c p.1) (K, K) := by
    unfold mFun
    fun_prop
  have hm := mFun_pos b c K hb hc hK.le
  have hM := MFun_pos b c hb hc τ hτ K hK.le
  have hq : ContinuousAt q (K, K) :=
    (continuousAt_const.add (continuousAt_const.div hMy hM.ne')).div hmx hm.ne'
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (hq.eventually_lt continuousAt_const (positive_contraction b c hb hc τ hτ K hK))
  have hrect (x y : ℝ) (hx : |x - K| < r) (hy : |y - K| < r) : q (x, y) < 1 := by
    apply hball
    simpa only [Prod.dist_eq, Real.dist_eq, max_lt_iff] using And.intro hx hy
  intro ε hε
  let d := min ε r
  have hd : 0 < d := lt_min hε hr
  refine ⟨d, hd, ?_⟩
  intro z hsol hinit hclose t
  have hstep (x y : ℝ) (hx : 0 ≤ x ∧ |x - K| < d) (hy : 0 ≤ y ∧ |y - K| < d) :
      0 ≤ recMap a b c τ x y ∧ |recMap a b c τ x y - K| < d :=
    ⟨recMap_nonneg a b c ha hb hc τ hτ x y hx.1 hy.1,
      positive_step_bound a b c hb hc τ hτ K x y d hK heq hx.1 hy.1 hd hx.2 hy.2
        (hrect x y (hx.2.trans_le (min_le_right _ _)) (hy.2.trans_le (min_le_right _ _)))⟩
  exact (solution_invariant a b c τ hτ z hsol (fun v => 0 ≤ v ∧ |v - K| < d)
    (fun i hi => ⟨hinit i hi, hclose i hi⟩) hstep t).2.trans_le (min_le_left _ _)

private noncomputable def initialOrbit (a b c : ℝ) (τ : ℕ) (hτ : 1 ≤ τ)
    (η : ℝ) (n : ℕ) : ℝ :=
  if _h : n < τ then η else
    recMap a b c τ (initialOrbit a b c τ hτ η (n - 1))
      (initialOrbit a b c τ hτ η (n - τ))
termination_by n
decreasing_by all_goals omega

private theorem initialOrbit_initial (a b c : ℝ) (τ : ℕ) (hτ : 1 ≤ τ)
    (η : ℝ) (i : ℕ) (hi : i < τ) : initialOrbit a b c τ hτ η i = η := by
  rw [initialOrbit, dite_eq_left hi]

private theorem initialOrbit_solution (a b c : ℝ) (τ : ℕ) (hτ : 1 ≤ τ)
    (η : ℝ) : IsSolution a b c τ (initialOrbit a b c τ hτ η) := by
  intro t
  rw [initialOrbit, dite_eq_right (by omega : ¬ t + τ < τ), Nat.add_sub_cancel]

private theorem no_positive_cross_cycle (a b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (l u : ℝ) (hl : 0 < l) (hu : 0 < u)
    (hlu : l < u) (h₁ : l = recMap a b c τ u l) (h₂ : u = recMap a b c τ l u) : False := by
  have hβ := beta_gt_one b hb τ hτ
  have hβb : 1 + b ≤ beta b τ := by
    simpa only [beta, pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ 1 + b) hτ
  have hml := mFun_pos b c l hb hc hl.le
  have hmu := mFun_pos b c u hb hc hu.le
  have hMl := MFun_pos b c hb hc τ hτ l hl.le
  have hMu := MFun_pos b c hb hc τ hτ u hu.le
  have he₁ := (eq_div_iff hmu.ne').mp h₁
  have he₂ := (eq_div_iff hml.ne').mp h₂
  have hsub : (2 + b) * (l - u) =
      a * b * l / MFun b c τ l - a * b * u / MFun b c τ u := by
    unfold mFun at he₁ he₂
    nlinarith only [he₁, he₂]
  have hf : a * b * l / MFun b c τ l - a * b * u / MFun b c τ u =
      a * b * (b * beta b τ) * (l - u) / (MFun b c τ l * MFun b c τ u) := by
    field_simp [hMl.ne', hMu.ne']
    unfold MFun
    ring
  rw [hf] at hsub
  have hd := (eq_div_iff (mul_pos hMl hMu).ne').mp hsub
  have hfactor : (l - u) * ((2 + b) * MFun b c τ l * MFun b c τ u -
      a * b * (b * beta b τ)) = 0 := by nlinarith only [hd]
  have hab := sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left
    (sub_ne_zero.mpr hlu.ne))
  have he₁M := congrArg (fun v : ℝ => v * MFun b c τ l) he₁
  simp only [add_mul, div_mul_cancel₀ _ hMl.ne'] at he₁M
  have he₁B := congrArg (fun v : ℝ => v * (b * beta b τ)) he₁M
  have habL := congrArg (fun v : ℝ => v * l) hab
  have hzero : MFun b c τ l *
      (l * (b * beta b τ) + u * (b * beta b τ) +
        l * c * u * (2 * beta b τ - 2 - b)) = 0 := by
    unfold mFun at he₁B
    unfold MFun at he₁B habL ⊢
    nlinarith only [he₁B, habL]
  have hcoef : 0 < 2 * beta b τ - 2 - b := by linarith
  have hpos : 0 < MFun b c τ l *
      (l * (b * beta b τ) + u * (b * beta b τ) +
        l * c * u * (2 * beta b τ - 2 - b)) := by positivity
  linarith only [hzero, hpos]

private theorem recMap_mono_right (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (x y Y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hyY : y ≤ Y) :
    recMap a b c τ x y ≤ recMap a b c τ x Y := by
  have hm := mFun_pos b c x hb hc hx
  have hMy := MFun_pos b c hb hc τ hτ y hy
  have hMY := MFun_pos b c hb hc τ hτ Y (hy.trans hyY)
  have hβ := beta_gt_one b hb τ hτ
  unfold recMap
  apply div_le_div_of_nonneg_right (add_le_add le_rfl ?_) hm.le
  rw [div_le_div_iff₀ hMy hMY]
  unfold MFun
  nlinarith [mul_nonneg (by positivity : 0 ≤ a * b * (b * beta b τ)) (sub_nonneg.mpr hyY)]

private theorem recMap_sub_left (a b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (x X y : ℝ) (hx : 0 ≤ x) (hX : 0 ≤ X) (hy : 0 ≤ y) :
    recMap a b c τ X y - recMap a b c τ x y =
      (X - x) * (1 + b - c * (a * b * y / MFun b c τ y)) /
        (mFun b c X * mFun b c x) := by
  have hmx := mFun_pos b c x hb hc hx
  have hmX := mFun_pos b c X hb hc hX
  have hMy := MFun_pos b c hb hc τ hτ y hy
  unfold recMap
  field_simp [hmx.ne', hmX.ne', hMy.ne']
  unfold mFun
  ring

private noncomputable def lowerMap (a b c : ℝ) (τ : ℕ) (l u : ℝ) : ℝ :=
  min (recMap a b c τ l l) (recMap a b c τ u l)

private noncomputable def upperMap (a b c : ℝ) (τ : ℕ) (l u : ℝ) : ℝ :=
  max (recMap a b c τ l u) (recMap a b c τ u u)

private theorem rectangle_bounds (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (l u x y : ℝ) (hl : 0 ≤ l)
    (hxl : l ≤ x) (hxu : x ≤ u) (hyl : l ≤ y) (hyu : y ≤ u) :
    lowerMap a b c τ l u ≤ recMap a b c τ x y ∧
      recMap a b c τ x y ≤ upperMap a b c τ l u := by
  have hx := hl.trans hxl
  have hu := hx.trans hxu
  have hy := hl.trans hyl
  have hmonoL := recMap_mono_right a b c ha hb hc τ hτ x l y hx hl hyl
  have hmonoU := recMap_mono_right a b c ha hb hc τ hτ x y u hx hy hyu
  have hMxl := mul_pos (mFun_pos b c x hb hc hx) (mFun_pos b c l hb hc hl)
  have hMux := mul_pos (mFun_pos b c u hb hc hu) (mFun_pos b c x hb hc hx)
  have hlo : lowerMap a b c τ l u ≤ recMap a b c τ x l := by
    by_cases hs : 0 ≤ 1 + b - c * (a * b * l / MFun b c τ l)
    · apply (min_le_left _ _).trans
      apply sub_nonneg.mp
      rw [recMap_sub_left a b c hb hc τ hτ l x l hl hx hl]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hxl) hs) hMxl.le
    · apply (min_le_right _ _).trans
      apply sub_nonneg.mp
      rw [recMap_sub_left a b c hb hc τ hτ u x l hu hx hl]
      exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxu)
        (le_of_not_ge hs)) (mul_pos (mFun_pos b c x hb hc hx) (mFun_pos b c u hb hc hu)).le
  have hup : recMap a b c τ x u ≤ upperMap a b c τ l u := by
    by_cases hs : 0 ≤ 1 + b - c * (a * b * u / MFun b c τ u)
    · apply le_trans ?_ (le_max_right _ _)
      apply sub_nonneg.mp
      rw [recMap_sub_left a b c hb hc τ hτ x u u hx hu hu]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hxu) hs) hMux.le
    · apply le_trans ?_ (le_max_left _ _)
      apply sub_nonneg.mp
      rw [recMap_sub_left a b c hb hc τ hτ x l u hx hl hu]
      exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxl)
        (le_of_not_ge hs)) (mul_pos (mFun_pos b c l hb hc hl) (mFun_pos b c x hb hc hx)).le
  exact ⟨hlo.trans hmonoL, hmonoU.trans hup⟩

private theorem diagonal_comparison (a b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (K x : ℝ) (hK : 0 < K) (hx : 0 < x)
    (heq : IsEquilibrium a b c τ K) :
    (x < K → x < recMap a b c τ x x) ∧ (K < x → recMap a b c τ x x < x) := by
  have hm := mFun_pos b c x hb hc hx.le
  have hM := MFun_pos b c hb hc τ hτ x hx.le
  have hp := ((equilibrium_iff a b c hb hc τ hτ K hK.le).mp heq).resolve_left hK.ne'
  have hid : recMap a b c τ x x - x =
      x * (a * b - (b + c * x) * MFun b c τ x) / (mFun b c x * MFun b c τ x) := by
    unfold recMap
    field_simp [hm.ne', hM.ne']
    unfold mFun
    ring
  constructor
  · intro hxK
    have hprod := equilibrium_product_strictMono b c hb hc τ hτ x K hx.le hxK
    apply sub_pos.mp
    rw [hid]
    exact div_pos (mul_pos hx (by linarith only [hp, hprod])) (mul_pos hm hM)
  · intro hKx
    have hprod := equilibrium_product_strictMono b c hb hc τ hτ K x hK.le hKx
    apply sub_neg.mp
    rw [hid]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hx (by linarith only [hp, hprod]))
      (mul_pos hm hM)

private theorem fixed_first_unique (a b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (K y : ℝ) (hK : 0 < K) (hy : 0 ≤ y)
    (heq : IsEquilibrium a b c τ K) (hfix : y = recMap a b c τ K y) : y = K := by
  have hβ := beta_gt_one b hb τ hτ
  have hm := mFun_pos b c K hb hc hK.le
  have hM := MFun_pos b c hb hc τ hτ y hy
  let B := b * beta b τ * (b + c * K) / MFun b c τ y
  have hB : B ≤ b + c * K := by
    dsimp [B]
    rw [div_le_iff₀ hM]
    unfold MFun
    nlinarith [mul_nonneg (by positivity : 0 ≤ (beta b τ - 1) * c * y)
      (by positivity : 0 ≤ b + c * K)]
  have hBlt : B < mFun b c K := by unfold mFun; linarith only [hB]
  have h := congrArg (fun v : ℝ => v - K) hfix
  rw [recMap_sub_equilibrium a b c hb hc τ hτ K K y hK heq hK.le hy] at h
  simp only [sub_self, mul_zero, zero_add] at h
  have hmul := (eq_div_iff hm.ne').mp h
  have hf : (y - K) * (mFun b c K - B) = 0 := by nlinarith only [hmul]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (sub_pos.mpr hBlt).ne')

private theorem envelope_fixed_unique (a b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (K l u : ℝ) (hK : 0 < K) (hl : 0 < l)
    (hlK : l ≤ K) (hKu : K ≤ u) (heq : IsEquilibrium a b c τ K)
    (hlfix : l = lowerMap a b c τ l u) (hufix : u = upperMap a b c τ l u) :
    l = K ∧ u = K := by
  have hu : 0 < u := hK.trans_le hKu
  have hcrossL (hlt : l < K) : l = recMap a b c τ u l := by
    have hdiag := (diagonal_comparison a b c hb hc τ hτ K l hK hl heq).1 hlt
    rcases min_eq_iff.mp hlfix.symm with h | h
    · exact (by linarith only [h.1, hdiag] : False).elim
    · exact h.1.symm
  have hcrossU (hlt : K < u) : u = recMap a b c τ l u := by
    have hdiag := (diagonal_comparison a b c hb hc τ hτ K u hK hu heq).2 hlt
    rcases max_eq_iff.mp hufix.symm with h | h
    · exact h.1.symm
    · exact (by linarith only [h.1, hdiag] : False).elim
  rcases lt_or_eq_of_le hlK with hlK' | hlK'
  · rcases lt_or_eq_of_le hKu with hKu' | hKu'
    · exact (no_positive_cross_cycle a b c hb hc τ hτ l u hl hu (hlK'.trans hKu')
        (hcrossL hlK') (hcrossU hKu')).elim
    · have hcross := hcrossL hlK'
      rw [← hKu'] at hcross
      have he := fixed_first_unique a b c hb hc τ hτ K l hK hl.le heq hcross
      exact ⟨he, hKu'.symm⟩
  · rcases lt_or_eq_of_le hKu with hKu' | hKu'
    · have hcross := hcrossU hKu'
      rw [hlK'] at hcross
      exact ⟨hlK', fixed_first_unique a b c hb hc τ hτ K u hK hu.le heq hcross⟩
    · exact ⟨hlK', hKu'.symm⟩

private theorem trapped_converges (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (K l u : ℝ) (hK : 0 < K) (hl : 0 < l)
    (hlK : l ≤ K) (hKu : K ≤ u) (heq : IsEquilibrium a b c τ K)
    (htrap : ∀ x y, l ≤ x → x ≤ u → l ≤ y → y ≤ u →
      l ≤ recMap a b c τ x y ∧ recMap a b c τ x y ≤ u)
    (z : ℕ → ℝ) (hsol : IsSolution a b c τ z)
    (hinit : ∀ i, i < τ → l ≤ z i ∧ z i ≤ u) : Tendsto z atTop (𝓝 K) := by
  let p : ℕ → ℝ × ℝ := Nat.rec (l, u) (fun _ q =>
    (lowerMap a b c τ q.1 q.2, upperMap a b c τ q.1 q.2))
  have hKrec : recMap a b c τ K K = K := heq.symm
  have hnest (n : ℕ) : l ≤ (p n).1 ∧ (p n).1 ≤ (p (n + 1)).1 ∧
      (p (n + 1)).1 ≤ K ∧ K ≤ (p (n + 1)).2 ∧
      (p (n + 1)).2 ≤ (p n).2 ∧ (p n).2 ≤ u := by
    induction n with
    | zero =>
        have hll := htrap l l le_rfl (hlK.trans hKu) le_rfl (hlK.trans hKu)
        have hul := htrap u l (hlK.trans hKu) le_rfl le_rfl (hlK.trans hKu)
        have hlu := htrap l u le_rfl (hlK.trans hKu) (hlK.trans hKu) le_rfl
        have huu := htrap u u (hlK.trans hKu) le_rfl (hlK.trans hKu) le_rfl
        have hKr := rectangle_bounds a b c ha hb hc τ hτ l u K K hl.le hlK hKu hlK hKu
        rw [hKrec] at hKr
        exact ⟨le_rfl, le_min hll.1 hul.1, hKr.1, hKr.2, max_le hlu.2 huu.2, le_rfl⟩
    | succ n ih =>
        have hlow : 0 ≤ (p n).1 := hl.le.trans ih.1
        have hr1u : (p (n + 1)).1 ≤ (p n).2 :=
          ih.2.2.1.trans (ih.2.2.2.1.trans ih.2.2.2.2.1)
        have hrl2 : (p n).1 ≤ (p (n + 1)).2 :=
          ih.2.1.trans (ih.2.2.1.trans ih.2.2.2.1)
        have hll := rectangle_bounds a b c ha hb hc τ hτ (p n).1 (p n).2
          (p (n + 1)).1 (p (n + 1)).1 hlow ih.2.1 hr1u ih.2.1 hr1u
        have hul := rectangle_bounds a b c ha hb hc τ hτ (p n).1 (p n).2
          (p (n + 1)).2 (p (n + 1)).1 hlow hrl2 ih.2.2.2.2.1 ih.2.1 hr1u
        have hlu := rectangle_bounds a b c ha hb hc τ hτ (p n).1 (p n).2
          (p (n + 1)).1 (p (n + 1)).2 hlow ih.2.1 hr1u hrl2 ih.2.2.2.2.1
        have huu := rectangle_bounds a b c ha hb hc τ hτ (p n).1 (p n).2
          (p (n + 1)).2 (p (n + 1)).2 hlow hrl2 ih.2.2.2.2.1 hrl2 ih.2.2.2.2.1
        have hKr := rectangle_bounds a b c ha hb hc τ hτ (p (n + 1)).1 (p (n + 1)).2
          K K (hl.le.trans (ih.1.trans ih.2.1)) ih.2.2.1 ih.2.2.2.1 ih.2.2.1 ih.2.2.2.1
        rw [hKrec] at hKr
        exact ⟨ih.1.trans ih.2.1, le_min hll.1 hul.1, hKr.1, hKr.2,
          max_le hlu.2 huu.2, ih.2.2.2.2.1.trans ih.2.2.2.2.2⟩
  have hlowK (n : ℕ) : (p n).1 ≤ K := (hnest n).2.1.trans (hnest n).2.2.1
  have hKup (n : ℕ) : K ≤ (p n).2 := (hnest n).2.2.2.1.trans (hnest n).2.2.2.2.1
  have hmono : Monotone (fun n => (p n).1) := monotone_nat_of_le_succ fun n => (hnest n).2.1
  have hanti : Antitone (fun n => (p n).2) := antitone_nat_of_succ_le fun n => (hnest n).2.2.2.2.1
  have hBddLo : BddAbove (Set.range fun n => (p n).1) := ⟨K, by rintro _ ⟨n, rfl⟩; exact hlowK n⟩
  have hBddUp : BddBelow (Set.range fun n => (p n).2) := ⟨K, by rintro _ ⟨n, rfl⟩; exact hKup n⟩
  let L := ⨆ n, (p n).1
  let U := ⨅ n, (p n).2
  have hLK : L ≤ K := ciSup_le hlowK
  have hKU : K ≤ U := le_ciInf hKup
  have hlL : l ≤ L := le_ciSup hBddLo 0
  have hL : 0 < L := hl.trans_le hlL
  have hU : 0 < U := hK.trans_le hKU
  have hLo : Tendsto (fun n => (p n).1) atTop (𝓝 L) := tendsto_atTop_ciSup hmono hBddLo
  have hUp : Tendsto (fun n => (p n).2) atTop (𝓝 U) := tendsto_atTop_ciInf hanti hBddUp
  have hp : Tendsto p atTop (𝓝 (L, U)) := hLo.prodMk_nhds hUp
  have hmL := (mFun_pos b c L hb hc hL.le).ne'
  have hmU := (mFun_pos b c U hb hc hU.le).ne'
  have hML := (MFun_pos b c hb hc τ hτ L hL.le).ne'
  have hMU := (MFun_pos b c hb hc τ hτ U hU.le).ne'
  have hCL : ContinuousAt (fun q : ℝ × ℝ => lowerMap a b c τ q.1 q.2) (L, U) := by
    unfold lowerMap recMap mFun MFun
    fun_prop (disch := assumption)
  have hCU : ContinuousAt (fun q : ℝ × ℝ => upperMap a b c τ q.1 q.2) (L, U) := by
    unfold upperMap recMap mFun MFun
    fun_prop (disch := assumption)
  have hLoNext : Tendsto (fun n => (p (n + 1)).1) atTop (𝓝 L) := hLo.comp (tendsto_add_atTop_nat 1)
  have hUpNext : Tendsto (fun n => (p (n + 1)).2) atTop (𝓝 U) := hUp.comp (tendsto_add_atTop_nat 1)
  have hLoMap : Tendsto (fun n => (p (n + 1)).1) atTop (𝓝 (lowerMap a b c τ L U)) :=
    hCL.tendsto.comp hp
  have hUpMap : Tendsto (fun n => (p (n + 1)).2) atTop (𝓝 (upperMap a b c τ L U)) :=
    hCU.tendsto.comp hp
  obtain ⟨hLeq, hUeq⟩ := envelope_fixed_unique a b c hb hc τ hτ K L U hK hL hLK hKU heq
    (tendsto_nhds_unique hLoNext hLoMap) (tendsto_nhds_unique hUpNext hUpMap)
  rw [hLeq] at hLo
  rw [hUeq] at hUp
  have hglobal (t : ℕ) : l ≤ z t ∧ z t ≤ u :=
    solution_invariant a b c τ hτ z hsol (fun v => l ≤ v ∧ v ≤ u) hinit
      (fun x y hx hy => htrap x y hx.1 hx.2 hy.1 hy.2) t
  have htail (n t : ℕ) (ht : n * τ ≤ t) : (p n).1 ≤ z t ∧ z t ≤ (p n).2 := by
    induction n generalizing t with
    | zero => exact hglobal t
    | succ n ih =>
        have ht' : n * τ + τ ≤ t := by simpa only [Nat.succ_mul] using ht
        have he : t = t - τ + τ := by omega
        have hx := ih (t - τ + τ - 1) (by omega)
        have hy := ih (t - τ) (by omega)
        rw [he, hsol]
        exact rectangle_bounds a b c ha hb hc τ hτ (p n).1 (p n).2 _ _
          (hl.le.trans (hnest n).1) hx.1 hx.2 hy.1 hy.2
  have hdiv := Nat.tendsto_div_const_atTop (by omega : τ ≠ 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hLo.comp hdiv) (hUp.comp hdiv)
    (fun t => (htail (t / τ) t (Nat.div_mul_le_self t τ)).1)
    (fun t => (htail (t / τ) t (Nat.div_mul_le_self t τ)).2)

private theorem positive_history_converges (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (τ : ℕ) (hτ : 1 ≤ τ) (haβ : b * beta b τ < a)
    (z : ℕ → ℝ) (hsol : IsSolution a b c τ z)
    (hinit : ∀ i, i < τ → 0 < z i) : Tendsto z atTop (𝓝 (posEq a b c τ)) := by
  obtain ⟨heq, hK⟩ := positive_equilibrium a b c hb hc τ hτ haβ
  let K := posEq a b c τ
  have hβ := beta_gt_one b hb τ hτ
  have hcInv : 0 < 1 / c := div_pos zero_lt_one hc
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image (Finset.range τ) z
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hjpos := hinit j (Finset.mem_range.mp hj)
  let l := min (z j) (min K (1 / c)) / 2
  have hmin : 0 < min (z j) (min K (1 / c)) := lt_min hjpos (lt_min hK hcInv)
  have hl : 0 < l := div_pos hmin (by norm_num)
  have hlmin : l < min (z j) (min K (1 / c)) := by dsimp [l]; linarith only [hmin]
  have hlK : l < K := hlmin.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hlInv : l ≤ 1 / c := hlmin.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcl : c * l ≤ 1 := by nlinarith only [(le_div_iff₀ hc).mp hlInv]
  let S := ∑ i ∈ Finset.range τ, z i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i hi => (hinit i (Finset.mem_range.mp hi)).le
  let D := (1 + b) * (beta b τ - 1) * c
  have hD : 0 < D := by dsimp [D]; positivity
  have hquot : 0 < a * b / D := div_pos (mul_pos ha hb) hD
  obtain ⟨N, hN⟩ := exists_nat_gt (K + S + a * b / D + 1 / c + 1)
  let u : ℝ := N
  have hKu : K < u := by linarith only [hN, hK, hS, hquot, hcInv]
  have hSu : S < u := by linarith only [hN, hK, hS, hquot, hcInv]
  have hInvu : 1 / c < u := by linarith only [hN, hK, hS, hquot, hcInv]
  have hQu : a * b / D < u := by linarith only [hN, hK, hS, hquot, hcInv]
  have hu : 0 < u := hK.trans hKu
  have hcu : 1 ≤ c * u := by nlinarith only [(div_lt_iff₀ hc).mp hInvu]
  have hMu := MFun_pos b c hb hc τ hτ u hu.le
  have haMu : a * b ≤ (1 + b) * MFun b c τ u := by
    have h := (div_lt_iff₀ hD).mp hQu
    dsimp [D] at h
    unfold MFun
    nlinarith only [h, mul_pos (by linarith : 0 < 1 + b) (mul_pos hb (zero_lt_one.trans hβ))]
  have hfu : a * b * u / MFun b c τ u ≤ (1 + b) * u := by
    rw [div_le_iff₀ hMu]
    nlinarith only [mul_le_mul_of_nonneg_right haMu hu.le]
  have hml := mFun_pos b c l hb hc hl.le
  have hdiag := (diagonal_comparison a b c hb hc τ hτ K l hK hl heq).1 hlK
  unfold recMap at hdiag
  have hfl : l * (b + c * l) ≤ a * b * l / MFun b c τ l := by
    have h := (lt_div_iff₀ hml).mp hdiag
    unfold mFun at h
    nlinarith only [h]
  have htrap (x y : ℝ) (hxl : l ≤ x) (hxu : x ≤ u) (hyl : l ≤ y) (hyu : y ≤ u) :
      l ≤ recMap a b c τ x y ∧ recMap a b c τ x y ≤ u := by
    have hx := hl.le.trans hxl
    have hy := hl.le.trans hyl
    have hm := mFun_pos b c x hb hc hx
    have hlo : l ≤ recMap a b c τ x l := by
      unfold recMap
      rw [le_div_iff₀ hm]
      unfold mFun
      nlinarith only [hfl, mul_nonneg (sub_nonneg.mpr hxl) (sub_nonneg.mpr hcl)]
    have hup : recMap a b c τ x u ≤ u := by
      unfold recMap
      rw [div_le_iff₀ hm]
      unfold mFun
      nlinarith only [hfu, mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr hcu)]
    exact ⟨hlo.trans (recMap_mono_right a b c ha hb hc τ hτ x l y hx hl.le hyl),
      (recMap_mono_right a b c ha hb hc τ hτ x y u hx hy hyu).trans hup⟩
  apply trapped_converges a b c ha hb hc τ hτ K l u hK hl hlK.le hKu.le heq htrap z hsol
  intro i hi
  have hlzi : l ≤ z i := (hlmin.le.trans (min_le_left _ _)).trans
    (hjmin i (Finset.mem_range.mpr hi))
  have hziS : z i ≤ S := Finset.single_le_sum
    (fun j hj => (hinit j (Finset.mem_range.mp hj)).le) (Finset.mem_range.mpr hi)
  exact ⟨hlzi, hziS.trans hSu.le⟩

private theorem persistence_converges (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (haβ : b * beta b τ < a) (z : ℕ → ℝ)
    (hsol : IsSolution a b c τ z) (hinit : ∀ i, i < τ → 0 ≤ z i)
    (hnonzero : ∃ i, i < τ ∧ z i ≠ 0) : Tendsto z atTop (𝓝 (posEq a b c τ)) := by
  have hz := solution_nonneg a b c ha hb hc τ hτ z hsol hinit
  obtain ⟨i, hi, hi0⟩ := hnonzero
  have hzi : 0 < z i := lt_of_le_of_ne (hinit i hi) (Ne.symm hi0)
  let T := i + τ
  have hT : 0 < z T := by
    rw [hsol i]
    have hm := mFun_pos b c (z (i + τ - 1)) hb hc (hz _)
    have hM := MFun_pos b c hb hc τ hτ (z i) (hz _)
    have hx := hz (i + τ - 1)
    unfold recMap
    positivity
  have hpos (n : ℕ) : 0 < z (T + n) := by
    induction n with
    | zero => simpa only [Nat.add_zero] using hT
    | succ n ih =>
        have he : T + (n + 1) = T + (n + 1) - τ + τ := by dsimp [T]; omega
        have hxidx : T + (n + 1) - τ + τ - 1 = T + n := by dsimp [T]; omega
        rw [he, hsol, hxidx]
        have hm := mFun_pos b c (z (T + n)) hb hc (hz _)
        have hM := MFun_pos b c hb hc τ hτ (z (T + (n + 1) - τ)) (hz _)
        have hy := hz (T + (n + 1) - τ)
        unfold recMap
        positivity
  let w (n : ℕ) := z (T + n)
  have hwsol : IsSolution a b c τ w := by
    intro t
    change z (T + (t + τ)) = recMap a b c τ (z (T + (t + τ - 1))) (z (T + t))
    rw [show T + (t + τ) = T + t + τ by omega,
      show T + (t + τ - 1) = T + t + τ - 1 by omega]
    exact hsol (T + t)
  have hwlim := positive_history_converges a b c ha hb hc τ hτ haβ w hwsol (fun i _ => hpos i)
  apply (tendsto_add_atTop_iff_nat T).mp
  simpa only [w, Nat.add_comm] using hwlim

private theorem zero_unstable (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (τ : ℕ) (hτ : 1 ≤ τ) (haβ : b * beta b τ < a) : ¬ IsStable a b c τ 0 := by
  have hK := (positive_equilibrium a b c hb hc τ hτ haβ).2
  let K := posEq a b c τ
  have hhalf : 0 < K / 2 := by positivity
  intro hstable
  obtain ⟨δ, hδ, hδprop⟩ := hstable (K / 2) hhalf
  let η := min δ K / 2
  have hη : 0 < η := div_pos (lt_min hδ hK) (by norm_num)
  have hηδ : η < δ := by
    have := min_le_left δ K
    have := lt_min hδ hK
    dsimp [η]
    linarith
  let z := initialOrbit a b c τ hτ η
  have hsol : IsSolution a b c τ z := initialOrbit_solution a b c τ hτ η
  have hinit (i : ℕ) (hi : i < τ) : z i = η := initialOrbit_initial a b c τ hτ η i hi
  have hnonneg (i : ℕ) (hi : i < τ) : 0 ≤ z i := (hinit i hi) ▸ hη.le
  have hz := solution_nonneg a b c ha hb hc τ hτ z hsol hnonneg
  have hclose (i : ℕ) (hi : i < τ) : |z i - 0| < δ := by
    rw [hinit i hi, sub_zero, abs_of_pos hη]
    exact hηδ
  have hupper (t : ℕ) : z t < K / 2 := by
    simpa only [sub_zero, abs_of_nonneg (hz t)] using hδprop z hsol hnonneg hclose t
  have hlim := persistence_converges a b c ha hb hc τ hτ haβ z hsol hnonneg
    ⟨0, by omega, by rw [hinit 0 (by omega)]; exact hη.ne'⟩
  have hevent := (tendsto_order.mp hlim).1 (K / 2) (by dsimp [K]; linarith only [hK])
  obtain ⟨t, ht⟩ := hevent.exists
  exact (not_lt_of_ge (hupper t).le) ht

/-- **Critical delay in the delayed Beverton–Holt recurrence** (Streipert and
Wolkowicz, arXiv:2010.04378). For `a, b, c > 0`, with `τ_c`, `H`, equilibria and
solutions as above and `τ ≥ 1`:

1. (Equilibria) If `τ ≥ ⌈τ_c⌉`, `0` is an equilibrium and the only nonnegative
   one. If `τ < ⌈τ_c⌉`, `0` is an equilibrium and there is exactly one more
   nonnegative equilibrium, the positive `z̃₊`.
2. (Extinction) If `τ ≥ ⌈τ_c⌉`, `0` is globally asymptotically stable: Lyapunov
   stable, and every solution with nonnegative initial data converges to `0`.
3. (Persistence) If `τ < ⌈τ_c⌉`, `0` is unstable (`¬ IsStable`), while `z̃₊` is
   globally asymptotically stable: Lyapunov stable, and every solution with
   nonnegative, not identically zero initial data converges to `z̃₊`.
4. (Monotonicity) `z̃₊` strictly decreases when the delay increases, over delays
   in the persistence regime.

Sources: Streipert and Wolkowicz, arXiv:2010.04378, Section 2, Theorems 3.2,
3.6, 3.7, 3.11 and 3.14, Propositions 3.8, 3.12 and 3.13,
https://doi.org/10.48550/arXiv.2010.04378. -/
public theorem critical_delay (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∀ τ : ℕ, 1 ≤ τ → (τ : ℤ) ≥ ⌈tauCrit a b⌉ →
      IsEquilibrium a b c τ 0 ∧
      ∀ zstar, 0 ≤ zstar → IsEquilibrium a b c τ zstar → zstar = 0) ∧
    (∀ τ : ℕ, 1 ≤ τ → (τ : ℤ) < ⌈tauCrit a b⌉ →
      IsEquilibrium a b c τ 0 ∧
      IsEquilibrium a b c τ (posEq a b c τ) ∧ 0 < posEq a b c τ ∧
      ∀ zstar, 0 ≤ zstar → IsEquilibrium a b c τ zstar →
        zstar = 0 ∨ zstar = posEq a b c τ) ∧
    (∀ τ : ℕ, 1 ≤ τ → (τ : ℤ) ≥ ⌈tauCrit a b⌉ →
      IsStable a b c τ 0 ∧
      ∀ z : ℕ → ℝ, IsSolution a b c τ z → (∀ i, i < τ → 0 ≤ z i) →
        Tendsto z atTop (𝓝 0)) ∧
    (∀ τ : ℕ, 1 ≤ τ → (τ : ℤ) < ⌈tauCrit a b⌉ →
      ¬ IsStable a b c τ 0 ∧
      IsStable a b c τ (posEq a b c τ) ∧
      ∀ z : ℕ → ℝ, IsSolution a b c τ z → (∀ i, i < τ → 0 ≤ z i) →
        (∃ i, i < τ ∧ z i ≠ 0) → Tendsto z atTop (𝓝 (posEq a b c τ))) ∧
    ∀ τ₁ τ₂ : ℕ, 1 ≤ τ₁ → τ₁ < τ₂ → (τ₂ : ℤ) < ⌈tauCrit a b⌉ →
      posEq a b c τ₂ < posEq a b c τ₁
 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro τ hτ hcrit
    exact extinction_equilibria a b c hb hc τ hτ ((threshold_iff a b ha hb τ).mp hcrit)
  · intro τ hτ hcrit
    exact persistence_equilibria a b c hb hc τ hτ ((persistence_iff a b ha hb τ).mp hcrit)
  · intro τ hτ hcrit
    have haβ := (threshold_iff a b ha hb τ).mp hcrit
    exact ⟨extinction_stable a b c ha hb hc τ hτ haβ,
      extinction_converges a b c ha hb hc τ hτ haβ⟩
  · intro τ hτ hcrit
    have haβ := (persistence_iff a b ha hb τ).mp hcrit
    refine ⟨zero_unstable a b c ha hb hc τ hτ haβ,
      positive_stable a b c ha hb hc τ hτ haβ, ?_⟩
    exact persistence_converges a b c ha hb hc τ hτ haβ
  · intro τ₁ τ₂ hτ₁ hτ hcrit
    exact posEq_delay_strictAnti a b c hb hc τ₁ τ₂ hτ₁ hτ
      ((persistence_iff a b ha hb τ₂).mp hcrit)

end WantedExt.Biology.Ecology.DelayedBevertonHoltCriticalDelayWanted
