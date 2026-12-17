/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Narrow reaction zone estimate for the one-equation thrombin model -/

@[expose] public section

namespace WantedExt.Biology.ThrombinNarrowZoneWanted

open Filter Topology

/-- The reaction term `reaction n b σ w = b * w ^ n * (1 - w) - σ * w` of the scalar model `∂ₜ u = D
Δu + reaction n b σ u`. In the dimensionless one-equation thrombin model of Galochkina, Bouchnita,
Kurbatova and Volpert (2016, eq. (22)-(23)), `n = 3`, `σ = 1` and `b = M₁ M₂ M₃`, a product of that
model's dimensionless rate groups. -/
def reaction (n : ℕ) (b σ w : ℝ) : ℝ :=
  b * w ^ n * (1 - w) - σ * w

/-- `IsTravellingWave n b σ D wStar c w`: the profile `w` is twice continuously differentiable,
satisfies `D * w'' + c * w' + reaction n b σ w = 0` on the whole line, and tends to `wStar` at `-∞`
and to `0` at `+∞` (the profile equation of a travelling wave `u(x,t) = w(x - ct)` of `∂ₜ u = D Δu +
reaction n b σ u` from `wStar` to zero). -/
def IsTravellingWave (n : ℕ) (b σ D wStar c : ℝ) (w : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 w ∧
    (∀ x, D * deriv (deriv w) x + c * deriv w x + reaction n b σ (w x) = 0) ∧
    Tendsto w atBot (𝓝 wStar) ∧ Tendsto w atTop (𝓝 0)

/-- `decayRate D σ c = (-c - √(c ^ 2 + 4 * D * σ)) / (2 * D)`; for `D > 0` and `σ > 0` it is the
root with the minus sign of `D * r ^ 2 + c * r - σ = 0`, the characteristic equation of the linear
equation `D * w'' + c * w' - σ * w = 0` ahead of the front. -/
noncomputable def decayRate (D σ c : ℝ) : ℝ :=
  (-c - Real.sqrt (c ^ 2 + 4 * D * σ)) / (2 * D)

/-- `aheadProfile D σ wStar c x = wStar * exp (decayRate D σ c * x)`, the exponential branch ahead
of the concentrated reaction. -/
noncomputable def aheadProfile (D σ wStar c x : ℝ) : ℝ :=
  wStar * Real.exp (decayRate D σ c * x)

/-- `behindProfile wStar x = wStar`, the constant branch behind the concentrated reaction. -/
def behindProfile (wStar : ℝ) (_x : ℝ) : ℝ := wStar

/-- The narrow reaction zone profile in the moving frame: `narrowProfile D σ wStar c x` is
`behindProfile wStar x` for `x ≤ 0` and `aheadProfile D σ wStar c x` for `x > 0`; both branches
equal `wStar` at the origin. -/
noncomputable def narrowProfile (D σ wStar c x : ℝ) : ℝ :=
  if x ≤ 0 then behindProfile wStar x else aheadProfile D σ wStar c x

private theorem rateFacts {D σ : ℝ} (hD : 0 < D) (hσ : 0 < σ) (c : ℝ) :
    decayRate D σ c < 0 ∧ D * decayRate D σ c ^ 2 + c * decayRate D σ c - σ = 0 ∧
    2 * D ^ 2 * decayRate D σ c ^ 2 = c ^ 2 + c * Real.sqrt (c ^ 2 + 4 * D * σ) + 2 * D * σ := by
  let s := Real.sqrt (c ^ 2 + 4 * D * σ)
  have sq : s ^ 2 = c ^ 2 + 4 * D * σ := Real.sq_sqrt (by positivity)
  have hs : -c < s := by
    nlinarith [show 0 ≤ s from Real.sqrt_nonneg _, mul_pos hD hσ]
  change (-c - s) / (2 * D) < 0 ∧ D * ((-c - s) / (2 * D)) ^ 2 +
    c * ((-c - s) / (2 * D)) - σ = 0 ∧
    2 * D ^ 2 * ((-c - s) / (2 * D)) ^ 2 = c ^ 2 + c * s + 2 * D * σ
  refine ⟨div_neg_of_neg_of_pos (sub_neg.mpr hs) (by positivity), ?_, ?_⟩
  · field_simp
    linarith only [sq]
  · field_simp
    linarith only [sq]

-- The positive square root equals c plus the discriminant root, not its negative.
private theorem signedSpeed {D σ A : ℝ} (hD : 0 < D) (hσ : 0 < σ) (hA : 0 < A) (c : ℝ) :
    c ^ 2 + c * Real.sqrt (c ^ 2 + 4 * D * σ) + 2 * D * σ = A ↔
      c = (A - 2 * D * σ) / Real.sqrt (2 * A) := by
  let s := Real.sqrt (c ^ 2 + 4 * D * σ)
  let t := Real.sqrt (2 * A)
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s ^ 2 = c ^ 2 + 4 * D * σ := Real.sq_sqrt (by positivity)
  have t2 : t ^ 2 = 2 * A := Real.sq_sqrt (by positivity)
  have hp := mul_pos hD hσ
  rw [eq_div_iff ht.ne']
  change c ^ 2 + c * s + 2 * D * σ = A ↔ c * t = A - 2 * D * σ
  constructor
  · intro h
    have he : (c + s) ^ 2 = t ^ 2 := by linarith only [h, s2, t2]
    have pos : 0 < c + s := by nlinarith only [s2, hs, hp]
    have e := (sq_eq_sq₀ pos.le ht.le).mp he
    rw [← e]
    linarith only [h]
  · intro h
    have he : s ^ 2 = (t - c) ^ 2 := by linarith only [s2, t2, h]
    have pos : 0 ≤ t - c := by
      apply nonneg_of_mul_nonneg_left _ ht
      linarith only [h, t2, hp, hA]
    rw [(sq_eq_sq₀ hs pos).mp he]
    linarith only [h]

private theorem reactionDeriv (n : ℕ) (b σ x : ℝ) :
    deriv (reaction n b σ) x =
      b * (n * x ^ (n - 1)) * (1 - x) - b * x ^ n - σ := by
  have h := (((hasDerivAt_pow n x).const_mul b).mul
    ((hasDerivAt_id' x).const_sub 1)).sub ((hasDerivAt_id' x).const_mul σ)
  exact h.deriv.trans (by ring)

private theorem sourceIntegral (n : ℕ) (b z : ℝ) :
    (∫ w in (0 : ℝ)..z, b * w ^ n * (1 - w)) =
      b * (z ^ (n + 1) / ((n : ℝ) + 1) - z ^ (n + 2) / ((n : ℝ) + 2)) := by
  have e : (fun w : ℝ => b * w ^ n * (1 - w)) =
      fun w => b * (w ^ n - w ^ (n + 1)) := by
    funext w
    rw [pow_succ]
    ring
  have hp (m : ℕ) : Continuous (fun t : ℝ => t ^ m) := continuous_id.pow m
  rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((hp n).intervalIntegrable _ _) ((hp (n + 1)).intervalIntegrable _ _),
    integral_pow, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add_one]
  ring

private theorem aheadDerivs (D σ z c : ℝ) (x : ℝ) :
    HasDerivAt (aheadProfile D σ z c) (decayRate D σ c * aheadProfile D σ z c x) x ∧
    HasDerivAt (deriv (aheadProfile D σ z c))
      (decayRate D σ c ^ 2 * aheadProfile D σ z c x) x := by
  let r := decayRate D σ c
  let f := aheadProfile D σ z c
  have first (t : ℝ) : HasDerivAt f (r * f t) t := by
    have h := (((hasDerivAt_id' t).const_mul r).exp).const_mul z
    have e : z * (Real.exp (r * t) * (r * 1)) = r * f t := by
      change _ = r * (z * Real.exp (r * t))
      ring
    rw [e] at h
    exact h
  refine ⟨first x, ?_⟩
  rw [show deriv (aheadProfile D σ z c) = fun t => r * f t from funext fun t => (first t).deriv]
  exact (show r * (r * f x) = r ^ 2 * f x by ring) ▸ (first x).const_mul r

private theorem behindDerivs (z x : ℝ) :
    HasDerivAt (behindProfile z) 0 x ∧ HasDerivAt (deriv (behindProfile z)) 0 x := by
  refine ⟨hasDerivAt_const x z, ?_⟩
  rw [show deriv (behindProfile z) = fun _ => 0 from funext fun t => (hasDerivAt_const t z).deriv]
  exact hasDerivAt_const x 0

private theorem matching {D σ z I A : ℝ} (hD : 0 < D) (hσ : 0 < σ) (hz : 0 < z)
    (hA : A = (4 * D / z ^ 2) * I) (c : ℝ) :
    (deriv (aheadProfile D σ z c) 0) ^ 2 - (deriv (behindProfile z) 0) ^ 2 = (2 / D) * I ↔
      c ^ 2 + c * Real.sqrt (c ^ 2 + 4 * D * σ) + 2 * D * σ = A := by
  rw [(aheadDerivs D σ z c 0).1.deriv, (behindDerivs z 0).1.deriv,
    show aheadProfile D σ z c 0 = z by simp [aheadProfile], ← (rateFacts hD hσ c).2.2, hA]
  field_simp
  constructor <;> intro h <;> linarith only [h]

private theorem profileShape {D σ z : ℝ} (hz : 0 < z) (c : ℝ) (hr : decayRate D σ c < 0) :
    let w := narrowProfile D σ z c
    Continuous w ∧ Antitone w ∧
      Tendsto w atBot (𝓝 z) ∧ Tendsto w atTop (𝓝 0) ∧
      Tendsto (deriv w) (𝓝[>] 0) (𝓝 (z * decayRate D σ c)) ∧
      Tendsto (deriv w) (𝓝[<] 0) (𝓝 0) := by
  let r := decayRate D σ c
  let f := aheadProfile D σ z c
  let w := narrowProfile D σ z c
  have zero : f 0 = z := by simp [f, aheadProfile]
  have shape : w = fun t => f (max t 0) := by
    funext t
    rcases le_total t 0 with h | h
    · rw [max_eq_right h, zero]
      exact ite_eq_left h
    · rw [max_eq_left h]
      rcases h.eq_or_lt with rfl | ht
      · simp [w, narrowProfile, behindProfile, zero]
      · exact ite_eq_right ht.not_ge
  have cont : Continuous f := continuous_iff_continuousAt.mpr fun t =>
    (aheadDerivs D σ z c t).1.continuousAt
  have anti : Antitone f := by
    intro a b hab
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hab hr.le)) hz.le
  change Continuous w ∧ Antitone w ∧ Tendsto w atBot (𝓝 z) ∧ Tendsto w atTop (𝓝 0) ∧
    Tendsto (deriv w) (𝓝[>] 0) (𝓝 (z * r)) ∧ Tendsto (deriv w) (𝓝[<] 0) (𝓝 0)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [shape]
    exact cont.comp (continuous_id.max continuous_const)
  · rw [shape]
    exact fun _ _ h => anti (max_le_max h le_rfl)
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    exact (ite_eq_left ht.le).symm
  · have lim : Tendsto (fun t : ℝ => r * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg hr
    have hf : Tendsto f atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_atBot.comp lim).const_mul z
      rw [mul_zero] at h
      exact h
    apply hf.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (ite_eq_right ht.not_ge).symm
  · have hl : Tendsto f (𝓝[>] 0) (𝓝 z) := by
      rw [← zero]
      exact cont.continuousAt.continuousWithinAt
    rw [mul_comm z r]
    apply (hl.const_mul r).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have eq : w =ᶠ[𝓝 t] f := by
      filter_upwards [Ioi_mem_nhds (show 0 < t from ht)] with u hu
      exact ite_eq_right (not_le.mpr hu)
    exact ((aheadDerivs D σ z c t).1.deriv).symm.trans eq.deriv_eq.symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have eq : w =ᶠ[𝓝 t] behindProfile z := by
      filter_upwards [Iio_mem_nhds (show t < 0 from ht)] with u hu
      exact ite_eq_left (le_of_lt hu)
    exact (eq.deriv_eq.trans (behindDerivs z t).1.deriv).symm

/-- Narrow reaction zone construction and its unique signed approximate speed for
`∂ₜ u = D Δu + b uⁿ(1-u) - σu`, with an integer `n ≥ 2` and `b, σ, D > 0`. The upper equilibrium
lies in `(0,1)` and is the
largest positive equilibrium there. Strict stability is expressed by
`(n - 1) / n < wStar`, excluding the double-root threshold, as required by the
bistable setting. The linear branches solve `D w'' + c w' = 0` behind the front
and `D w'' + c w' - σw = 0` ahead, with the prescribed end states. Their one-sided
slopes impose the derivative-square jump. Its normalized reaction integral is
`A = 4bD(wStar^(n-1)/(n+1) - wStar^n/(n+2)) > 0`; the jump is equivalent to
`c² + c√(c²+4Dσ) + 2Dσ = A`, and hence to
`c = (A - 2Dσ)/√(2A)`. No positive-speed restriction is imposed.

This is an approximate construction, not a claim that `narrowProfile` satisfies
`IsTravellingWave` for the nonlinear equation. The specialization to dimensionless
thrombin has `n = 3`, `σ = 1`, and `b = M₁ M₂ M₃`. The source's numerical
underestimation, improved accuracy as `n` grows (reported accurate for `n ≥ 3`),
and order-of-magnitude experimental agreement are empirical remarks, with no
quantitative error bound asserted here.

Sources: Tatiana Galochkina, Anass Bouchnita, Polina Kurbatova and Vitaly Volpert,
"Reaction-diffusion waves of blood coagulation" (2016), Section 5 and Appendix B,
https://doi.org/10.48550/arXiv.1604.07635;
Ya. B. Zeldovich and D. A. Frank-Kamenetskii, "A theory of thermal propagation of
flame", Acta Physicochimica URSS 9 (1938). -/
public theorem narrow_reaction_zone_speed
    (n : ℕ) (hn : 2 ≤ n) (b σ D wStar : ℝ)
    (hb : 0 < b) (hσ : 0 < σ) (hD : 0 < D)
    (hwStar : wStar ∈ Set.Ioo 0 1)
    (hequilibrium : b * wStar ^ (n - 1) * (1 - wStar) = σ)
    -- Maximality identifies the source's branch; strict stability suffices for the calculation.
    (_hlargest : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      b * w ^ (n - 1) * (1 - w) = σ → w ≤ wStar)
    (hstable : ((n : ℝ) - 1) / n < wStar) :
    let I := ∫ w in (0 : ℝ)..wStar, b * w ^ n * (1 - w)
    let A := 4 * b * D *
      (wStar ^ (n - 1) / ((n : ℝ) + 1) - wStar ^ n / ((n : ℝ) + 2))
    let c₁ := (A - 2 * D * σ) / Real.sqrt (2 * A)
    reaction n b σ 0 = 0 ∧ reaction n b σ wStar = 0 ∧
    deriv (reaction n b σ) 0 < 0 ∧ deriv (reaction n b σ) wStar < 0 ∧
    I = b * (wStar ^ (n + 1) / ((n : ℝ) + 1) -
      wStar ^ (n + 2) / ((n : ℝ) + 2)) ∧
    A = (4 * D / wStar ^ 2) * I ∧ 0 < A ∧
    (∀ c : ℝ,
      let r := decayRate D σ c
      let wAhead := aheadProfile D σ wStar c
      let wBehind := behindProfile wStar
      let w := narrowProfile D σ wStar c
      r < 0 ∧
      (∀ x, HasDerivAt wAhead (r * wAhead x) x ∧
        HasDerivAt (deriv wAhead) (r ^ 2 * wAhead x) x) ∧
      (∀ x, HasDerivAt wBehind 0 x ∧ HasDerivAt (deriv wBehind) 0 x) ∧
      (∀ x > 0, D * deriv (deriv wAhead) x + c * deriv wAhead x - σ * wAhead x = 0) ∧
      (∀ x < 0, D * deriv (deriv wBehind) x + c * deriv wBehind x = 0) ∧
      wAhead 0 = wStar ∧ wBehind 0 = wStar ∧
      Continuous w ∧ Antitone w ∧
      Tendsto w atBot (𝓝 wStar) ∧ Tendsto w atTop (𝓝 0) ∧
      Tendsto (deriv w) (𝓝[>] 0) (𝓝 (wStar * r)) ∧
      Tendsto (deriv w) (𝓝[<] 0) (𝓝 0) ∧
      ((deriv wAhead 0) ^ 2 - (deriv wBehind 0) ^ 2 = (2 / D) * I ↔
        c ^ 2 + c * Real.sqrt (c ^ 2 + 4 * D * σ) + 2 * D * σ = A) ∧
      (c ^ 2 + c * Real.sqrt (c ^ 2 + 4 * D * σ) + 2 * D * σ = A ↔ c = c₁)) ∧
    (∃! c : ℝ, (deriv (aheadProfile D σ wStar c) 0) ^ 2 -
      (deriv (behindProfile wStar) 0) ^ 2 = (2 / D) * I) ∧
    (∀ M₁ M₂ M₃ : ℝ, n = 3 → σ = 1 → b = M₁ * M₂ * M₃ →
      let A₃ := 4 * (M₁ * M₂ * M₃) * D * (wStar ^ 2 / 4 - wStar ^ 3 / 5)
      A = A₃ ∧ c₁ = (A₃ - 2 * D) / Real.sqrt (2 * A₃)) := by
  intro I A c₁
  have hz := hwStar.1
  have hz' := hwStar.2
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have powStep : wStar ^ n = wStar ^ (n - 1) * wStar := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hI := sourceIntegral n b wStar
  have hA : A = (4 * D / wStar ^ 2) * I := by
    have e : wStar ^ (n + 1) = wStar ^ (n - 1) * wStar ^ 2 := by
      rw [← pow_add, show n - 1 + 2 = n + 1 by omega]
    unfold A I
    rw [hI, e, pow_add wStar n 2]
    field_simp
  have pos : 0 < A := by
    have h : wStar ^ n / ((n : ℝ) + 2) < wStar ^ (n - 1) / ((n : ℝ) + 1) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity), powStep]
      have h₁ : wStar * ((n : ℝ) + 1) < (n : ℝ) + 2 := by
        nlinarith only [mul_pos (sub_pos.mpr hz') (show 0 < (n : ℝ) + 1 by positivity)]
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left h₁ (pow_pos hz _)
    exact mul_pos (by positivity) (sub_pos.mpr h)
  refine ⟨?_, ?_, ?_, ?_, hI, hA, pos, ?_, ?_, ?_⟩
  · simp [reaction, zero_pow (by omega : n ≠ 0)]
  · unfold reaction
    rw [powStep, ← hequilibrium]
    ring
  · rw [reactionDeriv, zero_pow (by omega : n - 1 ≠ 0), zero_pow (by omega : n ≠ 0)]
    linarith only [hσ]
  · rw [reactionDeriv, ← hequilibrium, powStep]
    have h := (div_lt_iff₀ hn').mp hstable
    have neg := mul_neg_of_pos_of_neg (mul_pos hb (pow_pos hz (n - 1))) (sub_neg.mpr h)
    linarith only [neg]
  · intro c r wAhead wBehind w
    obtain ⟨hr, eqn, _⟩ := rateFacts hD hσ c
    obtain ⟨cont, anti, bot, top, right, left⟩ := profileShape hz c hr
    refine ⟨hr, aheadDerivs D σ wStar c, behindDerivs wStar, ?_, ?_,
      by simp [wAhead, aheadProfile], rfl, cont, anti, bot, top, right, left,
      matching hD hσ hz hA c, signedSpeed hD hσ pos c⟩
    · intro x _
      obtain ⟨first, second⟩ := aheadDerivs D σ wStar c x
      unfold wAhead
      rw [second.deriv, first.deriv]
      linarith only [congrArg (fun t => t * aheadProfile D σ wStar c x) eqn]
    · intro x _
      obtain ⟨first, second⟩ := behindDerivs wStar x
      unfold wBehind
      rw [second.deriv, first.deriv]
      ring
  · have iffSpeed (c : ℝ) := (matching hD hσ hz hA c).trans (signedSpeed hD hσ pos c)
    exact ⟨c₁, (iffSpeed c₁).2 rfl, fun c hc => (iffSpeed c).1 hc⟩
  · intro M₁ M₂ M₃ hn₃ hσ₁ hb₃ A₃
    have e : A = A₃ := by
      unfold A A₃
      rw [hn₃, hb₃]
      norm_num
    exact ⟨e, by unfold c₁; rw [e, hσ₁, mul_one]⟩

end WantedExt.Biology.ThrombinNarrowZoneWanted
