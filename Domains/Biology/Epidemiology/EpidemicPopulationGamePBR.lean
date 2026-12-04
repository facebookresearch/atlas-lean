/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PerturbedBestResponse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Fin.Basic
public import Domains.Biology.Epidemiology.SEIRGlobalStability
import Mathlib.Analysis.Calculus.Deriv.Mul
import MathlibExt.Analysis.ODE.ScalarLinearUniqueness
import Domains.Biology.Epidemiology.SISVaccination
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# Convergence of the SIRS epidemic population game under perturbed best response dynamics

Draft: model and Lyapunov identity.
-/

@[expose] public section

open Set Filter Real
open scoped Topology

namespace Domains.Biology.Epidemiology.EpidemicPopulationGamePBR

open MathlibExt.GameTheory.PerturbedBestResponse
open MathlibExt.Biology.Epidemiology.SEIRVital

variable {n : ℕ}

/-- **Parameters of the SIRS epidemic population game.** ... -/
structure Parameters (n : ℕ) where
  /-- The transmission rates `β⃗ᵢ` of the strategies. -/
  β : Fin n → ℝ
  /-- The recovery rate `γ`. -/
  γ : ℝ
  /-- The waning-immunity rate `ψ`. -/
  ψ : ℝ
  /-- The birth rate `θ`. -/
  θ : ℝ
  /-- The time scale `κ` of the planner's state. -/
  κ : ℝ
  /-- The weight `υ` of the transmission-rate error in the planner's dynamics. -/
  υ : ℝ
  /-- The target endemic transmission rate `β̄`. -/
  βbar : ℝ
  /-- The stationary reward vector `r̄`. -/
  rbar : Fin n → ℝ
  /-- The strategy costs `c(I)` as functions of the infectious fraction `I`. -/
  c : ℝ → Fin n → ℝ

namespace Parameters

variable (P : Parameters n)

-- `σ = γ + θ`.
def σ : ℝ := P.γ + P.θ

-- `ω = ψ + θ`.
def ω : ℝ := P.ψ + P.θ

-- `η = ω / (ω + γ)` (with `x / 0 = 0`).
noncomputable def η : ℝ := P.ω / (P.ω + P.γ)

-- The target endemic infectious fraction `Ī = η (1 - σ / β̄)`.
noncomputable def Ibar : ℝ := P.η * (1 - P.σ / P.βbar)

-- The reference endemic infectious fraction `Î = η (1 - σ / 𝓑)` at the mean rate `𝓑`.
noncomputable def Ihat (B : ℝ) : ℝ := P.η * (1 - P.σ / B)

-- The reference endemic recovered fraction `R̂ = (1 - η) (1 - σ / 𝓑)`.
noncomputable def Rhat (B : ℝ) : ℝ := (1 - P.η) * (1 - P.σ / B)

-- The cost differentials `c̃ᵢ(I) = cᵢ(I) - cₙ(I)`, with `n` the last strategy `⊤`.
def ctilde [NeZero n] (I : ℝ) : Fin n → ℝ := fun i => P.c I i - P.c I ⊤

-- The reward `r = q β⃗ + r̄ + c̃(I) - c̃(Ī)` of the payoff mechanism.
noncomputable def reward [NeZero n] (I q : ℝ) : Fin n → ℝ :=
  q • P.β + P.rbar + P.ctilde I - P.ctilde P.Ibar

-- The rate `G = κ ((Î - I) + η (log I - log Î) + υ² (β̄ - 𝓑) + (𝓑 / γ) (R - R̂) (1 - η - R))`
-- of the planner's state.
noncomputable def plannerRate (I R B : ℝ) : ℝ :=
  P.κ * ((P.Ihat B - I) + P.η * (Real.log I - Real.log (P.Ihat B)) + P.υ ^ 2 * (P.βbar - B) +
    B / P.γ * (R - P.Rhat B) * (1 - P.η - R))

end Parameters

/-- **Solution of the closed loop of the SIRS epidemic population game.** ... -/
structure IsSolution [NeZero n] (P : Parameters n) (Q : (Fin n → ℝ) → ℝ) (I R q : ℝ → ℝ)
    (x : ℝ → Fin n → ℝ) : Prop where
  /-- `İ = (𝓑 (1 - I - R) - σ) I` with `𝓑 = β⃗ ⬝ᵥ x`. -/
  infected : ∀ t, 0 ≤ t →
    HasDerivWithinAt I ((P.β ⬝ᵥ x t * (1 - I t - R t) - P.σ) * I t) (Ici 0) t
  /-- `Ṙ = γ I - ω R`. -/
  recovered : ∀ t, 0 ≤ t → HasDerivWithinAt R (P.γ * I t - P.ω * R t) (Ici 0) t
  /-- `q̇ = G(I, R, 𝓑)`. -/
  planner : ∀ t, 0 ≤ t → HasDerivWithinAt q (P.plannerRate (I t) (R t) (P.β ⬝ᵥ x t)) (Ici 0) t
  /-- `ẋ = C(p) - x` with payoff `p = r - c(I)`. -/
  population : ∀ t, 0 ≤ t →
    HasDerivWithinAt x (choice Q (P.reward (I t) (q t) - P.c (I t)) - x t) (Ici 0) t

namespace Parameters

variable (P : Parameters n)

-- The constant part `p₀ = r̄ - c̃(Ī)` of the payoff.
noncomputable def payoffBase [NeZero n] : Fin n → ℝ := P.rbar - P.ctilde P.Ibar

-- The epidemic part of the storage function, in the scaled variables `𝓘 = 𝓑 I`, `𝓡 = 𝓑 R`:
-- `𝒮 = (𝓘 - 𝓘̂) + 𝓘̂ log (𝓘̂ / 𝓘) + (𝓡 - 𝓡̂)² / (2 γ) + υ² (𝓑 - β̄)² / 2` with
-- `𝓘̂ = η (𝓑 - σ)` and `𝓡̂ = (1 - η) (𝓑 - σ)` (any real arguments; Lean's conventions).
noncomputable def epgStorage (I R B : ℝ) : ℝ :=
  volterra (P.η * (B - P.σ)) (B * I) + 1 / (2 * P.γ) * (B * R - (1 - P.η) * (B - P.σ)) ^ 2 +
    P.υ ^ 2 / 2 * (B - P.βbar) ^ 2

end Parameters

variable {P : Parameters n}

-- The payoff `r - c(I)` is `q β⃗ + p₀` up to a common shift, so it has the same choice.
theorem choice_payoff [NeZero n] {Q : (Fin n → ℝ) → ℝ} (hQ : IsAdmissiblePerturbation Q)
    (I q : ℝ) : choice Q (P.reward I q - P.c I) = choice Q (q • P.β + P.payoffBase) := by
  have h : P.reward I q - P.c I = fun i => (q • P.β + P.payoffBase) i + -P.c I ⊤ := by
    ext i
    simp only [Parameters.reward, Parameters.payoffBase, Parameters.ctilde, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, choice_add_const hQ]

-- The identity behind the Lyapunov function: the derivative of `𝒮` along the closed loop, at a
-- state with `I > 0`, `𝓑 > σ`, `𝓑 > 0`, `γ > 0`, `ω > 0` and `κ ≠ 0`, where `Ḃ` is the rate of
-- `𝓑` and `L = log I - log Î`.
theorem epgStorage_identity {I R B Bdot : ℝ} (hI : 0 < I) (hB : 0 < B) (hBσ : P.σ < B)
    (hγ : 0 < P.γ) (hω : 0 < P.ω) (hκ : P.κ ≠ 0) :
    let u := B * I
    let u' := Bdot * I + B * ((B * (1 - I - R) - P.σ) * I)
    let a := P.η * (B - P.σ)
    let a' := P.η * Bdot
    let v := B * R - (1 - P.η) * (B - P.σ)
    let v' := Bdot * R + B * (P.γ * I - P.ω * R) - (1 - P.η) * Bdot
    (u' - a' - (a' * Real.log (u / a) + a * ((u' * a - u * a') / a ^ 2 / (u / a)))) +
        1 / (2 * P.γ) * (2 * v * v') + P.υ ^ 2 / 2 * (2 * (B - P.βbar) * Bdot) =
      -(B * I - P.η * (B - P.σ)) ^ 2 -
        P.ω / P.γ * (B * R - (1 - P.η) * (B - P.σ)) ^ 2 -
        P.plannerRate I R B / P.κ * Bdot := by
  intro u u' a a' v v'
  have hη0 : 0 < P.η := div_pos hω (by linarith)
  have hBσ' : 0 < B - P.σ := by linarith
  have ha : 0 < a := mul_pos hη0 hBσ'
  have hu : 0 < u := mul_pos hB hI
  have hIhat : P.Ihat B = P.η * (B - P.σ) / B := by
    simp only [Parameters.Ihat]; field_simp
  have hRhat : P.Rhat B = (1 - P.η) * (B - P.σ) / B := by
    simp only [Parameters.Rhat]; field_simp
  have hlog : Real.log (u / a) = Real.log I - Real.log (P.Ihat B) := by
    rw [hIhat, Real.log_div hu.ne' ha.ne', Real.log_div ha.ne' hB.ne', Real.log_mul hB.ne' hI.ne']
    ring
  have hηrel : P.γ * P.η = P.ω * (1 - P.η) := by
    simp only [Parameters.η]; field_simp; ring
  simp only [Parameters.plannerRate]
  rw [hlog, hIhat, hRhat]
  simp only [u, u', a, a', v, v']
  have hωγ : P.ω + P.γ ≠ 0 := by linarith
  simp only [Parameters.η]
  field_simp
  ring

-- The derivative of `𝒮` along the closed loop (any set `s` of times, at a time with `I > 0`,
-- `𝓑 > 0` and `𝓑 > σ`, for `γ, ω > 0` and `κ ≠ 0`).
theorem hasDerivWithinAt_epgStorage {I R B : ℝ → ℝ} {Bdot : ℝ} {s : Set ℝ} {t : ℝ}
    (hI : HasDerivWithinAt I ((B t * (1 - I t - R t) - P.σ) * I t) s t)
    (hR : HasDerivWithinAt R (P.γ * I t - P.ω * R t) s t) (hB : HasDerivWithinAt B Bdot s t)
    (hIt : 0 < I t) (hBt : 0 < B t) (hBσ : P.σ < B t) (hγ : 0 < P.γ) (hω : 0 < P.ω)
    (hκ : P.κ ≠ 0) :
    HasDerivWithinAt (fun τ => P.epgStorage (I τ) (R τ) (B τ))
      (-(B t * I t - P.η * (B t - P.σ)) ^ 2 -
        P.ω / P.γ * (B t * R t - (1 - P.η) * (B t - P.σ)) ^ 2 -
        P.plannerRate (I t) (R t) (B t) / P.κ * Bdot) s t := by
  have hη0 : 0 < P.η := div_pos hω (by linarith)
  have hBσ' : 0 < B t - P.σ := by linarith
  have ha0 : 0 < P.η * (B t - P.σ) := mul_pos hη0 hBσ'
  have hu0 : 0 < B t * I t := mul_pos hBt hIt
  have hu := hB.mul hI
  have ha := (hB.sub_const P.σ).const_mul P.η
  have hlogd := (hu.div ha ha0.ne').log (div_pos hu0 ha0).ne'
  have hvol := (hu.sub ha).sub (ha.mul hlogd)
  have hv := (hB.mul hR).sub ((hB.sub_const P.σ).const_mul (1 - P.η))
  have hsq := (hv.pow 2).const_mul (1 / (2 * P.γ))
  have hw := ((hB.sub_const P.βbar).pow 2).const_mul (P.υ ^ 2 / 2)
  have htot := (hvol.add hsq).add hw
  unfold Parameters.epgStorage volterra
  refine htot.congr_deriv ?_
  have hIhat : P.Ihat (B t) = P.η * (B t - P.σ) / B t := by
    simp only [Parameters.Ihat]; field_simp
  have hRhat : P.Rhat (B t) = (1 - P.η) * (B t - P.σ) / B t := by
    simp only [Parameters.Rhat]; field_simp
  have hlog : Real.log (B t * I t / (P.η * (B t - P.σ))) = Real.log (I t) - Real.log (P.Ihat (B t))
      := by
    rw [hIhat, Real.log_div hu0.ne' ha0.ne', Real.log_div ha0.ne' hBt.ne',
      Real.log_mul hBt.ne' hIt.ne']
    ring
  simp only [Parameters.plannerRate, Pi.mul_apply, Pi.div_apply, Pi.sub_apply]
  rw [hlog, hIhat, hRhat]
  have hωγ : P.ω + P.γ ≠ 0 := by linarith
  have hBσ0 : B t - P.σ ≠ 0 := hBσ'.ne'
  simp only [Parameters.η] at ha0 ⊢
  norm_num
  field_simp
  ring

-- The derivative of `τ ↦ v ⬝ᵥ x τ` for a fixed vector `v`.
theorem hasDerivWithinAt_dotProduct {x : ℝ → Fin n → ℝ} {x' : Fin n → ℝ} {s : Set ℝ} {t : ℝ}
    (v : Fin n → ℝ) (hx : HasDerivWithinAt x x' s t) :
    HasDerivWithinAt (fun τ => v ⬝ᵥ x τ) (v ⬝ᵥ x') s t := by
  have hxi := hasDerivWithinAt_pi.1 hx
  have := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => (hxi i).const_mul (v i)
  simpa [dotProduct] using this

/-! ### Two comparison lemmas -/

-- A dissipation argument: if `W` is antitone and bounded below on `[t₀, ∞)`, `g ≥ 0` grows at
-- most linearly, and `W` drops at a fixed rate on every interval where `g ≥ ε`, then `g → 0`.
theorem tendsto_zero_of_dissipation {W g : ℝ → ℝ} {t₀ M m : ℝ}
    (hW : AntitoneOn W (Ici t₀)) (hWm : ∀ t, t₀ ≤ t → m ≤ W t)
    (hg0 : ∀ t, t₀ ≤ t → 0 ≤ g t)
    (hgM : ∀ s t, t₀ ≤ s → s ≤ t → g t - g s ≤ M * (t - s))
    (hdis : ∀ ε > 0, ∃ δ > 0, ∀ s t, t₀ ≤ s → s ≤ t → (∀ τ ∈ Icc s t, ε ≤ g τ) →
      W t ≤ W s - δ * (t - s)) :
    Tendsto g atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hcon
  push Not at hcon
  obtain ⟨δ, hδ, hdrop⟩ := hdis (ε / 2) (by linarith)
  set h : ℝ := ε / (2 * (|M| + 1)) with hh
  have hhpos : 0 < h := by positivity
  have hMh : |M| * h ≤ ε / 2 := by
    rw [hh]
    have : |M| * (ε / (2 * (|M| + 1))) = ε / 2 * (|M| / (|M| + 1)) := by field_simp
    rw [this]
    have : |M| / (|M| + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    nlinarith
  -- each late time with `g ≥ ε` ends an interval of length `h` on which `W` drops by `δ h`
  have hstep : ∀ T, t₀ ≤ T → ∃ T', T ≤ T' ∧ W T' ≤ W T - δ * h := by
    intro T hT
    obtain ⟨t, ht, hgt⟩ := hcon (T + h)
    rw [Real.dist_eq, sub_zero] at hgt
    have hgt' : ε ≤ g t := by
      have := hg0 t (by linarith)
      rwa [abs_of_nonneg this] at hgt
    have hint : ∀ τ ∈ Icc (t - h) t, ε / 2 ≤ g τ := by
      intro τ hτ
      have h1 := hgM τ t (by linarith [hτ.1]) hτ.2
      have h2 : M * (t - τ) ≤ |M| * h := by
        have : t - τ ≤ h := by linarith [hτ.1]
        calc M * (t - τ) ≤ |M| * (t - τ) := by
              gcongr; · linarith [hτ.2]
              · exact le_abs_self M
          _ ≤ |M| * h := by gcongr
      linarith
    have hd := hdrop (t - h) t (by linarith) (by linarith) hint
    have hmono : W (t - h) ≤ W T := hW (by simp only [mem_Ici]; linarith)
      (by simp only [mem_Ici]; linarith) (by linarith)
    refine ⟨t, by linarith, ?_⟩
    have : W t ≤ W (t - h) - δ * h := by
      have : t - (t - h) = h := by ring
      rw [this] at hd; exact hd
    linarith
  -- iterating, `W` would go below its lower bound
  have hiter : ∀ k : ℕ, ∃ T, t₀ ≤ T ∧ W T ≤ W t₀ - k * (δ * h) := by
    intro k
    induction k with
    | zero => exact ⟨t₀, le_rfl, by simp⟩
    | succ k ih =>
      obtain ⟨T, hT, hWT⟩ := ih
      obtain ⟨T', hTT', hWT'⟩ := hstep T hT
      exact ⟨T', hT.trans hTT', by push_cast; linarith⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((W t₀ - m) / (δ * h))
  obtain ⟨T, hT, hWT⟩ := hiter k
  have := hWm T hT
  have hk' : W t₀ - m < k * (δ * h) := by
    rwa [div_lt_iff₀ (by positivity)] at hk
  linarith

-- A barrier argument: if `f' ≤ -c < 0` whenever `f ≥ L` (at times after `t₀`), then
-- eventually `f ≤ L`.
theorem eventually_le_of_deriv_le {f f' : ℝ → ℝ} {t₀ L c : ℝ} (hc : 0 < c)
    (hf : ∀ t, t₀ < t → HasDerivAt f (f' t) t)
    (hneg : ∀ t, t₀ < t → L ≤ f t → f' t ≤ -c) :
    ∀ᶠ t in atTop, f t ≤ L := by
  have hcont : ∀ a b, t₀ < a → ContinuousOn f (Icc a b) := fun a b ha τ hτ =>
    (hf τ (by linarith [hτ.1])).continuousAt.continuousWithinAt
  -- some time after `t₀` has `f < L`
  obtain ⟨t₁, ht₁, hft₁⟩ : ∃ t₁, t₀ < t₁ ∧ f t₁ < L := by
    by_contra hcon
    push Not at hcon
    set a := t₀ + 1
    have ha : t₀ < a := by linarith
    obtain ⟨b, hb⟩ := exists_gt (a + (f a - L + 1) / c)
    have hab : a ≤ b := by
      have : 0 ≤ (f a - L + 1) / c := div_nonneg (by linarith [hcon a ha]) hc.le
      linarith
    have := image_le_of_deriv_right_le_deriv_boundary (hcont a b ha)
      (fun τ hτ => (hf τ (by linarith [hτ.1])).hasDerivWithinAt)
      (B := fun τ => f a - c * (τ - a)) (B' := fun _ => -c) (by simp)
      (by fun_prop) (fun τ _ => by
        simpa using ((hasDerivAt_id τ).sub_const a).const_mul c |>.const_sub (f a) |>.hasDerivWithinAt)
      (fun τ hτ => hneg τ (by linarith [hτ.1]) (hcon τ (by linarith [hτ.1])))
      ⟨hab, le_rfl⟩
    have hfb := hcon b (by linarith)
    have : c * (b - a) > f a - L + 1 - 1 + 1 - 1 := by
      have := (div_lt_iff₀ hc).1 (show (f a - L + 1) / c < b - a by linarith)
      linarith
    nlinarith
  refine eventually_atTop.2 ⟨t₁, fun t ht => ?_⟩
  exact image_le_of_deriv_right_lt_deriv_boundary' (hcont t₁ t ht₁)
    (fun τ hτ => (hf τ (by linarith [hτ.1])).hasDerivWithinAt) (B := fun _ => L) (B' := fun _ => 0)
    hft₁.le continuousOn_const (fun τ _ => hasDerivWithinAt_const τ _ L)
    (fun τ hτ hfτ => by linarith [hneg τ (by linarith [hτ.1]) hfτ.ge]) ⟨ht, le_rfl⟩

-- The mirror image: if `f' ≥ c > 0` whenever `f ≤ L`, then eventually `L ≤ f`.
theorem eventually_ge_of_deriv_ge {f f' : ℝ → ℝ} {t₀ L c : ℝ} (hc : 0 < c)
    (hf : ∀ t, t₀ < t → HasDerivAt f (f' t) t)
    (hpos : ∀ t, t₀ < t → f t ≤ L → c ≤ f' t) :
    ∀ᶠ t in atTop, L ≤ f t := by
  have := eventually_le_of_deriv_le (f := fun t => -f t) (f' := fun t => -f' t) (L := -L) hc
    (fun t ht => (hf t ht).neg) (fun t ht hft => by linarith [hpos t ht (by linarith)])
  filter_upwards [this] with t ht
  linarith

-- A point of the open simplex where `v ⬝ᵥ z` exceeds a value below some entry of `v`.
theorem exists_mem_simplexInterior_lt_dotProduct [NeZero n] (v : Fin n → ℝ) {b : ℝ} {j : Fin n}
    (hb : b < v j) : ∃ z ∈ simplexInterior (Fin n), b < v ⬝ᵥ z := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  set m : ℝ := (∑ i, v i) / n
  set s : ℝ := min (1 / 2) ((v j - b) / (2 * (|v j| + |m| + 1))) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hs1 : s ≤ 1 / 2 := min_le_left _ _
  have hs2 : s ≤ (v j - b) / (2 * (|v j| + |m| + 1)) := min_le_right _ _
  set z : Fin n → ℝ := fun i => (1 - s) * (if i = j then 1 else 0) + s / n with hz
  refine ⟨z, ⟨fun i => ?_, ?_⟩, ?_⟩
  · simp only [hz]
    have : 0 ≤ (1 - s) * (if i = j then (1 : ℝ) else 0) := by
      apply mul_nonneg (by linarith); split_ifs <;> norm_num
    have : 0 < s / n := div_pos hs0 hn
    linarith
  · simp only [hz, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · have hdot : v ⬝ᵥ z = (1 - s) * v j + s * m := by
      simp only [hz, dotProduct, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, m]
      rw [← Finset.sum_mul]
      ring_nf
    rw [hdot]
    have h1 : s * (|v j| + |m| + 1) ≤ (v j - b) / 2 := by
      calc s * (|v j| + |m| + 1) ≤ (v j - b) / (2 * (|v j| + |m| + 1)) * (|v j| + |m| + 1) := by
            gcongr
        _ = (v j - b) / 2 := by field_simp
    have h2 : -(s * (|v j| + |m|)) ≤ s * (m - v j) := by
      have := abs_sub_le m 0 (v j)
      have h3 : |m - v j| ≤ |v j| + |m| := by
        rw [abs_sub_comm]; exact (abs_sub _ _)
      have := neg_abs_le (m - v j)
      nlinarith
    nlinarith

/-! ### Standing hypotheses and invariants -/

section Convergence

variable [NeZero n] {Q : (Fin n → ℝ) → ℝ} {I R q : ℝ → ℝ} {x : ℝ → Fin n → ℝ} {Bmin : ℝ}

-- The standing hypotheses of the convergence theorem.
structure Standing (P : Parameters n) (Q : (Fin n → ℝ) → ℝ) (I R q : ℝ → ℝ)
    (x : ℝ → Fin n → ℝ) (Bmin : ℝ) : Prop where
  hQ : IsAdmissiblePerturbation Q
  hβ : ∀ i, 0 < P.β i
  hγ : 0 < P.γ
  hω : 0 < P.ω
  hκ : 0 < P.κ
  hυ : 0 < P.υ
  hlo : ∃ i, P.β i < P.βbar
  hhi : ∃ j, P.βbar < P.β j
  hσB : P.σ < Bmin
  sol : IsSolution P Q I R q x
  hI0 : 0 < I 0
  hx0 : (∀ i, 0 ≤ x 0 i) ∧ ∑ i, x 0 i = 1
  hB : ∀ t, 0 ≤ t → Bmin ≤ P.β ⬝ᵥ x t

namespace Standing

variable (h : Standing P Q I R q x Bmin)
include h

theorem hη : 0 < P.η := div_pos h.hω (by linarith [h.hω, h.hγ])

theorem hη1 : P.η < 1 := by
  rw [Parameters.η, div_lt_one (by linarith [h.hω, h.hγ])]; linarith [h.hγ]

theorem x_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt x (choice Q (q t • P.β + P.payoffBase) - x t) (Ici 0) t := by
  rw [← choice_payoff h.hQ]; exact h.sol.population t ht

theorem continuousOn_I : ContinuousOn I (Ici 0) :=
  fun t ht => (h.sol.infected t ht).continuousWithinAt

theorem continuousOn_R : ContinuousOn R (Ici 0) :=
  fun t ht => (h.sol.recovered t ht).continuousWithinAt

theorem continuousOn_q : ContinuousOn q (Ici 0) :=
  fun t ht => (h.sol.planner t ht).continuousWithinAt

theorem continuousOn_x : ContinuousOn x (Ici 0) :=
  fun t ht => (h.sol.population t ht).continuousWithinAt

theorem continuousOn_B : ContinuousOn (fun t => P.β ⬝ᵥ x t) (Ici 0) :=
  fun _ ht => (hasDerivWithinAt_dotProduct P.β (h.x_deriv ht)).continuousWithinAt

-- Coordinates of `x` sum to one.
theorem sum_x {t : ℝ} (ht : 0 ≤ t) : ∑ i, x t i = 1 := by
  set f : ℝ → ℝ := fun τ => Real.exp τ * (∑ i, x τ i - 1) with hf
  have hderiv : ∀ τ ∈ Ico 0 t, HasDerivWithinAt f 0 (Ici τ) τ := by
    intro τ hτ
    have hx := (h.x_deriv hτ.1).mono (Ici_subset_Ici.2 hτ.1)
    have hs := hasDerivWithinAt_dotProduct (fun _ => (1 : ℝ)) hx
    have := (Real.hasDerivAt_exp τ).hasDerivWithinAt.mul (hs.sub_const 1)
    convert this using 1
    · ext σ; simp [f, dotProduct]
    · have hy := (choice_spec h.hQ (q τ • P.β + P.payoffBase)).1.2
      simp only [dotProduct, one_mul, Finset.sum_sub_distrib, Pi.sub_apply] at hy ⊢
      rw [hy]; ring
  have hcont : ContinuousOn f (Icc 0 t) := by
    refine (Real.continuous_exp.continuousOn).mul ?_
    refine ContinuousOn.sub ?_ continuousOn_const
    exact continuousOn_finsetSum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn (h.continuousOn_x.mono Icc_subset_Ici_self))
  have := constant_of_has_deriv_right_zero hcont hderiv t ⟨ht, le_rfl⟩
  simp only [f, h.hx0.2, sub_self, mul_zero] at this
  have he := Real.exp_pos t
  have : ∑ i, x t i - 1 = 0 := by
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 he.ne'
    · exact h1
  linarith

-- Coordinates of `x` are positive at positive times.
theorem x_pos {t : ℝ} (ht : 0 < t) (i : Fin n) : 0 < x t i := by
  set f : ℝ → ℝ := fun τ => Real.exp τ * x τ i with hf
  have hderiv : ∀ τ ∈ interior (Icc 0 t), HasDerivWithinAt f
      (Real.exp τ * choice Q (q τ • P.β + P.payoffBase) i) (interior (Icc 0 t)) τ := by
    intro τ hτ
    rw [interior_Icc] at hτ ⊢
    have hxa := (h.x_deriv hτ.1.le).hasDerivAt (Ici_mem_nhds hτ.1)
    have := (Real.hasDerivAt_exp τ).mul (hasDerivAt_pi.1 hxa i)
    refine this.hasDerivWithinAt.congr_deriv ?_
    simp only [Pi.sub_apply]; ring
  have hcont : ContinuousOn f (Icc 0 t) := by
    refine (Real.continuous_exp.continuousOn).mul ?_
    exact (continuous_apply i).comp_continuousOn (h.continuousOn_x.mono Icc_subset_Ici_self)
  have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 t) hcont hderiv
    fun τ _ => mul_pos (Real.exp_pos τ) ((choice_spec h.hQ _).1.1 i)
  have := hmono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht
  simp only [f, Real.exp_zero, one_mul] at this
  have h0 := h.hx0.1 i
  by_contra hneg
  push Not at hneg
  have : Real.exp t * x t i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le hneg
  linarith

theorem x_nonneg {t : ℝ} (ht : 0 ≤ t) (i : Fin n) : 0 ≤ x t i := by
  rcases ht.eq_or_lt with h0 | h0
  · subst h0; exact h.hx0.1 i
  · exact (h.x_pos h0 i).le

theorem x_mem {t : ℝ} (ht : 0 < t) : x t ∈ simplexInterior (Fin n) :=
  ⟨h.x_pos ht, h.sum_x ht.le⟩

theorem x_le_one {t : ℝ} (ht : 0 ≤ t) (i : Fin n) : x t i ≤ 1 := by
  rw [← h.sum_x ht]
  exact Finset.single_le_sum (fun j _ => h.x_nonneg ht j) (Finset.mem_univ i)

-- The mean transmission rate is positive and bounded.
theorem B_pos {t : ℝ} (ht : 0 ≤ t) : 0 < P.β ⬝ᵥ x t := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < x t i := by
    by_contra hcon
    push Not at hcon
    have : ∑ i, x t i ≤ 0 := Finset.sum_nonpos fun i _ => hcon i
    linarith [h.sum_x ht]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (h.hβ j).le (h.x_nonneg ht j))
    ⟨i, Finset.mem_univ i, mul_pos (h.hβ i) hi⟩

theorem B_le {t : ℝ} (ht : 0 ≤ t) : P.β ⬝ᵥ x t ≤ ∑ i, P.β i := by
  refine Finset.sum_le_sum fun i _ => ?_
  have := h.x_le_one ht i
  nlinarith [h.hβ i, h.x_nonneg ht i]

theorem B_gt {t : ℝ} (ht : 0 ≤ t) : P.σ < P.β ⬝ᵥ x t := h.hσB.trans_le (h.hB t ht)

-- The infectious fraction stays positive.
theorem I_pos {t : ℝ} (ht : 0 ≤ t) : 0 < I t := by
  have hcB := h.continuousOn_B
  have hne : ∀ τ, 0 ≤ τ → I τ ≠ 0 := by
    intro τ hτ hzero
    rcases hτ.eq_or_lt with h0 | h0
    · subst h0; exact h.hI0.ne' hzero
    have hall := MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul (I := Ioi 0) isPreconnected_Ioi
      (g := fun τ => P.β ⬝ᵥ x τ * (1 - I τ - R τ) - P.σ) (d := I)
      (((hcB.mono Ioi_subset_Ici_self).mul ((continuousOn_const.sub
        (h.continuousOn_I.mono Ioi_subset_Ici_self)).sub
        (h.continuousOn_R.mono Ioi_subset_Ici_self))).sub continuousOn_const)
      (fun s hs => (h.sol.infected s (le_of_lt hs)).hasDerivAt (Ici_mem_nhds hs)) h0 hzero
    -- then `I 0 = 0` by right continuity
    have hc : ContinuousWithinAt I (Ioi 0) 0 :=
      (h.continuousOn_I 0 self_mem_Ici).mono Ioi_subset_Ici_self
    have hlim : Tendsto I (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs => (hall s hs).symm)
    have := tendsto_nhds_unique hc.tendsto hlim
    exact h.hI0.ne' this
  by_contra hneg
  push Not at hneg
  have hcont : ContinuousOn I (Icc 0 t) := h.continuousOn_I.mono Icc_subset_Ici_self
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht hcont ⟨hneg, h.hI0.le⟩
  exact hne s hs.1 hs0

theorem B_ge {t : ℝ} (ht : 0 ≤ t) : Finset.univ.inf' Finset.univ_nonempty P.β ≤ P.β ⬝ᵥ x t := by
  calc Finset.univ.inf' Finset.univ_nonempty P.β
      = ∑ i, Finset.univ.inf' Finset.univ_nonempty P.β * x t i := by
        rw [← Finset.mul_sum, h.sum_x ht, mul_one]
    _ ≤ ∑ i, P.β i * x t i := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (h.x_nonneg ht i)

theorem βlow_pos : 0 < Finset.univ.inf' Finset.univ_nonempty P.β := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty P.β
  rw [hi]; exact h.hβ i

-- The derivative of the Lyapunov function `W = 𝒮(x, p̃) / κ + 𝒮_EPG(I, R, 𝓑)` at positive times,
-- with `p̃ = q β⃗ + p₀`.
theorem hasDerivAt_W {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ => P.κ⁻¹ * storage Q (x τ) (q τ • P.β + P.payoffBase) +
        P.epgStorage (I τ) (R τ) (P.β ⬝ᵥ x τ))
      (-(P.κ⁻¹ * ((choice Q (q t • P.β + P.payoffBase) - x t) ⬝ᵥ (q t • P.β + P.payoffBase) -
          fderiv ℝ Q (x t) (choice Q (q t • P.β + P.payoffBase) - x t)) +
        (P.β ⬝ᵥ x t * I t - P.η * (P.β ⬝ᵥ x t - P.σ)) ^ 2 +
        P.ω / P.γ * (P.β ⬝ᵥ x t * R t - (1 - P.η) * (P.β ⬝ᵥ x t - P.σ)) ^ 2)) t := by
  have hx := h.x_deriv ht.le
  have hq := h.sol.planner t ht.le
  have hp := (hq.smul_const P.β).add_const P.payoffBase
  have hS := hasDerivWithinAt_storage h.hQ hx hp (h.x_mem ht)
  have hBd := hasDerivWithinAt_dotProduct P.β hx
  have hE := hasDerivWithinAt_epgStorage (P := P) (B := fun τ => P.β ⬝ᵥ x τ)
    (h.sol.infected t ht.le) (h.sol.recovered t ht.le) hBd (h.I_pos ht.le) (h.B_pos ht.le)
    (h.B_gt ht.le) h.hγ h.hω h.hκ.ne'
  have htot := ((hS.const_mul P.κ⁻¹).add hE).hasDerivAt (Ici_mem_nhds ht)
  refine htot.congr_deriv ?_
  simp only [dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm P.β (choice Q (q t • P.β + P.payoffBase) - x t)]
  have hκ := h.hκ.ne'
  field_simp
  ring

-- The equilibrium planner state: `q ↦ β⃗ ⬝ᵥ C(q β⃗ + p₀)` is strictly increasing and takes the
-- value `β̄`.
theorem exists_qbar :
    StrictMono (fun q' : ℝ => P.β ⬝ᵥ choice Q (q' • P.β + P.payoffBase)) ∧
      ∃ qbar : ℝ, P.β ⬝ᵥ choice Q (qbar • P.β + P.payoffBase) = P.βbar := by
  obtain ⟨i, hi⟩ := h.hlo
  obtain ⟨j, hj⟩ := h.hhi
  have hmono := strictMono_dotProduct_choice h.hQ ⟨i, j, by linarith⟩ P.payoffBase
  refine ⟨hmono, ?_⟩
  set φ : ℝ → ℝ := fun q' => P.β ⬝ᵥ choice Q (q' • P.β + P.payoffBase) with hφ
  have hφc : Continuous φ :=
    continuous_const.dotProduct ((continuous_choice h.hQ).comp
      (show Continuous fun q' : ℝ => q' • P.β + P.payoffBase by fun_prop))
  obtain ⟨zp, hzp, hzpb⟩ := exists_mem_simplexInterior_lt_dotProduct P.β hj
  obtain ⟨zm, hzm, hzmb⟩ := exists_mem_simplexInterior_lt_dotProduct (-P.β) (j := i)
    (b := -P.βbar) (by simp only [Pi.neg_apply]; linarith)
  rw [neg_dotProduct] at hzmb
  obtain ⟨Kp, hKp, -⟩ := dotProduct_choice_bounds h.hQ P.β P.payoffBase hzp
  obtain ⟨Km, -, hKm⟩ := dotProduct_choice_bounds h.hQ P.β P.payoffBase hzm
  set dp := P.β ⬝ᵥ zp - P.βbar with hdp_def
  set dm := P.βbar - P.β ⬝ᵥ zm with hdm_def
  have hdp : 0 < dp := by simp only [dp]; linarith
  have hdm : 0 < dm := by simp only [dm]; linarith
  set qp : ℝ := 2 * |Kp| / dp + 1
  set qm : ℝ := -(2 * |Km| / dm + 1)
  have hqp : 0 < qp := by positivity
  have hqm : qm < 0 := by
    have : 0 ≤ 2 * |Km| / dm := by positivity
    simp only [qm]; linarith
  have hφp : P.βbar < φ qp := by
    have h1 := hKp qp hqp
    have h2 : Kp / qp < dp := by
      rw [div_lt_iff₀ hqp]
      have : dp * qp = 2 * |Kp| + dp := by simp only [qp]; field_simp
      rw [this]; linarith [le_abs_self Kp, abs_nonneg Kp]
    simp only [φ]; linarith
  have hφm : φ qm < P.βbar := by
    have h1 := hKm qm hqm
    have h2 : Km / |qm| < dm := by
      have habs : |qm| = 2 * |Km| / dm + 1 := by
        rw [abs_of_neg hqm]; simp only [qm]; ring
      rw [habs, div_lt_iff₀ (by positivity)]
      have : dm * (2 * |Km| / dm + 1) = 2 * |Km| + dm := by field_simp
      rw [this]; linarith [le_abs_self Km, abs_nonneg Km]
    simp only [φ]; linarith
  have hle : qm ≤ qp := by linarith
  obtain ⟨qbar, -, hq⟩ := intermediate_value_Icc hle hφc.continuousOn ⟨hφm.le, hφp.le⟩
  exact ⟨qbar, hq⟩

end Standing

end Convergence

end Domains.Biology.Epidemiology.EpidemicPopulationGamePBR
