/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.ScalarDelayCharacteristic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global stability of SIR and SEIR models with concave nonlinear incidence

Korobeinikov and Maini (2005, Section 4) consider the normalized SIR and SEIR models with
incidence `h(S) g(I)`, birth and death rate `μ > 0`, recovery rate `δ ≥ 0` and latency rate
`θ > 0`:

  SIR (4.1):  `S' = μ - h(S) g(I) - μ S`,  `I' = h(S) g(I) - (δ + μ) I`;
  SEIR (4.2): `S' = μ - h(S) g(I) - μ S`,  `E' = h(S) g(I) - (θ + μ) E`,
              `I' = θ E - (δ + μ) I`

(`sirField`, `seirField`), under the adapted incidence hypotheses `Incidence`, with basic
reproduction numbers `R₀ = h(1) g'(0) / (B (δ + μ))`, `B = 1` for SIR and `B = (θ + μ) / θ` for
SEIR (`sirR0`, `seirR0`, `slopeAtZero`), and global stability of an equilibrium within the closed
nonnegative orthant (`GloballyStable`). Proved here, under these hypotheses, is the source's
Theorem 4.1(ii) for the SIR model: if `R₀ ≤ 1`, the disease-free equilibrium `(1, 0)` is the only
equilibrium in the closed nonnegative quadrant, and it is Lyapunov stable for and attracts every
solution in that quadrant (`sir_diseaseFree_globallyStable`). The endemic case and both cases of
the SEIR model are stated in
`WantedExt.Biology.Epidemiology.NonlinearIncidenceGlobalStabilityWanted`.

## Main definitions

* `Incidence`: the adapted incidence hypotheses on `h` and `g`.
* `slopeAtZero`: the right slope `g'(0)`.
* `sirField`, `seirField`: the vector fields of the two models.
* `sirR0`, `seirR0`: their basic reproduction numbers.
* `GloballyStable`: Lyapunov stability for, and attraction of, the solutions in a state space.

## Main results

* `sir_diseaseFree_globallyStable`: **Korobeinikov–Maini theorem, disease-free case, SIR**.

## Implementation notes

Write `Φ(S) = ∫₁ˢ (1 - h(1) / h(σ)) dσ` (`lyapunovIntegral h 1`) for `S > 0`: it vanishes at `1`,
decreases strictly on `(0, 1]` and increases strictly on `[1, ∞)`, since its derivative
`1 - h(1) / h(S)` has the sign of `S - 1` (`hasDerivAt_lyapunovIntegral`,
`lyapunovIntegral_strictAntiOn`, `lyapunovIntegral_strictMonoOn`). Up to a constant,
`V(S, I) = Φ(S) + I` is the Lyapunov function `U` of the source. Along the field, at `S > 0` and
`I ≥ 0`, its derivative is `μ (1 - S) (1 - h(1) / h(S)) + h(1) g(I) - (δ + μ) I`, and concavity
gives `g(I) ≤ g'(0) I` (`Incidence.g_le_slopeAtZero_mul`, from Mathlib's
`ConcaveOn.slope_le_derivWithin`), so `R₀ ≤ 1` bounds it by
`-μ (S - 1) (1 - h(1) / h(S)) ≤ 0` (`sir_lyapunov_deriv_le`).

Along a solution in the closed quadrant the susceptible fraction is positive at every time `t > 0`,
since `S' = μ > 0` wherever `S = 0` (`sir_fst_pos`, from `pos_of_nonneg_of_hasDerivAt`, Fermat's
theorem at a minimum). So `V` is defined and nonincreasing from any time `t₀ > 0` on, and from
`t₀ = 0` when `S(0) > 0` (`sir_lyapunov_antitoneOn`). Lyapunov stability follows from the
behaviour of `Φ` near `1` (`sir_lyapunovStable`). For attraction, with `S(0) > 0`, the solution is
bounded and `S'` with it, and the dissipation `μ (S - 1) (1 - h(1) / h(S))` is bounded below by a
positive constant while `|S - 1| ≥ ε`, so
`MathlibExt.Analysis.ODE.BarrierDissipation.tendsto_zero_of_dissipation` gives `S → 1`; then `V`
converges to some `L ≥ 0` and `I → L`, and `L > 0` would make `S'` tend to `-h(1) g(L) < 0`, so
`L = 0` (`sir_tendsto_of_fst_pos`, following `Domains.Biology.Ecology.RosenzweigMacArthur`). Any
other solution is treated from time `1` on, where `S > 0` (`sir_tendsto`). The equilibrium is unique
because at an equilibrium with `I > 0`, `S < 1` and
`(δ + μ) I = h(S) g(I) < h(1) g'(0) I ≤ (δ + μ) I` (`sir_eq_of_field_eq_zero`).

`lyapunovIntegral` is an undocumented part of the model, and the lemmas on it take any function
`φ` continuous, positive and strictly increasing on `(0, ∞)`, so that they apply to `h` and to `g`.
Supporting public lemmas: `Incidence.h_pos`, `Incidence.g_pos`, `Incidence.h_nonneg`,
`Incidence.g_nonneg`, `Incidence.h_le`, `Incidence.g_le`, `Incidence.continuousAt_h`,
`Incidence.continuousAt_g`, `Incidence.continuousOn_h_Ioi`, `Incidence.strictMonoOn_h_Ioi`,
`Incidence.g_le_slopeAtZero_mul`, `lyapunovIntegral_self`, `hasDerivAt_lyapunovIntegral`,
`lyapunovIntegral_strictMonoOn`, `lyapunovIntegral_strictAntiOn`, `lyapunovIntegral_nonneg`,
`pos_of_nonneg_of_hasDerivAt`, `sir_eq_of_field_eq_zero`, `sir_lyapunov_deriv_le`,
`sir_dissipation_nonneg`, `sir_hasDerivWithinAt_fst`, `sir_hasDerivWithinAt_snd`, `sir_fst_pos`,
`sir_hasDerivWithinAt_lyapunov`, `sir_lyapunov_antitoneOn`, `sir_lyapunovStable`,
`sir_tendsto_of_fst_pos` and `sir_tendsto`.

## References

* A. Korobeinikov and P. K. Maini, "Non-linear incidence and stability of infectious disease
  models", Math. Med. Biol. 22 (2005) 113–128, conditions (2.1)–(2.4), Eqs. (3.5), (3.7),
  (4.1)–(4.5) and Theorem 4.1.
-/

@[expose] public section

open Set Filter Topology

namespace Domains.Biology.Epidemiology.NonlinearIncidenceGlobalStability

/-- **Adapted incidence hypotheses.** An adaptation of conditions (2.1)–(2.3), not those
conditions: `h` and `g` are `C¹` on `[0, ∞)`, vanish at `0` and are strictly increasing on
`[0, ∞)`, and `g` is concave on `[0, ∞)`. For the incidence `h(S) g(I)` the source asks for
positive partial derivatives when `S, I > 0` and for `∂²(h(S) g(I))/∂I² ≤ 0`. Neither set of
conditions implies the other. The hypotheses here relax those interior conditions, since a
strictly increasing `C¹` function `h` may have a zero derivative at an interior point and
concavity of `g` needs no second derivative. They add regularity at the boundary: `h` and `g` are
`C¹` up to `0`, so the right slope `g'(0)` in `R₀` is a real number, whereas (2.1)–(2.3) allow
`g(I) = √I`, whose slope at `0` is infinite (the source keeps a finite slope at `0` as the
separate assumption (2.4)). The hypotheses still give what the proof of Theorem 4.1 uses: `h` and
`g` are positive on `(0, ∞)`, so the Lyapunov functions are defined; `h(S) - h(S*)` has the sign
of `S - S*`; `g(I) / I` is nonincreasing on `(0, ∞)`, which gives (4.5) and `g(I) ≤ g'(0) I`;
the partial derivatives `∂V/∂S = 1 - h(S*) / h(S)` and `∂V/∂I = B (1 - g(I*) / g(I))` of the
Lyapunov function (4.4) increase strictly, so `Q*` is its only extremum; and the equilibrium
equations (4.3) have exactly one solution with `I* > 0` when `R₀ > 1` and none when `R₀ ≤ 1`.

Source: Korobeinikov and Maini (2005), conditions (2.1)–(2.4), Eqs. (4.3)–(4.5) and Theorem 4.1. -/
structure Incidence (h g : ℝ → ℝ) : Prop where
  contDiffOn_h : ContDiffOn ℝ 1 h (Set.Ici 0)
  contDiffOn_g : ContDiffOn ℝ 1 g (Set.Ici 0)
  h_zero : h 0 = 0
  g_zero : g 0 = 0
  strictMonoOn_h : StrictMonoOn h (Set.Ici 0)
  strictMonoOn_g : StrictMonoOn g (Set.Ici 0)
  concaveOn_g : ConcaveOn ℝ (Set.Ici 0) g

/-- **Right slope at `0`.** The right derivative `g'(0)` of `g` at `0`: the derivative of `g` at
`0` within `[0, ∞)`, read as `0` when it does not exist.

The source's version: the derivative `∂g(0)/∂I` of `g` at `0`, as in its proof of
Theorem 4.1(ii).

Source: Korobeinikov and Maini (2005), proof of Theorem 4.1(ii), and condition (2.4), which asks
that `∂f/∂I` be positive and finite. -/
noncomputable def slopeAtZero (g : ℝ → ℝ) : ℝ :=
  derivWithin g (Set.Ici 0) 0

/-- **SEIR vector field.** The vector field
`(μ - h(S) g(I) - μ S, h(S) g(I) - (θ + μ) E, θ E - (δ + μ) I)` of system (4.2) at `(S, E, I)`,
for all real `S`, `E` and `I`.

The source's version: system (4.2) for the fractions `S, E, I ≥ 0` of a population of size `1`.

Source: Korobeinikov and Maini (2005), Section 4, Eq. (4.2). -/
noncomputable def seirField (h g : ℝ → ℝ) (μ δ θ : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (μ - h x.1 * g x.2.2 - μ * x.1, h x.1 * g x.2.2 - (θ + μ) * x.2.1,
    θ * x.2.1 - (δ + μ) * x.2.2)

/-- **SIR vector field.** The vector field `(μ - h(S) g(I) - μ S, h(S) g(I) - (δ + μ) I)` of
system (4.1) at `(S, I)`, for all real `S` and `I`.

The source's version: system (4.1) for the fractions `S, I ≥ 0` of a population of size `1`.

Source: Korobeinikov and Maini (2005), Section 4, Eq. (4.1). -/
noncomputable def sirField (h g : ℝ → ℝ) (μ δ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (μ - h x.1 * g x.2 - μ * x.1, h x.1 * g x.2 - (δ + μ) * x.2)

/-- **Basic reproduction number of the SEIR model.** `R₀ = h(1) g'(0) / (B (δ + μ))` with
`B = (θ + μ) / θ`, where `g'(0)` is `slopeAtZero g` and a quotient by `0` is read as `0`.

The source's version: `R₀ = θ ∂f(S₀, I₀, N)/∂I / ((θ + μ) (δ + μ))` (3.7), which for the
incidence `f = h(S) g(I)` at the infection-free state `S₀ = N = 1`, `I₀ = 0` is
`h(1) g'(0) / (B (δ + μ))`.

Source: Korobeinikov and Maini (2005), Eq. (3.7) and Section 4 (`B = (θ + μ) / θ`). -/
noncomputable def seirR0 (h g : ℝ → ℝ) (μ δ θ : ℝ) : ℝ :=
  h 1 * slopeAtZero g / ((θ + μ) / θ * (δ + μ))

/-- **Basic reproduction number of the SIR model.** `R₀ = h(1) g'(0) / (δ + μ)`, where `g'(0)` is
`slopeAtZero g` and a quotient by `0` is read as `0`.

The source's version: `R₀ = ∂f(S₀, I₀, N)/∂I / (δ + μ)` (3.5), which for the incidence
`f = h(S) g(I)` at the infection-free state `S₀ = N = 1`, `I₀ = 0` is `h(1) g'(0) / (δ + μ)`.

Source: Korobeinikov and Maini (2005), Eq. (3.5) and Section 4 (`B = 1`). -/
noncomputable def sirR0 (h g : ℝ → ℝ) (μ δ : ℝ) : ℝ :=
  h 1 * slopeAtZero g / (δ + μ)

/-- **Global stability within a state space.** Stability of `e` within the state space `D` of the
model: `e` is Lyapunov stable for the solutions of `x' = F x` on `[0, ∞)`
(`IsIntegralCurveOn x (fun _ => F) (Set.Ici 0)`, with the derivative at `0` taken within
`[0, ∞)`) that stay in `D`, and attracts every such solution that starts in `A`. (The incidence
functions are only constrained on `[0, ∞)`, so the models live on the nonnegative orthant; it is
forward invariant for every solution of a locally Lipschitz extension of the vector field.)

The source's version: global asymptotic stability of an equilibrium in the nonnegative orthant.

Source: Korobeinikov and Maini (2005), Theorem 4.1. -/
def GloballyStable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (F : V → V)
    (D A : Set V) (e : V) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → V, IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) →
      (∀ t, 0 ≤ t → x t ∈ D) → dist (x 0) e < δ → ∀ t, 0 ≤ t → dist (x t) e < ε) ∧
    ∀ x : ℝ → V, IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) → (∀ t, 0 ≤ t → x t ∈ D) →
      x 0 ∈ A → Tendsto x atTop (𝓝 e)

/-! ### Consequences of the incidence hypotheses -/

namespace Incidence

variable {h g : ℝ → ℝ}

theorem h_pos (hinc : Incidence h g) {S : ℝ} (hS : 0 < S) : 0 < h S := by
  simpa [hinc.h_zero] using hinc.strictMonoOn_h (mem_Ici.2 le_rfl) (mem_Ici.2 hS.le) hS

theorem g_pos (hinc : Incidence h g) {I : ℝ} (hI : 0 < I) : 0 < g I := by
  simpa [hinc.g_zero] using hinc.strictMonoOn_g (mem_Ici.2 le_rfl) (mem_Ici.2 hI.le) hI

theorem h_nonneg (hinc : Incidence h g) {S : ℝ} (hS : 0 ≤ S) : 0 ≤ h S := by
  rcases hS.eq_or_lt with rfl | hS
  · rw [hinc.h_zero]
  · exact (hinc.h_pos hS).le

theorem g_nonneg (hinc : Incidence h g) {I : ℝ} (hI : 0 ≤ I) : 0 ≤ g I := by
  rcases hI.eq_or_lt with rfl | hI
  · rw [hinc.g_zero]
  · exact (hinc.g_pos hI).le

theorem h_le (hinc : Incidence h g) {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) : h S ≤ h T :=
  hinc.strictMonoOn_h.monotoneOn (mem_Ici.2 hS) (mem_Ici.2 (hS.trans hST)) hST

theorem g_le (hinc : Incidence h g) {I J : ℝ} (hI : 0 ≤ I) (hIJ : I ≤ J) : g I ≤ g J :=
  hinc.strictMonoOn_g.monotoneOn (mem_Ici.2 hI) (mem_Ici.2 (hI.trans hIJ)) hIJ

theorem continuousAt_h (hinc : Incidence h g) {S : ℝ} (hS : 0 < S) : ContinuousAt h S :=
  hinc.contDiffOn_h.continuousOn.continuousAt (Ici_mem_nhds hS)

theorem continuousAt_g (hinc : Incidence h g) {I : ℝ} (hI : 0 < I) : ContinuousAt g I :=
  hinc.contDiffOn_g.continuousOn.continuousAt (Ici_mem_nhds hI)

-- `h` is continuous on `(0, ∞)`.
theorem continuousOn_h_Ioi (hinc : Incidence h g) : ContinuousOn h (Ioi 0) :=
  hinc.contDiffOn_h.continuousOn.mono Ioi_subset_Ici_self

-- `h` is strictly increasing on `(0, ∞)`.
theorem strictMonoOn_h_Ioi (hinc : Incidence h g) : StrictMonoOn h (Ioi 0) :=
  hinc.strictMonoOn_h.mono Ioi_subset_Ici_self

-- Concavity and `g(0) = 0` give `g(I) ≤ g'(0) I` for every `I ≥ 0`.
theorem g_le_slopeAtZero_mul (hinc : Incidence h g) {I : ℝ} (hI : 0 ≤ I) :
    g I ≤ slopeAtZero g * I := by
  rcases hI.eq_or_lt with rfl | hI
  · rw [hinc.g_zero, mul_zero]
  · have hd : DifferentiableWithinAt ℝ g (Ici 0) 0 :=
      hinc.contDiffOn_g.differentiableOn one_ne_zero 0 (mem_Ici.2 le_rfl)
    have hs := hinc.concaveOn_g.slope_le_derivWithin (mem_Ici.2 le_rfl) (mem_Ici.2 hI.le) hI hd
    rw [slope_def_field, hinc.g_zero, sub_zero, sub_zero, div_le_iff₀ hI] at hs
    exact hs

end Incidence

/-! ### The integral term of the Lyapunov functions -/

-- `∫ₐˣ (1 - φ(a) / φ(σ)) dσ`, the integral term of the Lyapunov function (4.4) of Korobeinikov and
-- Maini, with base point `a`, so that it vanishes at `x = a`.
noncomputable def lyapunovIntegral (φ : ℝ → ℝ) (a x : ℝ) : ℝ :=
  ∫ σ in a..x, (1 - φ a / φ σ)

section LyapunovIntegral

variable {φ : ℝ → ℝ} {a : ℝ}

theorem lyapunovIntegral_self (φ : ℝ → ℝ) (a : ℝ) : lyapunovIntegral φ a a = 0 :=
  intervalIntegral.integral_same

-- For `φ` continuous and positive on `(0, ∞)` and `a, x > 0`, the derivative in `x` is
-- `1 - φ(a) / φ(x)`.
theorem hasDerivAt_lyapunovIntegral (hc : ContinuousOn φ (Ioi 0)) (hp : ∀ x, 0 < x → 0 < φ x)
    (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (lyapunovIntegral φ a) (1 - φ a / φ x) x := by
  have hcont : ContinuousOn (fun σ => 1 - φ a / φ σ) (Ioi 0) :=
    continuousOn_const.sub (continuousOn_const.div hc fun σ hσ => (hp σ hσ).ne')
  have hsub : uIcc a x ⊆ Ioi 0 := fun σ hσ => by
    rcases mem_uIcc.1 hσ with h | h
    · exact ha.trans_le h.1
    · exact hx.trans_le h.1
  unfold lyapunovIntegral
  exact intervalIntegral.integral_hasDerivAt_right ((hcont.mono hsub).intervalIntegrable)
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hcont.continuousAt (Ioi_mem_nhds hx))

-- For `φ` continuous, positive and strictly increasing on `(0, ∞)` and `a > 0`, the integral is
-- strictly increasing in `x` on `[a, ∞)`.
theorem lyapunovIntegral_strictMonoOn (hc : ContinuousOn φ (Ioi 0))
    (hp : ∀ x, 0 < x → 0 < φ x) (hm : StrictMonoOn φ (Ioi 0)) (ha : 0 < a) :
    StrictMonoOn (lyapunovIntegral φ a) (Ici a) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici a) (fun x hx => ?_) (fun x hx => ?_)
  · exact (hasDerivAt_lyapunovIntegral hc hp ha (ha.trans_le hx)).continuousAt.continuousWithinAt
  · rw [interior_Ici] at hx
    have hx0 : 0 < x := ha.trans hx
    rw [(hasDerivAt_lyapunovIntegral hc hp ha hx0).deriv]
    have : φ a / φ x < 1 := (div_lt_one (hp x hx0)).2 (hm ha hx0 hx)
    linarith

-- For `φ` as above, the integral is strictly decreasing in `x` on `(0, a]`.
theorem lyapunovIntegral_strictAntiOn (hc : ContinuousOn φ (Ioi 0))
    (hp : ∀ x, 0 < x → 0 < φ x) (hm : StrictMonoOn φ (Ioi 0)) (ha : 0 < a) :
    StrictAntiOn (lyapunovIntegral φ a) (Ioc 0 a) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 a) (fun x hx => ?_) (fun x hx => ?_)
  · exact (hasDerivAt_lyapunovIntegral hc hp ha hx.1).continuousAt.continuousWithinAt
  · rw [interior_Ioc] at hx
    rw [(hasDerivAt_lyapunovIntegral hc hp ha hx.1).deriv]
    have : 1 < φ a / φ x := (one_lt_div (hp x hx.1)).2 (hm hx.1 ha hx.2)
    linarith

-- For `φ` as above, the integral is nonnegative on `(0, ∞)`.
theorem lyapunovIntegral_nonneg (hc : ContinuousOn φ (Ioi 0)) (hp : ∀ x, 0 < x → 0 < φ x)
    (hm : StrictMonoOn φ (Ioi 0)) (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    0 ≤ lyapunovIntegral φ a x := by
  rcases le_total x a with hxa | hxa
  · have := (lyapunovIntegral_strictAntiOn hc hp hm ha).antitoneOn ⟨hx, hxa⟩ ⟨ha, le_rfl⟩ hxa
    rwa [lyapunovIntegral_self] at this
  · have := (lyapunovIntegral_strictMonoOn hc hp hm ha).monotoneOn (mem_Ici.2 le_rfl)
      (mem_Ici.2 hxa) hxa
    rwa [lyapunovIntegral_self] at this

end LyapunovIntegral

-- A function that is nonnegative on `[0, ∞)`, and that at each time `t > 0` where it vanishes has
-- a positive derivative, is positive at every time `t > 0`.
theorem pos_of_nonneg_of_hasDerivAt {f f' : ℝ → ℝ} (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hd : ∀ t, 0 < t → HasDerivAt f (f' t) t) (hpos : ∀ t, 0 < t → f t = 0 → 0 < f' t) {t : ℝ}
    (ht : 0 < t) : 0 < f t := by
  rcases (hf0 t ht.le).eq_or_lt with h | h
  · exfalso
    have hmin : IsLocalMin f t := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [← h]
      exact hf0 s (le_of_lt hs)
    have h1 := hmin.hasDerivAt_eq_zero (hd t ht)
    have h2 := hpos t ht h.symm
    linarith
  · exact h

/-! ### The SIR model -/

section SIR

variable {h g : ℝ → ℝ} {μ δ : ℝ}

-- When `R₀ ≤ 1`, `(1, 0)` is the only zero of the SIR field in the closed nonnegative quadrant.
theorem sir_eq_of_field_eq_zero (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ)
    (hR0 : sirR0 h g μ δ ≤ 1) {e : ℝ × ℝ} (h1 : 0 ≤ e.1) (h2 : 0 ≤ e.2)
    (he : sirField h g μ δ e = 0) : e = (1, 0) := by
  have hf1 : μ - h e.1 * g e.2 - μ * e.1 = 0 := congrArg Prod.fst he
  have hf2 : h e.1 * g e.2 - (δ + μ) * e.2 = 0 := congrArg Prod.snd he
  have hδμ : 0 < δ + μ := by linarith
  have hsum : μ * (1 - e.1) = (δ + μ) * e.2 := by linarith
  have hI : e.2 = 0 := by
    by_contra hne
    have hIpos : 0 < e.2 := lt_of_le_of_ne h2 (Ne.symm hne)
    have hS1 : e.1 < 1 := by
      have : 0 < μ * (1 - e.1) := by rw [hsum]; positivity
      by_contra hcon
      push Not at hcon
      nlinarith
    have hh : h e.1 < h 1 := hinc.strictMonoOn_h (mem_Ici.2 h1) (mem_Ici.2 zero_le_one) hS1
    have hg := hinc.g_pos hIpos
    have hgle := hinc.g_le_slopeAtZero_mul h2
    have hR : h 1 * slopeAtZero g ≤ δ + μ := by
      unfold sirR0 at hR0
      rwa [div_le_one hδμ] at hR0
    have h1pos : 0 < h 1 := hinc.h_pos one_pos
    have e1 : h e.1 * g e.2 < h 1 * g e.2 := mul_lt_mul_of_pos_right hh hg
    have e2 : h 1 * g e.2 ≤ h 1 * (slopeAtZero g * e.2) := mul_le_mul_of_nonneg_left hgle h1pos.le
    have e3 : h 1 * (slopeAtZero g * e.2) ≤ (δ + μ) * e.2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hR h2
    linarith
  have hS : e.1 = 1 := by
    rw [hI, mul_zero] at hsum
    have : 1 - e.1 = 0 := (mul_eq_zero.1 hsum).resolve_left hμ.ne'
    linarith
  exact Prod.ext hS hI

-- When `R₀ ≤ 1`, the derivative of the Lyapunov function along the field at `(S, I)` with `S > 0`
-- and `I ≥ 0` is at most `-μ (S - 1) (1 - h(1) / h(S))`.
theorem sir_lyapunov_deriv_le (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ)
    (hR0 : sirR0 h g μ δ ≤ 1) {S I : ℝ} (hS : 0 < S) (hI : 0 ≤ I) :
    (1 - h 1 / h S) * (μ - h S * g I - μ * S) + (h S * g I - (δ + μ) * I) ≤
      -(μ * ((S - 1) * (1 - h 1 / h S))) := by
  have hR : h 1 * slopeAtZero g ≤ δ + μ := by
    unfold sirR0 at hR0
    rwa [div_le_one (by linarith)] at hR0
  have h1pos := hinc.h_pos one_pos
  have hcancel : h 1 / h S * h S = h 1 := div_mul_cancel₀ _ (hinc.h_pos hS).ne'
  have key : (1 - h 1 / h S) * (μ - h S * g I - μ * S) + (h S * g I - (δ + μ) * I) =
      -(μ * ((S - 1) * (1 - h 1 / h S))) + (h 1 * g I - (δ + μ) * I) := by
    linear_combination (g I) * hcancel
  have hgI : h 1 * g I ≤ (δ + μ) * I :=
    calc h 1 * g I ≤ h 1 * (slopeAtZero g * I) :=
          mul_le_mul_of_nonneg_left (hinc.g_le_slopeAtZero_mul hI) h1pos.le
      _ = h 1 * slopeAtZero g * I := by ring
      _ ≤ (δ + μ) * I := mul_le_mul_of_nonneg_right hR hI
  linarith

-- `(S - 1) (1 - h(1) / h(S)) ≥ 0` for `S > 0`.
theorem sir_dissipation_nonneg (hinc : Incidence h g) {S : ℝ} (hS : 0 < S) :
    0 ≤ (S - 1) * (1 - h 1 / h S) := by
  have hhS := hinc.h_pos hS
  rcases le_total S 1 with hS1 | hS1
  · have : 1 ≤ h 1 / h S := (one_le_div hhS).2 (hinc.h_le hS.le hS1)
    nlinarith
  · have : h 1 / h S ≤ 1 := (div_le_one hhS).2 (hinc.h_le zero_le_one hS1)
    nlinarith

section Curve

variable {x : ℝ → ℝ × ℝ}

theorem sir_hasDerivWithinAt_fst (hx : IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => (x s).1) (μ - h (x t).1 * g (x t).2 - μ * (x t).1) (Ici 0) t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := x t)).comp_hasDerivWithinAt t (hx t (mem_Ici.2 ht))

theorem sir_hasDerivWithinAt_snd (hx : IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => (x s).2) (h (x t).1 * g (x t).2 - (δ + μ) * (x t).2) (Ici 0) t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := x t)).comp_hasDerivWithinAt t (hx t (mem_Ici.2 ht))

-- Along a solution in the closed quadrant, the susceptible fraction is positive at every `t > 0`.
theorem sir_fst_pos (hinc : Incidence h g) (hμ : 0 < μ)
    (hx : IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0))
    (hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2}) {t : ℝ} (ht : 0 < t) :
    0 < (x t).1 :=
  pos_of_nonneg_of_hasDerivAt (fun s hs => (hD s hs).1)
    (fun s hs => (sir_hasDerivWithinAt_fst hx hs.le).hasDerivAt (Ici_mem_nhds hs))
    (fun s _ h0 => by rw [h0, hinc.h_zero]; simpa using hμ) ht

-- The Lyapunov function `V(S, I) = ∫₁ˢ (1 - h(1) / h(σ)) dσ + I` of the source, along a solution,
-- at a time with `S > 0`.
theorem sir_hasDerivWithinAt_lyapunov (hinc : Incidence h g)
    (hx : IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0)) {t : ℝ} (ht : 0 ≤ t)
    (hS : 0 < (x t).1) :
    HasDerivWithinAt (fun s => lyapunovIntegral h 1 (x s).1 + (x s).2)
      ((1 - h 1 / h (x t).1) * (μ - h (x t).1 * g (x t).2 - μ * (x t).1) +
        (h (x t).1 * g (x t).2 - (δ + μ) * (x t).2)) (Ici 0) t := by
  have h1 : HasDerivAt (lyapunovIntegral h 1) (1 - h 1 / h (x t).1) (x t).1 :=
    hasDerivAt_lyapunovIntegral hinc.continuousOn_h_Ioi (fun _ hs => hinc.h_pos hs) one_pos hS
  have h2 : HasDerivWithinAt (fun s => lyapunovIntegral h 1 (x s).1)
      ((1 - h 1 / h (x t).1) * (μ - h (x t).1 * g (x t).2 - μ * (x t).1)) (Ici 0) t :=
    HasDerivAt.comp_hasDerivWithinAt_of_eq t h1 (sir_hasDerivWithinAt_fst hx ht) rfl
  exact h2.add (sir_hasDerivWithinAt_snd hx ht)

-- When `R₀ ≤ 1`, the Lyapunov function is nonincreasing along a solution in the closed quadrant
-- with `S(0) > 0`.
theorem sir_lyapunov_antitoneOn (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ)
    (hR0 : sirR0 h g μ δ ≤ 1) (hx : IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0))
    (hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2}) (h0 : 0 < (x 0).1) :
    AntitoneOn (fun t => lyapunovIntegral h 1 (x t).1 + (x t).2) (Ici 0) := by
  have hS : ∀ t, 0 ≤ t → 0 < (x t).1 := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · exact h0
    · exact sir_fst_pos hinc hμ hx hD ht
  intro s hs t _ hst
  have := MathlibExt.Analysis.ODE.BarrierDissipation.le_sub_of_deriv_le (c := 0) hs hst
    (fun τ hτ => sir_hasDerivWithinAt_lyapunov hinc hx hτ (hS τ hτ)) fun τ hτ => by
      have hτ0 : 0 ≤ τ := le_trans hs hτ.1
      have h1 := sir_lyapunov_deriv_le hinc hμ hδ hR0 (hS τ hτ0) (hD τ hτ0).2
      have h2 := mul_nonneg hμ.le (sir_dissipation_nonneg hinc (hS τ hτ0))
      linarith
  linarith

-- When `R₀ ≤ 1`, `(1, 0)` is Lyapunov stable for the solutions in the closed quadrant.
theorem sir_lyapunovStable (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ)
    (hR0 : sirR0 h g μ δ ≤ 1) :
    ∀ ε > 0, ∃ δ' > 0, ∀ x : ℝ → ℝ × ℝ,
      IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0) →
      (∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2}) → dist (x 0) (1, 0) < δ' →
        ∀ t, 0 ≤ t → dist (x t) (1, 0) < ε := by
  intro ε hε
  have hc := hinc.continuousOn_h_Ioi
  have hp : ∀ x, 0 < x → 0 < h x := fun _ hx => hinc.h_pos hx
  have hm := hinc.strictMonoOn_h_Ioi
  set ε' := min ε (1 / 2) with hε'
  have hε'pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'le : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hm1 : 0 < lyapunovIntegral h 1 (1 - ε') := by
    have := lyapunovIntegral_strictAntiOn hc hp hm one_pos
      (⟨by linarith, by linarith⟩ : 1 - ε' ∈ Ioc 0 1) (⟨one_pos, le_rfl⟩ : (1 : ℝ) ∈ Ioc 0 1)
      (by linarith : 1 - ε' < 1)
    rwa [lyapunovIntegral_self] at this
  have hm2 : 0 < lyapunovIntegral h 1 (1 + ε') := by
    have := lyapunovIntegral_strictMonoOn hc hp hm one_pos (mem_Ici.2 le_rfl)
      (mem_Ici.2 (by linarith : (1 : ℝ) ≤ 1 + ε')) (by linarith : (1 : ℝ) < 1 + ε')
    rwa [lyapunovIntegral_self] at this
  set m := min ε' (min (lyapunovIntegral h 1 (1 - ε')) (lyapunovIntegral h 1 (1 + ε'))) with hmdef
  have hmpos : 0 < m := lt_min hε'pos (lt_min hm1 hm2)
  obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuousAt_iff.1
    (hasDerivAt_lyapunovIntegral hc hp one_pos one_pos).continuousAt (m / 2) (by positivity)
  refine ⟨min δ₁ (min (m / 2) (1 / 2)), by positivity, fun x hx hD hx0 t ht => ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hx0 ⊢
  obtain ⟨hS0, hI0⟩ := max_lt_iff.1 hx0
  have hS0δ : |(x 0).1 - 1| < δ₁ := hS0.trans_le (min_le_left _ _)
  have hS0h : |(x 0).1 - 1| < 1 / 2 := hS0.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hI0m : |(x 0).2 - 0| < m / 2 := hI0.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h0 : 0 < (x 0).1 := by
    have := (abs_lt.1 hS0h).1
    linarith
  have hΦ0 : lyapunovIntegral h 1 (x 0).1 < m / 2 := by
    have := hcont (by rwa [Real.dist_eq])
    rw [Real.dist_eq, lyapunovIntegral_self, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hW0 : lyapunovIntegral h 1 (x 0).1 + (x 0).2 < m := by
    have := (abs_lt.1 hI0m).2
    linarith
  have hS : 0 < (x t).1 := by
    rcases ht.eq_or_lt with rfl | ht
    · exact h0
    · exact sir_fst_pos hinc hμ hx hD ht
  have hIt : 0 ≤ (x t).2 := (hD t ht).2
  have hWt : lyapunovIntegral h 1 (x t).1 + (x t).2 < m :=
    (sir_lyapunov_antitoneOn hinc hμ hδ hR0 hx hD h0 (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht).trans_lt
      hW0
  have hΦt := lyapunovIntegral_nonneg hc hp hm one_pos hS
  have hm_le : m ≤ ε' := min_le_left _ _
  have hm_le1 : m ≤ lyapunovIntegral h 1 (1 - ε') := (min_le_right _ _).trans (min_le_left _ _)
  have hm_le2 : m ≤ lyapunovIntegral h 1 (1 + ε') := (min_le_right _ _).trans (min_le_right _ _)
  refine max_lt ?_ ?_
  · rw [abs_lt]
    constructor
    · by_contra hcon
      push Not at hcon
      have hle : lyapunovIntegral h 1 (1 - ε') ≤ lyapunovIntegral h 1 (x t).1 :=
        (lyapunovIntegral_strictAntiOn hc hp hm one_pos).antitoneOn ⟨hS, by linarith⟩
          ⟨by linarith, by linarith⟩ (by linarith)
      linarith
    · by_contra hcon
      push Not at hcon
      have hle : lyapunovIntegral h 1 (1 + ε') ≤ lyapunovIntegral h 1 (x t).1 :=
        (lyapunovIntegral_strictMonoOn hc hp hm one_pos).monotoneOn (mem_Ici.2 (by linarith))
          (mem_Ici.2 (by linarith)) (by linarith)
      linarith
  · rw [sub_zero, abs_of_nonneg hIt]
    linarith

-- When `R₀ ≤ 1`, every solution in the closed quadrant with `S(0) > 0` tends to `(1, 0)`.
theorem sir_tendsto_of_fst_pos (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ)
    (hR0 : sirR0 h g μ δ ≤ 1) {x : ℝ → ℝ × ℝ}
    (hx : IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0))
    (hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2}) (h0 : 0 < (x 0).1) :
    Tendsto x atTop (𝓝 (1, 0)) := by
  open MathlibExt.Analysis.ODE.BarrierDissipation in
  have hc := hinc.continuousOn_h_Ioi
  have hp : ∀ x, 0 < x → 0 < h x := fun _ hx => hinc.h_pos hx
  have hm := hinc.strictMonoOn_h_Ioi
  have h1pos : 0 < h 1 := hinc.h_pos one_pos
  have hS : ∀ t, 0 ≤ t → 0 < (x t).1 := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · exact h0
    · exact sir_fst_pos hinc hμ hx hD ht
  have hI : ∀ t, 0 ≤ t → 0 ≤ (x t).2 := fun t ht => (hD t ht).2
  -- the Lyapunov function `W = V ∘ x` and its dissipation
  set W : ℝ → ℝ := fun t => lyapunovIntegral h 1 (x t).1 + (x t).2 with hW
  set W' : ℝ → ℝ := fun t => (1 - h 1 / h (x t).1) * (μ - h (x t).1 * g (x t).2 - μ * (x t).1) +
    (h (x t).1 * g (x t).2 - (δ + μ) * (x t).2) with hW'
  have hWw : ∀ t, 0 ≤ t → HasDerivWithinAt W (W' t) (Ici 0) t := fun t ht =>
    sir_hasDerivWithinAt_lyapunov hinc hx ht (hS t ht)
  have hWle : ∀ t, 0 ≤ t → W' t ≤ -(μ * (((x t).1 - 1) * (1 - h 1 / h (x t).1))) := fun t ht =>
    sir_lyapunov_deriv_le hinc hμ hδ hR0 (hS t ht) (hI t ht)
  have hW0 : ∀ t, 0 ≤ t → 0 ≤ W t := fun t ht =>
    add_nonneg (lyapunovIntegral_nonneg hc hp hm one_pos (hS t ht)) (hI t ht)
  have hanti : AntitoneOn W (Ici 0) := sir_lyapunov_antitoneOn hinc hμ hδ hR0 hx hD h0
  -- bounds: `S ≤ B`, `I ≤ W(0)` and `|S'| ≤ M`
  set S' : ℝ → ℝ := fun t => μ - h (x t).1 * g (x t).2 - μ * (x t).1 with hS'
  have hSw : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => (x s).1) (S' t) (Ici 0) t := fun t ht =>
    sir_hasDerivWithinAt_fst hx ht
  set B := 1 + max ((x 0).1 - 1) 0 with hB
  have hB1 : 1 ≤ B := by have := le_max_right ((x 0).1 - 1) 0; linarith
  have hSB : ∀ t, 0 ≤ t → (x t).1 ≤ B := fun t ht => by
    have hb := MathlibExt.Analysis.ODE.ScalarDelayCharacteristic.le_of_hasDerivWithinAt_le
      (f := fun s => (x s).1) (f' := S') (t₀ := 0) (K := μ) (k := μ) hμ
      (fun s hs => (hSw s hs).continuousWithinAt)
      (fun s hs => (hSw s hs).mono (Ici_subset_Ici.2 hs))
      (fun s hs => by
        have := mul_nonneg (hinc.h_nonneg (hS s hs).le) (hinc.g_nonneg (hI s hs))
        simp only [hS']
        linarith) ht
    have hexp : Real.exp (-(μ * (t - 0))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hmax : 0 ≤ max ((x 0).1 - μ / μ) 0 := le_max_right _ _
    rw [div_self hμ.ne'] at hb hmax
    have := mul_le_mul_of_nonneg_left hexp hmax
    simp only [hB]
    linarith
  set Imax := W 0 with hImax
  have hIle : ∀ t, 0 ≤ t → (x t).2 ≤ Imax := fun t ht => by
    have h1 : lyapunovIntegral h 1 (x t).1 + (x t).2 ≤ Imax :=
      hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    have h2 := lyapunovIntegral_nonneg hc hp hm one_pos (hS t ht)
    linarith
  set M := μ + μ * B + h B * g Imax with hM
  have hSM : ∀ t, 0 ≤ t → |S' t| ≤ M := fun t ht => by
    have hSt := hS t ht
    have hIt := hI t ht
    have hhS : h (x t).1 ≤ h B := hinc.h_le hSt.le (hSB t ht)
    have hgI : g (x t).2 ≤ g Imax := hinc.g_le hIt (hIle t ht)
    have hhS0 := hinc.h_nonneg hSt.le
    have hgI0 := hinc.g_nonneg hIt
    have hprod : h (x t).1 * g (x t).2 ≤ h B * g Imax := mul_le_mul hhS hgI hgI0 (hhS0.trans hhS)
    have hprod0 : 0 ≤ h (x t).1 * g (x t).2 := mul_nonneg hhS0 hgI0
    have hμS : μ * (x t).1 ≤ μ * B := mul_le_mul_of_nonneg_left (hSB t ht) hμ.le
    have hμS0 : 0 ≤ μ * (x t).1 := mul_nonneg hμ.le hSt.le
    have hμB : 0 ≤ μ * B := by positivity
    rw [abs_le]
    constructor <;> simp only [hS', hM] <;> linarith
  -- the susceptible fraction tends to `1`
  have hS1 : Tendsto (fun t => (x t).1) atTop (𝓝 1) := by
    have hg := tendsto_zero_of_dissipation (W := W) (g := fun t => |(x t).1 - 1|) (t₀ := 0)
      (M := M) (m := 0) hanti hW0 (fun _ _ => abs_nonneg _) (fun s t hs hst => ?_)
      (fun ε hε => ?_)
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa only [Real.norm_eq_abs] using hg
    · have h1 := abs_sub_abs_le_abs_sub ((x t).1 - 1) ((x s).1 - 1)
      have h2 := norm_sub_le_of_deriv (f := fun s => (x s).1) (f' := S') hSw
        (fun τ hτ => by rw [Real.norm_eq_abs]; exact hSM τ hτ) hs hst
      rw [Real.norm_eq_abs] at h2
      have h3 : (x t).1 - 1 - ((x s).1 - 1) = (x t).1 - (x s).1 := by ring
      rw [h3] at h1
      linarith
    · set ε' := min ε (1 / 2) with hε'
      have hε'pos : 0 < ε' := lt_min hε (by norm_num)
      have hε'le : ε' ≤ 1 / 2 := min_le_right _ _
      have hε'ε : ε' ≤ ε := min_le_left _ _
      have hhp : 0 < h (1 + ε') := hinc.h_pos (by linarith)
      have hhm : 0 < h (1 - ε') := hinc.h_pos (by linarith)
      have hup : h 1 < h (1 + ε') :=
        hinc.strictMonoOn_h (mem_Ici.2 zero_le_one) (mem_Ici.2 (by linarith)) (by linarith)
      have hdown : h (1 - ε') < h 1 :=
        hinc.strictMonoOn_h (mem_Ici.2 (by linarith)) (mem_Ici.2 zero_le_one) (by linarith)
      set c₁ := 1 - h 1 / h (1 + ε') with hc₁
      set c₂ := h 1 / h (1 - ε') - 1 with hc₂
      have hc₁pos : 0 < c₁ := by
        have : h 1 / h (1 + ε') < 1 := (div_lt_one hhp).2 hup
        linarith
      have hc₂pos : 0 < c₂ := by
        have : 1 < h 1 / h (1 - ε') := (one_lt_div hhm).2 hdown
        linarith
      refine ⟨μ * (ε' * min c₁ c₂), by positivity, fun s t hs hst hgε => ?_⟩
      refine le_sub_of_deriv_le hs hst hWw fun τ hτ => ?_
      have hτ0 : 0 ≤ τ := hs.trans hτ.1
      have hgτ : ε ≤ |(x τ).1 - 1| := hgε τ hτ
      have hSτ := hS τ hτ0
      have hhSτ := hinc.h_pos hSτ
      have key : ε' * min c₁ c₂ ≤ ((x τ).1 - 1) * (1 - h 1 / h (x τ).1) := by
        rcases le_or_gt 0 ((x τ).1 - 1) with hpos | hneg
        · rw [abs_of_nonneg hpos] at hgτ
          have hSge : 1 + ε' ≤ (x τ).1 := by linarith
          have hh : h (1 + ε') ≤ h (x τ).1 := hinc.h_le (by linarith) hSge
          have hq : h 1 / h (x τ).1 ≤ h 1 / h (1 + ε') :=
            div_le_div_of_nonneg_left h1pos.le hhp hh
          have hfac : c₁ ≤ 1 - h 1 / h (x τ).1 := by rw [hc₁]; linarith
          calc ε' * min c₁ c₂ ≤ ε' * c₁ := mul_le_mul_of_nonneg_left (min_le_left _ _) hε'pos.le
            _ ≤ ((x τ).1 - 1) * (1 - h 1 / h (x τ).1) :=
                mul_le_mul (by linarith) hfac hc₁pos.le hpos
        · rw [abs_of_neg hneg] at hgτ
          have hSle : (x τ).1 ≤ 1 - ε' := by linarith
          have hh : h (x τ).1 ≤ h (1 - ε') := hinc.h_le hSτ.le hSle
          have hq : h 1 / h (1 - ε') ≤ h 1 / h (x τ).1 :=
            div_le_div_of_nonneg_left h1pos.le hhSτ hh
          have hfac : c₂ ≤ h 1 / h (x τ).1 - 1 := by rw [hc₂]; linarith
          have hprod : ε' * c₂ ≤ (1 - (x τ).1) * (h 1 / h (x τ).1 - 1) :=
            mul_le_mul (by linarith) hfac hc₂pos.le (by linarith)
          calc ε' * min c₁ c₂ ≤ ε' * c₂ := mul_le_mul_of_nonneg_left (min_le_right _ _) hε'pos.le
            _ ≤ (1 - (x τ).1) * (h 1 / h (x τ).1 - 1) := hprod
            _ = ((x τ).1 - 1) * (1 - h 1 / h (x τ).1) := by ring
      have h1 := hWle τ hτ0
      have h2 := mul_le_mul_of_nonneg_left key hμ.le
      linarith
  -- `W` converges, to some `L ≥ 0`
  obtain ⟨L, hWL⟩ : ∃ L, Tendsto W atTop (𝓝 L) := by
    set W₁ : ℝ → ℝ := fun t => W (max t 0) with hW₁
    have hanti₁ : Antitone W₁ := fun s t hst =>
      hanti (le_max_right s 0) (le_max_right t 0) (max_le_max hst le_rfl)
    have hbdd : BddBelow (Set.range W₁) :=
      ⟨0, by rintro _ ⟨t, rfl⟩; exact hW0 _ (le_max_right t 0)⟩
    refine ⟨⨅ t, W₁ t, (tendsto_atTop_ciInf hanti₁ hbdd).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [hW₁, max_eq_left ht]
  have hL0 : 0 ≤ L := ge_of_tendsto hWL (eventually_atTop.2 ⟨0, fun t ht => hW0 t ht⟩)
  -- the infective fraction tends to `L`
  have hΦ1 : Tendsto (fun t => lyapunovIntegral h 1 (x t).1) atTop (𝓝 0) := by
    have := ((hasDerivAt_lyapunovIntegral hc hp one_pos one_pos).continuousAt.tendsto).comp hS1
    rwa [lyapunovIntegral_self] at this
  have hIL : Tendsto (fun t => (x t).2) atTop (𝓝 L) := by
    have := hWL.sub hΦ1
    rw [sub_zero] at this
    refine this.congr' (Eventually.of_forall fun t => ?_)
    simp only [hW]
    ring
  -- `L = 0`: otherwise the derivative of `S` would tend to a negative limit
  have hL : L = 0 := by
    by_contra hL0'
    have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hL0')
    have hgL := hinc.g_pos hLpos
    have hS'lim : Tendsto S' atTop (𝓝 (μ - h 1 * g L - μ * 1)) := by
      have hh := ((hinc.continuousAt_h one_pos).tendsto).comp hS1
      have hg := ((hinc.continuousAt_g hLpos).tendsto).comp hIL
      exact (tendsto_const_nhds.sub (hh.mul hg)).sub (hS1.const_mul μ)
    set c := h 1 * g L / 2 with hc
    have hcpos : 0 < c := by positivity
    have hlt : μ - h 1 * g L - μ * 1 < -c := by
      rw [hc]
      nlinarith [mul_pos h1pos hgL]
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((hS'lim.eventually (gt_mem_nhds hlt)).and (eventually_ge_atTop 0))
    have hT0 : 0 ≤ T := (hT T le_rfl).2
    have hT1 : T ≤ T + (x T).1 / c + 1 := by
      have := div_pos (hS T hT0) hcpos
      linarith
    have hdrop := le_sub_of_deriv_le (f := fun s => (x s).1) (w := S') (c := c) hT0 hT1 hSw
      fun τ hτ => (hT τ hτ.1).1.le
    have hpos := hS (T + (x T).1 / c + 1) (hT0.trans hT1)
    have heq : c * (T + (x T).1 / c + 1 - T) = (x T).1 + c := by
      field_simp
      ring
    linarith
  have hI0 : Tendsto (fun t => (x t).2) atTop (𝓝 0) := by
    simpa [hL] using hIL
  exact hS1.prodMk_nhds hI0

-- When `R₀ ≤ 1`, every solution in the closed quadrant tends to `(1, 0)`: from time `1` on, the
-- susceptible fraction is positive.
theorem sir_tendsto (hinc : Incidence h g) (hμ : 0 < μ) (hδ : 0 ≤ δ) (hR0 : sirR0 h g μ δ ≤ 1)
    {x : ℝ → ℝ × ℝ} (hx : IsIntegralCurveOn x (fun _ => sirField h g μ δ) (Ici 0))
    (hD : ∀ t, 0 ≤ t → x t ∈ {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2}) :
    Tendsto x atTop (𝓝 (1, 0)) := by
  have hyc : IsIntegralCurveOn (fun t => x (t + 1)) (fun _ => sirField h g μ δ) (Ici 0) :=
    fun t ht => by
      have ht1 : 0 < t + 1 := by linarith [mem_Ici.1 ht]
      exact (((hx (t + 1) (mem_Ici.2 ht1.le)).hasDerivAt (Ici_mem_nhds ht1)).comp_add_const
        t 1).hasDerivWithinAt
  have hyD : ∀ t, 0 ≤ t → x (t + 1) ∈ {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2} := fun t ht =>
    hD (t + 1) (by linarith)
  have hy0 : 0 < (x (0 + 1)).1 := by
    rw [zero_add]
    exact sir_fst_pos hinc hμ hx hD one_pos
  have hlim := sir_tendsto_of_fst_pos hinc hμ hδ hR0 hyc hyD hy0
  have hshift := hlim.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
  refine hshift.congr fun t => ?_
  simp only [Function.comp_apply, id, neg_add_cancel_right]

end Curve

end SIR

/-- **Korobeinikov–Maini theorem, disease-free case, SIR.** Theorem 4.1(ii) of Korobeinikov and
Maini (2005), with `B = 1`, under the adapted incidence hypotheses `Incidence` in place of
(2.1)–(2.3). With `μ > 0`, `δ ≥ 0` and `R₀ ≤ 1`, the disease-free equilibrium `(1, 0)` is the
only equilibrium in the closed nonnegative quadrant, and it is Lyapunov stable for and attracts
every solution in the closed nonnegative quadrant.

Source: Korobeinikov and Maini (2005), Theorem 4.1, whose proof of (ii) for the SIR model, through
the Lyapunov function `U(S, I) = S - h(1) ∫ dτ / h(τ) + I` and the asymptotic stability theorem,
is only indicated as the same as for the SEIR model. Derived here: that `(1, 0)` is the only
equilibrium in the closed quadrant (the source states that there is no positive one), and the
convergence argument, which replaces the asymptotic stability theorem by a dissipation estimate
and handles solutions starting at `S = 0`, where `U` need not be defined. -/
theorem sir_diseaseFree_globallyStable (h g : ℝ → ℝ) (μ δ : ℝ) (hinc : Incidence h g)
    (hμ : 0 < μ) (hδ : 0 ≤ δ) (hR0 : sirR0 h g μ δ ≤ 1) :
    (∀ e : ℝ × ℝ, 0 ≤ e.1 → 0 ≤ e.2 → sirField h g μ δ e = 0 → e = (1, 0)) ∧
      GloballyStable (sirField h g μ δ) {x | 0 ≤ x.1 ∧ 0 ≤ x.2} {x | 0 ≤ x.1 ∧ 0 ≤ x.2} (1, 0) :=
  ⟨fun _ h1 h2 he => sir_eq_of_field_eq_zero hinc hμ hδ hR0 h1 h2 he,
    sir_lyapunovStable hinc hμ hδ hR0, fun _ hx hD _ => sir_tendsto hinc hμ hδ hR0 hx hD⟩

end Domains.Biology.Epidemiology.NonlinearIncidenceGlobalStability
