/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Domains.Biology.Dynamics.MichaelisMenten
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Interval.Set.Basic
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Steady states of a three-tiered microbial food web in the chemostat

Sari and Wade analyse a chemostat with three organisms and three substrates. A first organism
`x₀` degrades the fed substrate `s₀` (inflow concentration `s₀ⁱⁿ > 0`) into an intermediate `s₁`
while consuming hydrogen `s₂`; a second organism `x₁` converts `s₁` into hydrogen and is inhibited
by it; a hydrogenotroph `x₂` consumes hydrogen. After rescaling all yields to one except
`ω = 1 / (2 (1 - Y₀) (1 - Y₁))` (`omega`), the model is the six-dimensional system

  `x₀' = (μ₀(s₀, s₂) - D - a₀) x₀`, `x₁' = (μ₁(s₁, s₂) - D - a₁) x₁`,
  `x₂' = (μ₂(s₂) - D - a₂) x₂`, `s₀' = D (s₀ⁱⁿ - s₀) - μ₀ x₀`,
  `s₁' = -D s₁ + μ₀ x₀ - μ₁ x₁`, `s₂' = -D s₂ + μ₁ x₁ - ω μ₀ x₀ - μ₂ x₂`,

with dilution rate `D > 0` and maintenance rates `aᵢ ≥ 0`. The growth functions are only assumed
to keep the signs of their derivatives (hypotheses H1–H6 of the source, bundled in `Kinetics`, from
which its H7 follows; Monod kinetics satisfy them). The source defines the model on the closed
orthant; `vectorField` evaluates the growth functions at the nonnegative parts of the substrate
concentrations, which changes nothing there and fixes the model outside it.

## Main definitions

* `Kinetics`: growth functions `μ₀, μ₁, μ₂` satisfying H1–H6, continuous on the closed orthant
  and differentiable on the open one (H7 is `Kinetics.monotoneOn_sup₀` and
  `Kinetics.antitoneOn_sup₁`). `M₀`, `M₁`, `M₂` are the inverses of Lemma 1 (`μ₀_M₀`, `M₀_μ₀`, ...).
* `vectorField`, `IsSteadyState` (all components nonnegative, the source's "meaningful" steady
  states), `washout` (`SS₁`), `IsSS2` and `IsSS3` (the coexistence types), with the explicit
  points `ss2Point` and `ss3Point` of equations (42)–(44).
* `psi` (`ψ(s₂, D)`), the window `window` of admissible hydrogen concentrations on which it is
  defined, `IsMinimiser` (hypothesis H8), and `F₁, F₂, F₃, F₄` with their domains `I₁, I₂`.
* `IsLinearlyStable` and `IsLinearlyUnstable`: local stability as in the source is read off the
  Jacobian matrix, that is, all its eigenvalues have negative real part (resp. one has positive
  real part). A steady state with an eigenvalue of real part zero is therefore not stable here.

## Main results

* `washout_isSteadyState`: the washout state is a steady state.
* `μ₀_M₀`, `M₀_μ₀`, `μ₁_M₁`, `M₁_μ₁`, `μ₂_M₂`, `M₂_μ₂`: Lemma 1, the growth functions have the
  stated inverses on their ranges.

## References

* T. Sari and M. J. Wade, "Generalised approach to modelling a three-tiered microbial food-web",
  Mathematical Biosciences 291 (2017), doi:10.1016/j.mbs.2017.07.005 (PMC5552901): Sections 2–5
  and 7 (equations (14)–(19), (28)–(34), (35)–(49)), assumptions H1–H8, Lemmas 1–4 and
  Propositions 1–4.
-/

@[expose] public section

open Set

namespace Domains.Biology.Dynamics.ThreeTierChemostat

/-- **`ω`** of the source's equation (22): the hydrogen demand of the first organism relative to
the hydrogen supply of the second, `ω = 1 / (2 (1 - Y₀) (1 - Y₁))` for biomass yields `Y₀, Y₁`
of the first two organisms. -/
noncomputable def omega (Y₀ Y₁ : ℝ) : ℝ := 1 / (2 * (1 - Y₀) * (1 - Y₁))

/-- **`μ(+∞)` of a growth function.** The supremum over `s ≥ 0` of `f s`, as an extended real
because the source does not exclude `+∞`: `supGrowth (fun s₀ ↦ μ₀ s₀ s₂)` is `μ₀(+∞, s₂)`. -/
noncomputable def supGrowth (f : ℝ → ℝ) : EReal := ⨆ s : Ici (0 : ℝ), ((f s : ℝ) : EReal)

/-- **Growth kinetics of the three organisms** (hypotheses H1–H6 of Sari and Wade, Section 4;
their H7 follows).

`μ₀(s₀, s₂)` is the growth rate of the first organism on substrate `s₀` with hydrogen `s₂`,
`μ₁(s₁, s₂)` that of the second organism on `s₁` inhibited by hydrogen `s₂`, and `μ₂(s₂)` that of
the hydrogenotroph. The fields are:

* regularity: each function is continuous on the closed orthant and differentiable on the open
  orthant. The source takes the partial derivatives of H4–H6 on the open orthant, computes the
  Jacobian at steady states (the partial derivatives `E, F, G, H, I` evaluated there) and
  differentiates `M₀, M₁` implicitly; it also gives the Jacobian at the washout state on the
  boundary, which needs the growth rates to be continuous there. Nothing more is assumed: no
  continuity of the partial derivatives and no differentiability at the boundary;
* H1–H3: positivity for positive arguments and vanishing when a substrate is absent
  (`μ₀(0, s₂) = μ₀(s₀, 0) = 0`, `μ₁(0, s₂) = 0`, `μ₂(0) = 0`);
* H4–H6: the signs of the partial derivatives for positive arguments: `μ₀` increases in `s₀` and
  `s₂`, `μ₁` increases in `s₁` and decreases in `s₂`, `μ₂` increases;
* H7 (`s₂ ↦ μ₀(+∞, s₂)` monotonically increasing and `s₂ ↦ μ₁(+∞, s₂)` monotonically
  decreasing) is not a field: it follows from H1, H2, H4, H5 and continuity
  (`Kinetics.monotoneOn_sup₀`, `Kinetics.antitoneOn_sup₁`). The source also takes unique solutions
  `s₂⁰, s₂¹` of `μ₀(+∞, s₂⁰) = D + a₀` and `μ₁(+∞, s₂¹) = D + a₁`; that would need strictness and
  continuity of these functions, which do not follow, and no statement here uses it. -/
structure Kinetics where
  /-- Growth rate `μ₀(s₀, s₂)` of the first organism. -/
  μ₀ : ℝ → ℝ → ℝ
  /-- Growth rate `μ₁(s₁, s₂)` of the second organism. -/
  μ₁ : ℝ → ℝ → ℝ
  /-- Growth rate `μ₂(s₂)` of the hydrogenotroph. -/
  μ₂ : ℝ → ℝ
  /-- `μ₀` is continuous on the closed orthant. -/
  continuousOn₀ : ContinuousOn (Function.uncurry μ₀) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))
  /-- `μ₁` is continuous on the closed orthant. -/
  continuousOn₁ : ContinuousOn (Function.uncurry μ₁) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))
  /-- `μ₂` is continuous on `[0, ∞)`. -/
  continuousOn₂ : ContinuousOn μ₂ (Ici (0 : ℝ))
  /-- `μ₀` is differentiable on the open orthant. -/
  differentiableOn₀ : DifferentiableOn ℝ (Function.uncurry μ₀) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
  /-- `μ₁` is differentiable on the open orthant. -/
  differentiableOn₁ : DifferentiableOn ℝ (Function.uncurry μ₁) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
  /-- `μ₂` is differentiable on `(0, ∞)`. -/
  differentiableOn₂ : DifferentiableOn ℝ μ₂ (Ioi (0 : ℝ))
  /-- H1: `μ₀ > 0` for positive arguments. -/
  pos₀ : ∀ s₀ s₂ : ℝ, 0 < s₀ → 0 < s₂ → 0 < μ₀ s₀ s₂
  /-- H1: `μ₀(0, s₂) = 0`. -/
  zero₀_left : ∀ s₂ : ℝ, 0 ≤ s₂ → μ₀ 0 s₂ = 0
  /-- H1: `μ₀(s₀, 0) = 0`. -/
  zero₀_right : ∀ s₀ : ℝ, 0 ≤ s₀ → μ₀ s₀ 0 = 0
  /-- H2: `μ₁ > 0` for positive `s₁` and nonnegative `s₂`. -/
  pos₁ : ∀ s₁ s₂ : ℝ, 0 < s₁ → 0 ≤ s₂ → 0 < μ₁ s₁ s₂
  /-- H2: `μ₁(0, s₂) = 0`. -/
  zero₁ : ∀ s₂ : ℝ, 0 ≤ s₂ → μ₁ 0 s₂ = 0
  /-- H3: `μ₂ > 0` for positive `s₂`. -/
  pos₂ : ∀ s₂ : ℝ, 0 < s₂ → 0 < μ₂ s₂
  /-- H3: `μ₂(0) = 0`. -/
  zero₂ : μ₂ 0 = 0
  /-- H4: `∂μ₀/∂s₀ > 0` for positive arguments. -/
  deriv₀_s₀ : ∀ s₀ s₂ : ℝ, 0 < s₀ → 0 < s₂ → 0 < deriv (fun u ↦ μ₀ u s₂) s₀
  /-- H4: `∂μ₀/∂s₂ > 0` for positive arguments. -/
  deriv₀_s₂ : ∀ s₀ s₂ : ℝ, 0 < s₀ → 0 < s₂ → 0 < deriv (fun u ↦ μ₀ s₀ u) s₂
  /-- H5: `∂μ₁/∂s₁ > 0` for positive arguments. -/
  deriv₁_s₁ : ∀ s₁ s₂ : ℝ, 0 < s₁ → 0 < s₂ → 0 < deriv (fun u ↦ μ₁ u s₂) s₁
  /-- H5: `∂μ₁/∂s₂ < 0` for positive arguments. -/
  deriv₁_s₂ : ∀ s₁ s₂ : ℝ, 0 < s₁ → 0 < s₂ → deriv (fun u ↦ μ₁ s₁ u) s₂ < 0
  /-- H6: `dμ₂/ds₂ > 0` for positive `s₂`. -/
  deriv₂ : ∀ s₂ : ℝ, 0 < s₂ → 0 < deriv μ₂ s₂

namespace Kinetics

variable (k : Kinetics)

/-- **H7 for `μ₀`:** `s₂ ↦ μ₀(+∞, s₂)` is monotonically increasing on `[0, ∞)`. It follows from
H1 and H4 (for each `s₀ > 0` the slice `s₂ ↦ μ₀(s₀, s₂)` is increasing) and continuity. -/
theorem monotoneOn_sup₀ :
    MonotoneOn (fun s₂ : ℝ ↦ supGrowth (fun s₀ ↦ k.μ₀ s₀ s₂)) (Ici 0) := by
  intro a ha b hb hab
  dsimp only
  unfold supGrowth
  apply iSup_mono
  intro ⟨s₀, hs₀⟩
  have hs₀' : (0 : ℝ) ≤ s₀ := hs₀
  apply EReal.coe_le_coe_iff.mpr
  rcases hs₀'.eq_or_lt with h | h
  · subst h
    simp [k.zero₀_left a ha, k.zero₀_left b hb]
  · have hc : ContinuousOn (fun u ↦ k.μ₀ s₀ u) (Ici 0) :=
      k.continuousOn₀.comp (f := fun u : ℝ ↦ (s₀, u)) (by fun_prop)
        fun u hu ↦ Set.mk_mem_prod hs₀ hu
    have hmono : StrictMonoOn (fun u ↦ k.μ₀ s₀ u) (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) hc fun x hx ↦ ?_
      rw [interior_Ici] at hx
      exact k.deriv₀_s₂ s₀ x h hx
    exact hmono.monotoneOn ha hb hab

/-- **H7 for `μ₁`:** `s₂ ↦ μ₁(+∞, s₂)` is monotonically decreasing on `[0, ∞)`. It follows from
H2 and H5 (for each `s₁ > 0` the slice `s₂ ↦ μ₁(s₁, s₂)` is decreasing) and continuity. -/
theorem antitoneOn_sup₁ :
    AntitoneOn (fun s₂ : ℝ ↦ supGrowth (fun s₁ ↦ k.μ₁ s₁ s₂)) (Ici 0) := by
  intro a ha b hb hab
  dsimp only
  unfold supGrowth
  apply iSup_mono
  intro ⟨s₁, hs₁⟩
  have hs₁' : (0 : ℝ) ≤ s₁ := hs₁
  apply EReal.coe_le_coe_iff.mpr
  rcases hs₁'.eq_or_lt with h | h
  · subst h
    simp [k.zero₁ a ha, k.zero₁ b hb]
  · have hc : ContinuousOn (fun u ↦ k.μ₁ s₁ u) (Ici 0) :=
      k.continuousOn₁.comp (f := fun u : ℝ ↦ (s₁, u)) (by fun_prop)
        fun u hu ↦ Set.mk_mem_prod hs₁ hu
    have hanti : StrictAntiOn (fun u ↦ k.μ₁ s₁ u) (Ici 0) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici 0) hc fun x hx ↦ ?_
      rw [interior_Ici] at hx
      exact k.deriv₁_s₂ s₁ x h hx
    exact hanti.antitoneOn ha hb hab

end Kinetics

/-- **The chemostat food-web vector field** (equations (14)–(19) of the source). The state
`x : Fin 6 → ℝ` lists `x₀, x₁, x₂, s₀, s₁, s₂` in this order (`x 0 = x₀`, …, `x 5 = s₂`); the
parameters are `ω`, the dilution rate `D`, the maintenance rates `a₀, a₁, a₂` and the inflow
concentration `s₀in = s₀ⁱⁿ` of the first substrate. The growth functions, which the source only
defines for nonnegative concentrations, are evaluated at the nonnegative parts `max s 0` of the
substrate concentrations: this changes nothing on the closed orthant, and outside it the system
is then determined by the source's assumptions alone. -/
noncomputable def vectorField (k : Kinetics) (ω D a₀ a₁ a₂ s₀in : ℝ) (x : Fin 6 → ℝ) :
    Fin 6 → ℝ :=
  ![(k.μ₀ (max (x 3) 0) (max (x 5) 0) - D - a₀) * x 0,
    (k.μ₁ (max (x 4) 0) (max (x 5) 0) - D - a₁) * x 1,
    (k.μ₂ (max (x 5) 0) - D - a₂) * x 2,
    D * (s₀in - x 3) - k.μ₀ (max (x 3) 0) (max (x 5) 0) * x 0,
    -D * x 4 + k.μ₀ (max (x 3) 0) (max (x 5) 0) * x 0 - k.μ₁ (max (x 4) 0) (max (x 5) 0) * x 1,
    -D * x 5 + k.μ₁ (max (x 4) 0) (max (x 5) 0) * x 1 -
      ω * k.μ₀ (max (x 3) 0) (max (x 5) 0) * x 0 - k.μ₂ (max (x 5) 0) * x 2]

/-- **Steady states**, equations (35)–(40): a zero of the vector field. As in the source, a
steady state is *meaningful*, and counted, only when all six components are nonnegative. -/
def IsSteadyState (k : Kinetics) (ω D a₀ a₁ a₂ s₀in : ℝ) (x : Fin 6 → ℝ) : Prop :=
  vectorField k ω D a₀ a₁ a₂ s₀in x = 0 ∧ ∀ i, 0 ≤ x i

/-- **The washout steady state `SS₁`:** `x₀ = x₁ = x₂ = 0`, `s₀ = s₀ⁱⁿ`, `s₁ = s₂ = 0`. -/
def washout (s₀in : ℝ) : Fin 6 → ℝ := ![0, 0, 0, s₀in, 0, 0]

/-- **`SS₂`-type steady states:** the first two organisms are present and the hydrogenotroph is
washed out, `x₀ > 0`, `x₁ > 0`, `x₂ = 0`. -/
def IsSS2 (k : Kinetics) (ω D a₀ a₁ a₂ s₀in : ℝ) (x : Fin 6 → ℝ) : Prop :=
  IsSteadyState k ω D a₀ a₁ a₂ s₀in x ∧ 0 < x 0 ∧ 0 < x 1 ∧ x 2 = 0

/-- **`SS₃`-type steady states:** all three organisms are present, `x₀, x₁, x₂ > 0`. -/
def IsSS3 (k : Kinetics) (ω D a₀ a₁ a₂ s₀in : ℝ) (x : Fin 6 → ℝ) : Prop :=
  IsSteadyState k ω D a₀ a₁ a₂ s₀in x ∧ 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2

/-- **The operating and biological parameters** of the source: `ω > 0` (`ω = 1 / (2 (1 - Y₀)
(1 - Y₁)) > 1/2` for yields in `(0, 1)`), dilution rate `D > 0`, maintenance rates `aᵢ ≥ 0` and
inflow concentration `s₀ⁱⁿ > 0` of the single fed substrate (the case `s₁ⁱⁿ = s₂ⁱⁿ = 0` that the
source treats). -/
structure Operating (ω D a₀ a₁ a₂ s₀in : ℝ) : Prop where
  /-- `ω > 0`. -/
  ω_pos : 0 < ω
  /-- `D > 0`. -/
  D_pos : 0 < D
  /-- `a₀ ≥ 0`. -/
  a₀_nonneg : 0 ≤ a₀
  /-- `a₁ ≥ 0`. -/
  a₁_nonneg : 0 ≤ a₁
  /-- `a₂ ≥ 0`. -/
  a₂_nonneg : 0 ≤ a₂
  /-- `s₀ⁱⁿ > 0`. -/
  s₀in_pos : 0 < s₀in

/-- **The washout state is a steady state** for every dilution rate, as long as the inflow
concentration is nonnegative (Lemma 2: it always exists). -/
theorem washout_isSteadyState (k : Kinetics) (ω D a₀ a₁ a₂ : ℝ) {s₀in : ℝ} (hs : 0 ≤ s₀in) :
    IsSteadyState k ω D a₀ a₁ a₂ s₀in (washout s₀in) := by
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i <;> simp [vectorField, washout]
  · intro i
    fin_cases i <;> simp [washout, hs]

/-! ### The inverse growth functions of Lemma 1 -/

/-- **`M₀(y, s₂)`:** a preimage of `y` in `[0, ∞)` under `s₀ ↦ μ₀(s₀, s₂)`, chosen by
`Function.invFunOn`; an arbitrary value if there is none. For `s₂ > 0` the preimage is unique, so
`M₀(μ₀(s₀, s₂), s₂) = s₀` for `s₀ ≥ 0` (`M₀_μ₀`), and `μ₀(M₀(y, s₂), s₂) = y` for `s₂ ≥ 0` and
`0 ≤ y < μ₀(+∞, s₂)` (`μ₀_M₀`): this is the inverse of Lemma 1 on its range. -/
noncomputable def M₀ (k : Kinetics) (y s₂ : ℝ) : ℝ :=
  Function.invFunOn (fun s₀ ↦ k.μ₀ s₀ s₂) (Ici 0) y

/-- **`M₁(y, s₂)`:** a preimage of `y` in `[0, ∞)` under `s₁ ↦ μ₁(s₁, s₂)`, chosen by
`Function.invFunOn`; arbitrary if there is none. For `s₂ > 0` it is the unique one, the inverse of
Lemma 1 on its range (`μ₁_M₁`, `M₁_μ₁`). -/
noncomputable def M₁ (k : Kinetics) (y s₂ : ℝ) : ℝ :=
  Function.invFunOn (fun s₁ ↦ k.μ₁ s₁ s₂) (Ici 0) y

/-- **`M₂(y)`:** the preimage of `y` in `[0, ∞)` under `s₂ ↦ μ₂(s₂)`, chosen by
`Function.invFunOn`; arbitrary if there is none. It is the unique one and the inverse of Lemma 1
on its range (`μ₂_M₂`, `M₂_μ₂`). -/
noncomputable def M₂ (k : Kinetics) (y : ℝ) : ℝ :=
  Function.invFunOn k.μ₂ (Ici 0) y

/-- A continuous function on `[0, ∞)` vanishing at `0` takes every value in `[0, sup)`. -/
private theorem exists_eq_of_lt_supGrowth {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (h0 : f 0 = 0) {y : ℝ} (hy : 0 ≤ y) (hlt : (y : EReal) < supGrowth f) :
    ∃ s, 0 ≤ s ∧ f s = y := by
  obtain ⟨⟨s, hs⟩, hs'⟩ := lt_iSup_iff.mp hlt
  have hys : y < f s := EReal.coe_lt_coe_iff.mp hs'
  have hs0 : (0 : ℝ) ≤ s := hs
  have hcont : ContinuousOn f (Icc 0 s) := hc.mono fun u hu ↦ hu.1
  obtain ⟨c, hc', hfc⟩ :=
    intermediate_value_Icc hs0 hcont (show y ∈ Icc (f 0) (f s) from ⟨by rw [h0]; exact hy, hys.le⟩)
  exact ⟨c, hc'.1, hfc⟩

/-- The slice `u ↦ g u s₂` of a function continuous on the closed orthant is continuous on
`[0, ∞)` for `s₂ ≥ 0`. -/
private theorem continuousOn_slice {g : ℝ → ℝ → ℝ} {s₂ : ℝ} (hs₂ : 0 ≤ s₂)
    (hg : ContinuousOn (Function.uncurry g) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))) :
    ContinuousOn (fun u ↦ g u s₂) (Ici 0) :=
  hg.comp (f := fun u : ℝ ↦ (u, s₂)) (by fun_prop) fun u hu ↦ Set.mk_mem_prod hu hs₂

/-- **Lemma 1 (first organism).** For `s₂ ≥ 0` and `0 ≤ y < μ₀(+∞, s₂)`, `M₀(y, s₂) ≥ 0` solves
`μ₀(M₀(y, s₂), s₂) = y`. -/
theorem μ₀_M₀ (k : Kinetics) {y s₂ : ℝ} (hs₂ : 0 ≤ s₂) (hy : 0 ≤ y)
    (hlt : (y : EReal) < supGrowth fun s₀ ↦ k.μ₀ s₀ s₂) :
    0 ≤ M₀ k y s₂ ∧ k.μ₀ (M₀ k y s₂) s₂ = y := by
  have hc : ContinuousOn (fun s₀ ↦ k.μ₀ s₀ s₂) (Ici 0) :=
    continuousOn_slice hs₂ k.continuousOn₀
  obtain ⟨s, hs, hfs⟩ := exists_eq_of_lt_supGrowth hc (k.zero₀_left s₂ hs₂) hy hlt
  exact Function.invFunOn_pos (f := fun s₀ ↦ k.μ₀ s₀ s₂) (s := Ici 0) ⟨s, hs, hfs⟩

/-- **Lemma 1 (first organism).** `M₀` inverts `μ₀` in its first argument: for `s₀ ≥ 0` and
`s₂ > 0`, `M₀(μ₀(s₀, s₂), s₂) = s₀`, since `μ₀(·, s₂)` is strictly increasing by H4. -/
theorem M₀_μ₀ (k : Kinetics) {s₀ s₂ : ℝ} (hs₀ : 0 ≤ s₀) (hs₂ : 0 < s₂) :
    M₀ k (k.μ₀ s₀ s₂) s₂ = s₀ := by
  have hmono : StrictMonoOn (fun u ↦ k.μ₀ u s₂) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuousOn_slice hs₂.le k.continuousOn₀) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    exact k.deriv₀_s₀ x s₂ hx hs₂
  exact hmono.injOn.leftInvOn_invFunOn hs₀

/-- **Lemma 1 (second organism).** For `s₂ ≥ 0` and `0 ≤ y < μ₁(+∞, s₂)`, `M₁(y, s₂) ≥ 0` solves
`μ₁(M₁(y, s₂), s₂) = y`. -/
theorem μ₁_M₁ (k : Kinetics) {y s₂ : ℝ} (hs₂ : 0 ≤ s₂) (hy : 0 ≤ y)
    (hlt : (y : EReal) < supGrowth fun s₁ ↦ k.μ₁ s₁ s₂) :
    0 ≤ M₁ k y s₂ ∧ k.μ₁ (M₁ k y s₂) s₂ = y := by
  have hc : ContinuousOn (fun s₁ ↦ k.μ₁ s₁ s₂) (Ici 0) :=
    continuousOn_slice hs₂ k.continuousOn₁
  obtain ⟨s, hs, hfs⟩ := exists_eq_of_lt_supGrowth hc (k.zero₁ s₂ hs₂) hy hlt
  exact Function.invFunOn_pos (f := fun s₁ ↦ k.μ₁ s₁ s₂) (s := Ici 0) ⟨s, hs, hfs⟩

/-- **Lemma 1 (second organism).** For `s₁ ≥ 0` and `s₂ > 0`, `M₁(μ₁(s₁, s₂), s₂) = s₁`, since
`μ₁(·, s₂)` is strictly increasing by H5. -/
theorem M₁_μ₁ (k : Kinetics) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 < s₂) :
    M₁ k (k.μ₁ s₁ s₂) s₂ = s₁ := by
  have hmono : StrictMonoOn (fun u ↦ k.μ₁ u s₂) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuousOn_slice hs₂.le k.continuousOn₁) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    exact k.deriv₁_s₁ x s₂ hx hs₂
  exact hmono.injOn.leftInvOn_invFunOn hs₁

/-- **Lemma 1 (hydrogenotroph).** For `0 ≤ y < μ₂(+∞)`, `M₂(y) ≥ 0` solves `μ₂(M₂(y)) = y`. -/
theorem μ₂_M₂ (k : Kinetics) {y : ℝ} (hy : 0 ≤ y) (hlt : (y : EReal) < supGrowth k.μ₂) :
    0 ≤ M₂ k y ∧ k.μ₂ (M₂ k y) = y := by
  obtain ⟨s, hs, hfs⟩ := exists_eq_of_lt_supGrowth k.continuousOn₂ k.zero₂ hy hlt
  exact Function.invFunOn_pos (f := k.μ₂) (s := Ici 0) ⟨s, hs, hfs⟩

/-- **Lemma 1 (hydrogenotroph).** For `s₂ ≥ 0`, `M₂(μ₂(s₂)) = s₂`, since `μ₂` is strictly
increasing by H6. -/
theorem M₂_μ₂ (k : Kinetics) {s₂ : ℝ} (hs₂ : 0 ≤ s₂) : M₂ k (k.μ₂ s₂) = s₂ := by
  have hmono : StrictMonoOn k.μ₂ (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) k.continuousOn₂ fun x hx ↦ ?_
    rw [interior_Ici] at hx
    exact k.deriv₂ x hx
  exact hmono.injOn.leftInvOn_invFunOn hs₂

/-! ### The functions `ψ`, `F₁`, `F₂`, `F₃` and `F₄` -/

/-- **`ψ(s₂, D)`**, equation (29): `M₀(D + a₀, s₂) + (M₁(D + a₁, s₂) + s₂) / (1 - ω)`. Meaningful
for `ω < 1` and `s₂` in the `window`; there the steady states of type `SS₂` are the solutions of
`ψ(s₂, D) = s₀ⁱⁿ` (equation (41)). -/
noncomputable def psi (k : Kinetics) (ω a₀ a₁ D s₂ : ℝ) : ℝ :=
  M₀ k (D + a₀) s₂ + (M₁ k (D + a₁) s₂ + s₂) / (1 - ω)

/-- **The window of admissible hydrogen concentrations** on which `ψ(·, D)` is defined: the
`s₂ ≥ 0` with `μ₀(+∞, s₂) > D + a₀` and `μ₁(+∞, s₂) > D + a₁`. By H7 it is an interval. When
`μ₀(+∞, ·)` and `μ₁(+∞, ·)` are continuous and strictly monotone (as for Monod growth) it is the
interval `(s₂⁰(D), s₂¹(D))` between the solutions of `μ₀(+∞, s₂⁰) = D + a₀` and
`μ₁(+∞, s₂¹) = D + a₁` of equation (28). -/
def window (k : Kinetics) (a₀ a₁ D : ℝ) : Set ℝ :=
  {s₂ | 0 ≤ s₂ ∧ ((D + a₀ : ℝ) : EReal) < supGrowth (fun s₀ ↦ k.μ₀ s₀ s₂) ∧
    ((D + a₁ : ℝ) : EReal) < supGrowth (fun s₁ ↦ k.μ₁ s₁ s₂)}

/-- **`I₁`**, equation (33): the dilution rates `D ≥ 0` for which the window is nonempty (the
source's `s₂⁰(D) < s₂¹(D)` when those exist, as in the description of `window`). -/
def I₁ (k : Kinetics) (a₀ a₁ : ℝ) : Set ℝ :=
  {D | 0 ≤ D ∧ (window k a₀ a₁ D).Nonempty}

/-- **`F₁(D)`**, equation (30): the infimum of `ψ(·, D)` on the window, `ψ(s̄₂(D), D)` under H8.
Meaningful for `ω < 1` and `D ∈ I₁`. -/
noncomputable def F₁ (k : Kinetics) (ω a₀ a₁ D : ℝ) : ℝ :=
  sInf (psi k ω a₀ a₁ D '' window k a₀ a₁ D)

/-- **`I₂`**, equation (34): the dilution rates `D ∈ I₁` for which the break-even hydrogen
concentration `M₂(D + a₂)` exists and lies in the window. -/
def I₂ (k : Kinetics) (a₀ a₁ a₂ : ℝ) : Set ℝ :=
  {D | D ∈ I₁ k a₀ a₁ ∧ ((D + a₂ : ℝ) : EReal) < supGrowth k.μ₂ ∧
    M₂ k (D + a₂) ∈ window k a₀ a₁ D}

/-- **`F₂(D) = ψ(M₂(D + a₂), D)`**, equation (31), for `D ∈ I₂`. -/
noncomputable def F₂ (k : Kinetics) (ω a₀ a₁ a₂ D : ℝ) : ℝ :=
  psi k ω a₀ a₁ D (M₂ k (D + a₂))

/-- **`F₃(D) = ∂ψ/∂s₂ (M₂(D + a₂), D)`**, equation (32), for `D ∈ I₂`. -/
noncomputable def F₃ (k : Kinetics) (ω a₀ a₁ a₂ D : ℝ) : ℝ :=
  deriv (psi k ω a₀ a₁ D) (M₂ k (D + a₂))

/-- **`I₃`**: the dilution rates `D ∈ I₂` with `F₃(D) < 0`. -/
def I₃ (k : Kinetics) (ω a₀ a₁ a₂ : ℝ) : Set ℝ :=
  {D | D ∈ I₂ k a₀ a₁ a₂ ∧ F₃ k ω a₀ a₁ a₂ D < 0}

/-- **Hypothesis H8:** `s̄₂` is the unique minimiser of `ψ(·, D)` on the window, with
`∂ψ/∂s₂ < 0` to its left and `> 0` to its right. -/
structure IsMinimiser (k : Kinetics) (ω a₀ a₁ D sbar : ℝ) : Prop where
  /-- The minimiser lies in the window. -/
  mem : sbar ∈ window k a₀ a₁ D
  /-- `ψ` is decreasing to the left of `s̄₂`. -/
  deriv_neg : ∀ s ∈ window k a₀ a₁ D, s < sbar → deriv (psi k ω a₀ a₁ D) s < 0
  /-- `ψ` is increasing to the right of `s̄₂`. -/
  deriv_pos : ∀ s ∈ window k a₀ a₁ D, sbar < s → 0 < deriv (psi k ω a₀ a₁ D) s

/-- **The `SS₂` steady state with hydrogen concentration `s₂`**, equation (42):
`s₀ = M₀(D + a₀, s₂)`, `s₁ = M₁(D + a₁, s₂)`, `x₀ = D (s₀ⁱⁿ - s₀) / (D + a₀)`,
`x₁ = D (s₀ⁱⁿ - s₀ - s₁) / (D + a₁)`, `x₂ = 0`. -/
noncomputable def ss2Point (k : Kinetics) (D a₀ a₁ s₀in s₂ : ℝ) : Fin 6 → ℝ :=
  ![D / (D + a₀) * (s₀in - M₀ k (D + a₀) s₂),
    D / (D + a₁) * (s₀in - M₀ k (D + a₀) s₂ - M₁ k (D + a₁) s₂), 0,
    M₀ k (D + a₀) s₂, M₁ k (D + a₁) s₂, s₂]

/-- **The `SS₃` steady state**, equations (43)–(44): at the break-even concentrations
`s₂ = M₂(D + a₂)`, `s₀ = M₀(D + a₀, s₂)`, `s₁ = M₁(D + a₁, s₂)`, with
`x₀ = D (s₀ⁱⁿ - s₀) / (D + a₀)`, `x₁ = D (s₀ⁱⁿ - s₀ - s₁) / (D + a₁)` and
`x₂ = D ((1 - ω) (s₀ⁱⁿ - s₀) - s₁ - s₂) / (D + a₂)`. -/
noncomputable def ss3Point (k : Kinetics) (ω D a₀ a₁ a₂ s₀in : ℝ) : Fin 6 → ℝ :=
  let s₂ := M₂ k (D + a₂)
  let s₀ := M₀ k (D + a₀) s₂
  let s₁ := M₁ k (D + a₁) s₂
  ![D / (D + a₀) * (s₀in - s₀), D / (D + a₁) * (s₀in - s₀ - s₁),
    D / (D + a₂) * ((1 - ω) * (s₀in - s₀) - s₁ - s₂), s₀, s₁, s₂]

section Components

variable (k : Kinetics) (ω D a₀ a₁ a₂ s₀in s₂ : ℝ)

@[simp] theorem ss2Point_zero :
    ss2Point k D a₀ a₁ s₀in s₂ 0 = D / (D + a₀) * (s₀in - M₀ k (D + a₀) s₂) := rfl

@[simp] theorem ss2Point_one :
    ss2Point k D a₀ a₁ s₀in s₂ 1 =
      D / (D + a₁) * (s₀in - M₀ k (D + a₀) s₂ - M₁ k (D + a₁) s₂) := rfl

@[simp] theorem ss2Point_two : ss2Point k D a₀ a₁ s₀in s₂ 2 = 0 := rfl

@[simp] theorem ss2Point_three : ss2Point k D a₀ a₁ s₀in s₂ 3 = M₀ k (D + a₀) s₂ := rfl

@[simp] theorem ss2Point_four : ss2Point k D a₀ a₁ s₀in s₂ 4 = M₁ k (D + a₁) s₂ := rfl

@[simp] theorem ss2Point_five : ss2Point k D a₀ a₁ s₀in s₂ 5 = s₂ := rfl

@[simp] theorem ss3Point_zero :
    ss3Point k ω D a₀ a₁ a₂ s₀in 0 =
      D / (D + a₀) * (s₀in - M₀ k (D + a₀) (M₂ k (D + a₂))) := rfl

@[simp] theorem ss3Point_one :
    ss3Point k ω D a₀ a₁ a₂ s₀in 1 =
      D / (D + a₁) * (s₀in - M₀ k (D + a₀) (M₂ k (D + a₂)) -
        M₁ k (D + a₁) (M₂ k (D + a₂))) := rfl

@[simp] theorem ss3Point_two :
    ss3Point k ω D a₀ a₁ a₂ s₀in 2 =
      D / (D + a₂) * ((1 - ω) * (s₀in - M₀ k (D + a₀) (M₂ k (D + a₂))) -
        M₁ k (D + a₁) (M₂ k (D + a₂)) - M₂ k (D + a₂)) := rfl

@[simp] theorem ss3Point_three :
    ss3Point k ω D a₀ a₁ a₂ s₀in 3 = M₀ k (D + a₀) (M₂ k (D + a₂)) := rfl

@[simp] theorem ss3Point_four :
    ss3Point k ω D a₀ a₁ a₂ s₀in 4 = M₁ k (D + a₁) (M₂ k (D + a₂)) := rfl

@[simp] theorem ss3Point_five : ss3Point k ω D a₀ a₁ a₂ s₀in 5 = M₂ k (D + a₂) := rfl

end Components

/-- **`F₄(D, s₀ⁱⁿ)`**, equation (49), for the model without maintenance (`aᵢ = 0`): the Routh–
Hurwitz quantity `f₁ f₂ - f₀` of the `SS₃` steady state, written with
`E = ∂μ₀/∂s₀`, `F = ∂μ₀/∂s₂`, `G = ∂μ₁/∂s₁`, `H = -∂μ₁/∂s₂` and `I = dμ₂/ds₂` at the steady
state, whose break-even concentrations are `s₂ = M₂(D)`, `s₀ = M₀(D, s₂)`, `s₁ = M₁(D, s₂)`, and
`x₀ = s₀ⁱⁿ - s₀`, `x₁ = s₀ⁱⁿ - s₀ - s₁`, `x₂ = (1 - ω) (s₀ⁱⁿ - s₀) - s₁ - s₂` (equation (48)):
`F₄ = (E I x₀ x₂ + (E (G + H) - (1 - ω) F G) x₀ x₁) f₂ +
(I x₂ + (G + H) x₁ + ω F x₀) G I x₁ x₂` with `f₂ = I x₂ + (G + H) x₁ + (E + ω F) x₀`. -/
noncomputable def F₄ (k : Kinetics) (ω D s₀in : ℝ) : ℝ :=
  let s₂ := M₂ k D
  let s₀ := M₀ k D s₂
  let s₁ := M₁ k D s₂
  let x₀ := s₀in - s₀
  let x₁ := s₀in - s₀ - s₁
  let x₂ := (1 - ω) * (s₀in - s₀) - s₁ - s₂
  let E := deriv (fun u ↦ k.μ₀ u s₂) s₀
  let F := deriv (fun u ↦ k.μ₀ s₀ u) s₂
  let G := deriv (fun u ↦ k.μ₁ u s₂) s₁
  let H := -deriv (fun u ↦ k.μ₁ s₁ u) s₂
  let I := deriv k.μ₂ s₂
  let f₂ := I * x₂ + (G + H) * x₁ + (E + ω * F) * x₀
  (E * I * x₀ * x₂ + (E * (G + H) - (1 - ω) * F * G) * x₀ * x₁) * f₂ +
    (I * x₂ + (G + H) * x₁ + ω * F * x₀) * G * I * x₁ * x₂

/-! ### The explicit steady states solve the steady-state equations -/

/-- **The steady-state equations**, (35)–(40): at a point with nonnegative substrate
concentrations, the vector field vanishes at `x` iff its six components do. -/
theorem vectorField_eq_zero_iff {k : Kinetics} {ω D a₀ a₁ a₂ s₀in : ℝ} {x : Fin 6 → ℝ}
    (h₃ : 0 ≤ x 3) (h₄ : 0 ≤ x 4) (h₅ : 0 ≤ x 5) :
    vectorField k ω D a₀ a₁ a₂ s₀in x = 0 ↔
      (k.μ₀ (x 3) (x 5) - D - a₀) * x 0 = 0 ∧ (k.μ₁ (x 4) (x 5) - D - a₁) * x 1 = 0 ∧
      (k.μ₂ (x 5) - D - a₂) * x 2 = 0 ∧ D * (s₀in - x 3) - k.μ₀ (x 3) (x 5) * x 0 = 0 ∧
      -D * x 4 + k.μ₀ (x 3) (x 5) * x 0 - k.μ₁ (x 4) (x 5) * x 1 = 0 ∧
      -D * x 5 + k.μ₁ (x 4) (x 5) * x 1 - ω * k.μ₀ (x 3) (x 5) * x 0 - k.μ₂ (x 5) * x 2 = 0 := by
  simp [vectorField, funext_iff, Fin.forall_fin_succ, max_eq_left h₃, max_eq_left h₄,
    max_eq_left h₅]

/-- **`ss2Point` satisfies equations (35)–(40).** If `D + a₀, D + a₁ > 0`, `ω ≠ 1`, `s₂` lies in
the window and `ψ(s₂, D) = s₀ⁱⁿ`, then the point `ss2Point` of equation (42) is a zero of the
vector field: the growth conditions `μ₀ = D + a₀` and `μ₁ = D + a₁` hold by `μ₀_M₀` and `μ₁_M₁`,
and `ψ(s₂, D) = s₀ⁱⁿ` is the hydrogen balance (C.2). -/
theorem vectorField_ss2Point (k : Kinetics) {ω D a₀ a₁ a₂ s₀in s₂ : ℝ} (hD₀ : 0 < D + a₀)
    (hD₁ : 0 < D + a₁) (hω : ω ≠ 1) (hs₂ : s₂ ∈ window k a₀ a₁ D)
    (hψ : psi k ω a₀ a₁ D s₂ = s₀in) :
    vectorField k ω D a₀ a₁ a₂ s₀in (ss2Point k D a₀ a₁ s₀in s₂) = 0 := by
  obtain ⟨hs, h₀, h₁⟩ := hs₂
  have e₀ := (μ₀_M₀ k hs hD₀.le h₀).2
  have e₁ := (μ₁_M₁ k hs hD₁.le h₁).2
  have n₀ := (μ₀_M₀ k hs hD₀.le h₀).1
  have n₁ := (μ₁_M₁ k hs hD₁.le h₁).1
  have hω' : (1 - ω) ≠ 0 := sub_ne_zero.mpr (Ne.symm hω)
  have hbal : (1 - ω) * (s₀in - M₀ k (D + a₀) s₂) = M₁ k (D + a₁) s₂ + s₂ := by
    unfold psi at hψ
    rw [← hψ]
    field_simp
    ring
  have hD₀' : D + a₀ ≠ 0 := hD₀.ne'
  have hD₁' : D + a₁ ≠ 0 := hD₁.ne'
  rw [vectorField_eq_zero_iff (by simpa using n₀) (by simpa using n₁) (by simpa using hs)]
  simp only [ss2Point_zero, ss2Point_one, ss2Point_two, ss2Point_three, ss2Point_four,
    ss2Point_five, e₀, e₁]
  refine ⟨by ring, by ring, by ring, ?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    linear_combination D * hbal

/-- **`ss3Point` satisfies equations (35)–(40).** If `D ∈ I₂` and `D + a₀, D + a₁, D + a₂ > 0`,
the point `ss3Point` of equations (43)–(44), built from the break-even concentrations
`s₂ = M₂(D + a₂)`, `s₀ = M₀(D + a₀, s₂)`, `s₁ = M₁(D + a₁, s₂)`, is a zero of the vector field
for every inflow concentration `s₀ⁱⁿ` and every `ω`. -/
theorem vectorField_ss3Point (k : Kinetics) {ω D a₀ a₁ a₂ s₀in : ℝ} (hD : D ∈ I₂ k a₀ a₁ a₂)
    (hD₀ : 0 < D + a₀) (hD₁ : 0 < D + a₁) (hD₂ : 0 < D + a₂) :
    vectorField k ω D a₀ a₁ a₂ s₀in (ss3Point k ω D a₀ a₁ a₂ s₀in) = 0 := by
  obtain ⟨-, h₂, hw⟩ := hD
  obtain ⟨hs, h₀, h₁⟩ := hw
  have e₂ := (μ₂_M₂ k hD₂.le h₂).2
  have e₀ := (μ₀_M₀ k hs hD₀.le h₀).2
  have e₁ := (μ₁_M₁ k hs hD₁.le h₁).2
  have n₀ := (μ₀_M₀ k hs hD₀.le h₀).1
  have n₁ := (μ₁_M₁ k hs hD₁.le h₁).1
  have hD₀' : D + a₀ ≠ 0 := hD₀.ne'
  have hD₁' : D + a₁ ≠ 0 := hD₁.ne'
  have hD₂' : D + a₂ ≠ 0 := hD₂.ne'
  rw [vectorField_eq_zero_iff (by simpa using n₀) (by simpa using n₁) (by simpa using hs)]
  simp only [ss3Point_zero, ss3Point_one, ss3Point_two, ss3Point_three, ss3Point_four,
    ss3Point_five, e₀, e₁, e₂]
  refine ⟨by ring, by ring, by ring, ?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

/-! ### Local stability -/

/-- **The Jacobian matrix** of a vector field `F` on `ι → ℝ` at `x`: the matrix of the
Fréchet derivative (zero if `F` is not differentiable at `x`). -/
noncomputable def jacobian {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → ℝ) → ι → ℝ)
    (x : ι → ℝ) : Matrix ι ι ℝ :=
  LinearMap.toMatrix' (fderiv ℝ F x : (ι → ℝ) →ₗ[ℝ] ι → ℝ)

/-- **Local stability of a steady state**, as in the source: every eigenvalue of the Jacobian
matrix at `x` has negative real part (the source's stability conditions are Routh–Hurwitz
conditions and eigenvalue signs). A steady state with an eigenvalue of real part zero is not
stable in this sense. -/
def IsLinearlyStable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → ℝ) → ι → ℝ)
    (x : ι → ℝ) : Prop :=
  (jacobian F x).IsHurwitz

/-- **Instability of a steady state**: some eigenvalue of the Jacobian matrix at `x` has positive
real part. -/
def IsLinearlyUnstable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → ℝ) → ι → ℝ)
    (x : ι → ℝ) : Prop :=
  ∃ μ ∈ spectrum ℂ ((jacobian F x).map (algebraMap ℝ ℂ)), 0 < μ.re

/-! ### Monod growth is an instance -/

namespace Monod

open MathlibExt.Biology.Dynamics.MichaelisMenten (mmRate mmRate_strictMono mmRate_lt tendsto_mmRate)
open Filter
open scoped Topology

/-- The Michaelis–Menten rate is positive for positive arguments. -/
theorem mmRate_pos {V K s : ℝ} (hV : 0 < V) (hK : 0 < K) (hs : 0 < s) :
    0 < mmRate V K s := by
  unfold mmRate; positivity

/-- The derivative of the Michaelis–Menten rate `V s / (K + s)` where `K + s ≠ 0`. -/
theorem hasDerivAt_mmRate {V K s : ℝ} (hs : K + s ≠ 0) :
    HasDerivAt (mmRate V K) (V * K / (K + s) ^ 2) s := by
  have h := ((hasDerivAt_id' s).const_mul V).div ((hasDerivAt_id' s).const_add K) hs
  exact h.congr_deriv (by ring)

/-- The Michaelis–Menten rate has a positive derivative where `K + s > 0`. -/
theorem deriv_mmRate_pos {V K s : ℝ} (hV : 0 < V) (hK : 0 < K) (hs : 0 < K + s) :
    0 < deriv (mmRate V K) s := by
  rw [(hasDerivAt_mmRate hs.ne').deriv]; positivity

/-- The Michaelis–Menten rate is `C¹` on `(-K, ∞)`. -/
theorem contDiffOn_mmRate (V K : ℝ) : ContDiffOn ℝ 1 (mmRate V K) (Ioi (-K)) := by
  unfold mmRate
  refine (contDiffOn_const.mul contDiffOn_id).div (contDiffOn_const.add contDiffOn_id) ?_
  intro u hu
  have hu' : -K < u := hu
  exact (show (0 : ℝ) < K + u by linarith).ne'

/-- The product-inhibition factor `s ↦ 1 / (1 + s / Kᵢ)` of the second organism's growth. -/
noncomputable def inhibition (Kᵢ s : ℝ) : ℝ := 1 / (1 + s / Kᵢ)

/-- The derivative of the inhibition factor where `1 + s / Kᵢ ≠ 0`. -/
theorem hasDerivAt_inhibition {Kᵢ s : ℝ} (hs : 1 + s / Kᵢ ≠ 0) :
    HasDerivAt (inhibition Kᵢ) (-(1 / Kᵢ) / (1 + s / Kᵢ) ^ 2) s := by
  have h : HasDerivAt (fun u : ℝ ↦ 1 + u / Kᵢ) (1 / Kᵢ) s :=
    ((hasDerivAt_id' s).div_const Kᵢ).const_add 1
  have h2 := h.inv hs
  have h3 : (fun u : ℝ ↦ 1 + u / Kᵢ)⁻¹ = inhibition Kᵢ := by
    ext u; simp [inhibition]
  rw [h3] at h2
  exact h2.congr_deriv (by ring)

/-- The inhibition factor is `C¹` on `(-Kᵢ, ∞)`. -/
theorem contDiffOn_inhibition {Kᵢ : ℝ} (hK : 0 < Kᵢ) :
    ContDiffOn ℝ 1 (inhibition Kᵢ) (Ioi (-Kᵢ)) := by
  unfold inhibition
  refine contDiffOn_const.div (contDiffOn_const.add (contDiffOn_id.div_const Kᵢ)) ?_
  intro u hu
  have hu' : -Kᵢ < u := hu
  have h1 : -1 < u / Kᵢ := by rw [lt_div_iff₀ hK]; linarith
  exact (show (0 : ℝ) < 1 + u / Kᵢ by linarith).ne'

/-- The inhibition factor is positive for `s ≥ 0`. -/
theorem inhibition_pos {Kᵢ s : ℝ} (hK : 0 < Kᵢ) (hs : 0 ≤ s) : 0 < inhibition Kᵢ s := by
  unfold inhibition; positivity

/-- The supremum of `s ↦ A s * c`, for `A` bounded above by `m` on `[0, ∞)` with
`A s → m` and `c ≥ 0`, is `m * c`. -/
theorem supGrowth_mul {A : ℝ → ℝ} {m c : ℝ} (hc : 0 ≤ c) (hbd : ∀ s, 0 ≤ s → A s ≤ m)
    (hlim : Tendsto A atTop (𝓝 m)) :
    supGrowth (fun s ↦ A s * c) = ((m * c : ℝ) : EReal) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp [supGrowth]
  apply le_antisymm
  · refine iSup_le fun s ↦ EReal.coe_le_coe_iff.mpr ?_
    exact mul_le_mul_of_nonneg_right (hbd s s.2) hc
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨x, hx1, hx2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    have hx : x < m * c := EReal.coe_lt_coe_iff.mp hx2
    obtain ⟨s, hs1, hs2⟩ := (((hlim.mul_const c).eventually (lt_mem_nhds hx)).and
      (eventually_ge_atTop 0)).exists
    have hle : ((A s * c : ℝ) : EReal) ≤ supGrowth (fun s ↦ A s * c) :=
      le_iSup_of_le ⟨s, hs2⟩ le_rfl
    exact absurd (lt_of_le_of_lt hle hx1) (not_lt.mpr (EReal.coe_le_coe_iff.mpr hs1.le))

/-- **Monod growth satisfies the hypotheses H1–H6** (hence H7). With positive constants, the growth
functions of the source's equation (23),
`μ₀(s₀, s₂) = m₀ s₀ / (K₀ + s₀) · s₂ / (L₀ + s₂)`,
`μ₁(s₁, s₂) = m₁ s₁ / (K₁ + s₁) · 1 / (1 + s₂ / Kᵢ)` and `μ₂(s₂) = m₂ s₂ / (K₂ + s₂)` form a
`Kinetics`: the class is not vacuous. -/
noncomputable def monodKinetics (m₀ K₀ L₀ m₁ K₁ Kᵢ m₂ K₂ : ℝ) (hm₀ : 0 < m₀)
    (hK₀ : 0 < K₀) (hL₀ : 0 < L₀) (hm₁ : 0 < m₁) (hK₁ : 0 < K₁) (hKᵢ : 0 < Kᵢ) (hm₂ : 0 < m₂)
    (hK₂ : 0 < K₂) : Kinetics where
  μ₀ s₀ s₂ := mmRate m₀ K₀ s₀ * mmRate 1 L₀ s₂
  μ₁ s₁ s₂ := mmRate m₁ K₁ s₁ * inhibition Kᵢ s₂
  μ₂ s₂ := mmRate m₂ K₂ s₂
  continuousOn₀ := by
    have h₁ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ mmRate m₀ K₀ p.1) (Ioi (-K₀) ×ˢ Ioi (-L₀)) :=
      (contDiffOn_mmRate m₀ K₀).comp contDiffOn_fst fun p hp ↦ hp.1
    have h₂ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ mmRate 1 L₀ p.2) (Ioi (-K₀) ×ˢ Ioi (-L₀)) :=
      (contDiffOn_mmRate 1 L₀).comp contDiffOn_snd fun p hp ↦ hp.2
    exact (h₁.mul h₂).continuousOn.mono
      (prod_mono (Ici_subset_Ioi.mpr (by linarith)) (Ici_subset_Ioi.mpr (by linarith)))
  continuousOn₁ := by
    have h₁ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ mmRate m₁ K₁ p.1) (Ioi (-K₁) ×ˢ Ioi (-Kᵢ)) :=
      (contDiffOn_mmRate m₁ K₁).comp contDiffOn_fst fun p hp ↦ hp.1
    have h₂ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ inhibition Kᵢ p.2) (Ioi (-K₁) ×ˢ Ioi (-Kᵢ)) :=
      (contDiffOn_inhibition hKᵢ).comp contDiffOn_snd fun p hp ↦ hp.2
    exact (h₁.mul h₂).continuousOn.mono
      (prod_mono (Ici_subset_Ioi.mpr (by linarith)) (Ici_subset_Ioi.mpr (by linarith)))
  continuousOn₂ := (contDiffOn_mmRate m₂ K₂).continuousOn.mono (Ici_subset_Ioi.mpr (by linarith))
  differentiableOn₀ := by
    have h₁ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ mmRate m₀ K₀ p.1) (Ioi (-K₀) ×ˢ Ioi (-L₀)) :=
      (contDiffOn_mmRate m₀ K₀).comp contDiffOn_fst fun p hp ↦ hp.1
    have h₂ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ mmRate 1 L₀ p.2) (Ioi (-K₀) ×ˢ Ioi (-L₀)) :=
      (contDiffOn_mmRate 1 L₀).comp contDiffOn_snd fun p hp ↦ hp.2
    exact ((h₁.mul h₂).differentiableOn one_ne_zero).mono
      (prod_mono (Ioi_subset_Ioi (by linarith)) (Ioi_subset_Ioi (by linarith)))
  differentiableOn₁ := by
    have h₁ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ mmRate m₁ K₁ p.1) (Ioi (-K₁) ×ˢ Ioi (-Kᵢ)) :=
      (contDiffOn_mmRate m₁ K₁).comp contDiffOn_fst fun p hp ↦ hp.1
    have h₂ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ inhibition Kᵢ p.2) (Ioi (-K₁) ×ˢ Ioi (-Kᵢ)) :=
      (contDiffOn_inhibition hKᵢ).comp contDiffOn_snd fun p hp ↦ hp.2
    exact ((h₁.mul h₂).differentiableOn one_ne_zero).mono
      (prod_mono (Ioi_subset_Ioi (by linarith)) (Ioi_subset_Ioi (by linarith)))
  differentiableOn₂ :=
    ((contDiffOn_mmRate m₂ K₂).differentiableOn one_ne_zero).mono
      (Ioi_subset_Ioi (by linarith))
  pos₀ _ _ h₀ h₂ := mul_pos (mmRate_pos hm₀ hK₀ h₀) (mmRate_pos one_pos hL₀ h₂)
  zero₀_left _ _ := by simp [mmRate]
  zero₀_right _ _ := by simp [mmRate]
  pos₁ _ _ h₁ h₂ := mul_pos (mmRate_pos hm₁ hK₁ h₁) (inhibition_pos hKᵢ h₂)
  zero₁ _ _ := by simp [mmRate]
  pos₂ _ h := mmRate_pos hm₂ hK₂ h
  zero₂ := by simp [mmRate]
  deriv₀_s₀ s₀ s₂ h₀ h₂ := by
    have h := (hasDerivAt_mmRate (V := m₀) (by linarith : 0 < K₀ + s₀).ne').mul_const
      (mmRate 1 L₀ s₂)
    rw [h.deriv]
    exact mul_pos (by positivity) (mmRate_pos one_pos hL₀ h₂)
  deriv₀_s₂ s₀ s₂ h₀ h₂ := by
    have h := (hasDerivAt_mmRate (V := 1) (by linarith : 0 < L₀ + s₂).ne').const_mul
      (mmRate m₀ K₀ s₀)
    rw [h.deriv]
    exact mul_pos (mmRate_pos hm₀ hK₀ h₀) (by positivity)
  deriv₁_s₁ s₁ s₂ h₁ h₂ := by
    have h := (hasDerivAt_mmRate (V := m₁) (by linarith : 0 < K₁ + s₁).ne').mul_const
      (inhibition Kᵢ s₂)
    rw [h.deriv]
    exact mul_pos (by positivity) (inhibition_pos hKᵢ h₂.le)
  deriv₁_s₂ s₁ s₂ h₁ h₂ := by
    have h := (hasDerivAt_inhibition (Kᵢ := Kᵢ) (by positivity : 0 < 1 + s₂ / Kᵢ).ne').const_mul
      (mmRate m₁ K₁ s₁)
    rw [h.deriv]
    exact mul_neg_of_pos_of_neg (mmRate_pos hm₁ hK₁ h₁)
      (div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity))
  deriv₂ _ h := deriv_mmRate_pos hm₂ hK₂ (by linarith)

end Monod

end Domains.Biology.Dynamics.ThreeTierChemostat
