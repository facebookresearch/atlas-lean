/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.McKendrickVonFoerster
public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.CDF

/-!
# The decorated Kermack–McKendrick age-of-infection model

In the Kermack–McKendrick age-of-infection model, `n(t, a)` is the density at time `t` of the
individuals infected at time `t - a`, so that `a ≥ 0` is the age of infection, and `τ(a)` is the
mean rate at which an individual of age `a` causes new infections. With an initial fraction `x₀`
of infected individuals whose ages have the density `g`, the model is

`∂ₜ n + ∂ₐ n = 0`, `n(t, 0) = S(t) ∫_0^∞ n(t, a) τ(a) da`, `n(0, a) = x₀ g(a)`,
`S(t) = 1 - ∫_0^∞ n(t, a) da`.

The density counts every individual ever infected, not only the infectious ones, so the equation
has no recovery term. Compartments are recovered by *decorating* the age profile with a
life-cycle process: if `X(a)` is the compartment, in a finite set `𝒮`, of a typical individual
at age of infection `a`, and `p(a, i) = ℙ(X(a) = i)`, the size of compartment `i` at time `t` is
`n_i(t) = ∫_0^∞ n(t, a) p(a, i) da`.

For the SIR life cycle, which starts in `I` and jumps to `R` at rate `γ`,
`p(a, I) = e^{-γ a}` and `p(a, R) = 1 - e^{-γ a}` for `a ≥ 0`, and an individual that infects
at rate `β` while in `I` has `τ(a) = β e^{-γ a}`. The SIR results below show that `S`, `I = n_I`
and `R = n_R` then solve the Kermack–McKendrick SIR system `S' = -β I S`, `I' = β I S - γ I`,
`R' = γ I`. The source prints the last equation as `R' = -γ I` (its Eq. (2)); that sign is a
misprint, and the equation for `R` proved here (`IsSolution.hasDerivWithinAt_removed`) is the
corrected `R' = γ I`, a correction derived here, not taken from the source.

## Conventions

* A solution on `[0, T]` solves the transport equation along characteristics in the sense of
  `McKendrickVonFoerster.IsSolution`, with balance term `0`, initial profile `x₀ g` and inflow
  `S(t) ∫_0^∞ n(t, a) τ(a) da` at age `0`. The inflow is read at the times `0 < t ≤ T` only, so
  no compatibility condition is imposed at `(0, 0)`, and no value at a negative time or age is
  read.
* Lean reads the integral of a non-integrable function as `0`, so a solution asks `n(t, ·)` and
  `n(t, ·) τ` to be integrable on `(0, ∞)` at every time `t ∈ [0, T]`.
* The compartment sizes `compartmentSize n p t i` are defined for any family `p : ℝ → 𝒮 → ℝ`;
  `occupancy P X` is the family `p(a, i) = ℙ(X(a) = i)` of a process `X` under a measure `P`.
* The derivatives in the SIR case are taken within `[0, T]`, one-sided at the endpoints. The SIR
  results need only `0 ≤ γ` and `τ(a) = β e^{-γ a}` for `a ≥ 0`; the source takes `β, γ > 0`.
* The source's conditions on the parameters (`0 ≤ x₀ ≤ 1`, `g ≥ 0` with `∫_0^∞ g = 1`, `τ ≥ 0`
  with `∫_0^∞ τ < ∞`) are collected in `IsAdmissible`; only `IsAdmissible.integrableOn_g` and
  `IsSolution.susceptible_zero` assume them.

## Main definitions

* `susceptible n t`, `forceOfInfection τ n t` and `inflow τ n t`: the susceptible density
  `S(t)`, the force of infection `∫_0^∞ n(t, a) τ(a) da` and their product, the inflow at age
  `0`.
* `IsAdmissible x₀ g τ`: the conditions on the parameters.
* `IsSolution T x₀ g τ n`: `n` solves the age-of-infection model on `[0, T]`.
* `occupancy P X a i` and `compartmentSize n p t i`: `ℙ(X(a) = i)` and `n_i(t)`.
* `SIRCompartment`, `sirOccupancy γ` and `sirLifeCycle E`: the SIR compartments, the occupation
  probabilities `e^{-γ a}` and `1 - e^{-γ a}`, and the life-cycle process with jump time `E`.

## Main results

For a solution `n` on `[0, T]` (`IsSolution T x₀ g τ n`) and `S = susceptible n`:

* `IsSolution.eq_initial`, `IsSolution.eq_inflow`: `n(t, a) = x₀ g(a - t)` for `0 ≤ t ≤ T` and
  `t ≤ a`, and `n(t, a) = inflow τ n (t - a)` for `t ≤ T` and `0 ≤ a < t`.
* `IsSolution.susceptible_eq`: `S(t) = S(0) - ∫_0^t inflow τ n s ds` for `0 ≤ t ≤ T`.
* `IsSolution.hasDerivWithinAt_susceptible`, `IsSolution.hasDerivWithinAt_infective`,
  `IsSolution.hasDerivWithinAt_removed`: if `0 ≤ γ` and `τ(a) = β e^{-γ a}` for `a ≥ 0`, then
  `S` and the compartment sizes `I` and `R` of `sirOccupancy γ` satisfy `S' = -β S I`,
  `I' = β S I - γ I` and `R' = γ I` at every `t ∈ [0, T]`, with derivatives within `[0, T]`.

Other results:

* `susceptible_add_sum_compartmentSize`: `S(t) + ∑_i compartmentSize n p t i = 1` for a finite
  set of compartments, when `∑_i p(a, i) = 1` for every `a > 0` and every `a ↦ n(t, a) p(a, i)`
  is integrable on `(0, ∞)`.
* `occupancy_sirLifeCycle`: a measurable jump time with law `expMeasure γ`, `γ > 0`, gives the
  occupation probabilities `sirOccupancy γ a` at every age `a ≥ 0`.
* `isSolution_sir_comp_const_add`: if `n` solves the model on every `[0, T]`, `0 ≤ γ`,
  `τ(a) = β e^{-γ a}` for `a ≥ 0` and `t₀ > 0`, then `t ↦ (S, I, R)(t₀ + t)` solves
  `MathlibExt.Biology.Epidemiology.SIR.IsSolution β γ 1`.

## References

* F. Foutel-Rodier, F. Blanquart, P. Courau, P. Czuppon, J.-J. Duchamps, J. Gamblin,
  É. Kerdoncuff, R. Kulathinal, L. Régnier, L. Vuduc, A. Lambert and E. Schertzer, *From
  individual-based epidemic models to McKendrick–von Foerster PDEs: a guide to modeling and
  inferring COVID-19 dynamics*, J. Math. Biol. 85 (2022), article 43,
  doi:10.1007/s00285-022-01794-4, Section 1.2, Eqs. (1)–(3).
* W. O. Kermack and A. G. McKendrick, *A contribution to the mathematical theory of epidemics*,
  Proc. R. Soc. Lond. A 115 (1927), 700–721.
-/

@[expose] public section

open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Topology

namespace Domains.Biology.Epidemiology.DecoratedAgeOfInfection

/-- **Susceptible density.** `S(t) = 1 - ∫_0^∞ n(t, a) da` for the density `n(t, a)` of the
individuals infected at time `t - a`. Lean reads the integral of a non-integrable function as `0`.

Source: Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2, Eq. (1). -/
noncomputable def susceptible (n : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - ∫ a in Ioi 0, n t a

/-- **Force of infection.** `∫_0^∞ n(t, a) τ(a) da`, the rate of new infections per susceptible
at time `t` when an individual of age of infection `a` infects at mean rate `τ(a)`. Lean reads
the integral of a non-integrable function as `0`.

Source: Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2, Eq. (1). -/
noncomputable def forceOfInfection (τ : ℝ → ℝ) (n : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ a in Ioi 0, n t a * τ a

/-- **Inflow at age `0`.** `S(t) ∫_0^∞ n(t, a) τ(a) da`, the product of `susceptible n t` and
`forceOfInfection τ n t`: the density of newly infected individuals that the boundary condition
assigns to `n(t, 0)`.

Source: Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2, Eq. (1). -/
noncomputable def inflow (τ : ℝ → ℝ) (n : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  susceptible n t * forceOfInfection τ n t

/-- **Admissible parameters of the age-of-infection model.** The initial fraction of infected
individuals satisfies `0 ≤ x₀ ≤ 1`, their age density satisfies `g(a) ≥ 0` for `a ≥ 0` and
`∫_0^∞ g(a) da = 1`, and the infection rate satisfies `τ(a) ≥ 0` for `a ≥ 0` and is integrable
on `(0, ∞)`. Lean reads the integral of a non-integrable function as `0`.

Source: Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2, Eq. (1). -/
structure IsAdmissible (x₀ : ℝ) (g τ : ℝ → ℝ) : Prop where
  /-- The initial fraction of infected individuals is nonnegative. -/
  x₀_nonneg : 0 ≤ x₀
  /-- The initial fraction of infected individuals is at most `1`. -/
  x₀_le_one : x₀ ≤ 1
  /-- The initial age density is nonnegative. -/
  g_nonneg : ∀ a, 0 ≤ a → 0 ≤ g a
  /-- The initial age density has total mass `1`. -/
  integral_g : ∫ a in Ioi 0, g a = 1
  /-- The infection rate is nonnegative. -/
  τ_nonneg : ∀ a, 0 ≤ a → 0 ≤ τ a
  /-- The infection rate is integrable on `(0, ∞)`. -/
  integrableOn_τ : IntegrableOn τ (Ioi 0)

/-- **Solution of the Kermack–McKendrick age-of-infection model.** On `[0, T]`, with initial
fraction `x₀`, initial age density `g` and infection rate `τ`, the density `n(t, a)` satisfies

* `∂ₜ n + ∂ₐ n = 0` along characteristics, with `n(0, a) = x₀ g(a)` for `a ≥ 0` and
  `n(t, 0) = S(t) ∫_0^∞ n(t, a) τ(a) da` for `0 < t ≤ T`, where `S(t) = susceptible n t`, in
  the sense of `McKendrickVonFoerster.IsSolution` with balance term `0`;
* `a ↦ n(t, a)` and `a ↦ n(t, a) τ(a)` are integrable on `(0, ∞)` for every `t ∈ [0, T]`.

Values at negative times or ages are not read.

Source: Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2, Eq. (1). -/
structure IsSolution (T x₀ : ℝ) (g τ : ℝ → ℝ) (n : ℝ → ℝ → ℝ) : Prop where
  /-- The transport equation with its initial profile and its inflow at age `0`. -/
  transport : McKendrickVonFoerster.IsSolution T (fun _ _ => 0) (fun a => x₀ * g a)
    (inflow τ n) n
  /-- The age profile is integrable at every time of `[0, T]`. -/
  integrableOn : ∀ t, 0 ≤ t → t ≤ T → IntegrableOn (n t) (Ioi 0)
  /-- The infection pressure is integrable at every time of `[0, T]`. -/
  integrableOn_mul : ∀ t, 0 ≤ t → t ≤ T → IntegrableOn (fun a => n t a * τ a) (Ioi 0)

/-- **Occupation probability of a compartment.** `p(a, i) = ℙ(X(a) = i)`: the measure under `P`
(a probability when `P` is a probability measure) of the event that the life-cycle process `X`
is in compartment `i` at age of infection `a`.

Source: Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2, Eq. (3). -/
noncomputable def occupancy {Ω 𝒮 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → 𝒮) (a : ℝ) (i : 𝒮) : ℝ :=
  P.real {ω | X a ω = i}

/-- **Decorated compartment size.** `n_i(t) = ∫_0^∞ n(t, a) p(a, i) da`, the age profile `n(t, ·)`
integrated against the occupation probabilities `p(·, i)` of compartment `i`. Lean reads the
integral of a non-integrable function as `0`.

Source: Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2, Eq. (3). -/
noncomputable def compartmentSize {𝒮 : Type*} (n : ℝ → ℝ → ℝ) (p : ℝ → 𝒮 → ℝ) (t : ℝ)
    (i : 𝒮) : ℝ :=
  ∫ a in Ioi 0, n t a * p a i

/-- **Compartments of the SIR life cycle.** An infected individual is infective (`I`) or
removed (`R`).

Source: Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2. -/
inductive SIRCompartment
  /-- The infective compartment `I`. -/
  | infective
  /-- The removed compartment `R`. -/
  | removed
  deriving DecidableEq

instance : Fintype SIRCompartment where
  elems := {.infective, .removed}
  complete x := by cases x <;> simp

/-- **Occupation probabilities of the SIR life cycle.** `p(a, I) = e^{-γ a}` and
`p(a, R) = 1 - e^{-γ a}` for the removal rate `γ`.

Source: Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2. -/
noncomputable def sirOccupancy (γ a : ℝ) : SIRCompartment → ℝ
  | .infective => exp (-(γ * a))
  | .removed => 1 - exp (-(γ * a))

/-- **SIR life-cycle process.** The compartment at age of infection `a` of an individual whose
jump time from `I` to `R` is `E ω`: infective if `a < E ω`, removed otherwise.

Source: Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2. -/
noncomputable def sirLifeCycle {Ω : Type*} (E : Ω → ℝ) (a : ℝ) (ω : Ω) : SIRCompartment :=
  if a < E ω then .infective else .removed

section LifeCycle

variable {Ω 𝒮 : Type*} [MeasurableSpace Ω]

/-- **Occupation probabilities are nonnegative.** For every measure `P`, process `X`, age `a` and
compartment `i`, `0 ≤ occupancy P X a i`. -/
theorem occupancy_nonneg (P : Measure Ω) (X : ℝ → Ω → 𝒮) (a : ℝ) (i : 𝒮) :
    0 ≤ occupancy P X a i :=
  measureReal_nonneg

/-- **Occupation probabilities sum to `1`.** For a finite set of compartments `𝒮`, a probability
measure `P` and a process `X` whose events `{X(a) = i}` are measurable for every `i`,
`∑_i occupancy P X a i = 1`. -/
theorem sum_occupancy [Fintype 𝒮] (P : Measure Ω) [IsProbabilityMeasure P] {X : ℝ → Ω → 𝒮}
    {a : ℝ} (hX : ∀ i, MeasurableSet {ω | X a ω = i}) : ∑ i, occupancy P X a i = 1 := by
  have h := sum_measureReal_preimage_singleton (μ := P) (Finset.univ : Finset 𝒮) (f := X a)
    (fun y _ => hX y)
  rw [Finset.coe_univ, preimage_univ, probReal_univ] at h
  exact h

/-- **Compartment sizes add up to the age profile.** For a finite set of compartments `𝒮`, if
`∑_i p(a, i) = 1` for every age `a > 0` and `a ↦ n(t, a) p(a, i)` is integrable on `(0, ∞)` for
every `i`, then `∑_i compartmentSize n p t i = ∫_0^∞ n(t, a) da`. -/
theorem sum_compartmentSize [Fintype 𝒮] {n : ℝ → ℝ → ℝ} {p : ℝ → 𝒮 → ℝ} {t : ℝ}
    (hp : ∀ a, 0 < a → ∑ i, p a i = 1)
    (hint : ∀ i, IntegrableOn (fun a => n t a * p a i) (Ioi 0)) :
    ∑ i, compartmentSize n p t i = ∫ a in Ioi 0, n t a := by
  unfold compartmentSize
  rw [← integral_finsetSum _ (fun i _ => hint i)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun a ha => ?_)
  simp only [← Finset.mul_sum, hp a ha, mul_one]

/-- **Conservation of the population.** For a finite set of compartments `𝒮`, if
`∑_i p(a, i) = 1` for every age `a > 0` and `a ↦ n(t, a) p(a, i)` is integrable on `(0, ∞)` for
every `i`, then `susceptible n t + ∑_i compartmentSize n p t i = 1`.

Source: Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2. -/
theorem susceptible_add_sum_compartmentSize [Fintype 𝒮] {n : ℝ → ℝ → ℝ} {p : ℝ → 𝒮 → ℝ}
    {t : ℝ} (hp : ∀ a, 0 < a → ∑ i, p a i = 1)
    (hint : ∀ i, IntegrableOn (fun a => n t a * p a i) (Ioi 0)) :
    susceptible n t + ∑ i, compartmentSize n p t i = 1 := by
  rw [sum_compartmentSize hp hint, susceptible]
  ring

end LifeCycle

/-- Translation of an integral over a half-line. -/
private theorem setIntegral_Ioi_comp_add_right (F : ℝ → ℝ) (t : ℝ) :
    ∫ c in Ioi 0, F (c + t) = ∫ a in Ioi t, F a := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (μ := volume) (fun x => (Ioi t).indicator F x) t]
  congr 1
  ext c
  by_cases hc : 0 < c
  · simp [hc, show t < c + t by linarith]
  · simp [hc, show ¬ t < c + t by linarith]

/-- **A probability density has an integrable age density.** If `IsAdmissible x₀ g τ`, then `g`
is integrable on `(0, ∞)`. -/
theorem IsAdmissible.integrableOn_g {x₀ : ℝ} {g τ : ℝ → ℝ} (hA : IsAdmissible x₀ g τ) :
    IntegrableOn g (Ioi 0) :=
  Integrable.of_integral_ne_zero (by rw [hA.integral_g]; exact one_ne_zero)

namespace IsSolution

variable {T x₀ : ℝ} {g τ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}

/-- **Transport of the initial profile.** If `n` solves the age-of-infection model on `[0, T]`
with initial fraction `x₀`, initial age density `g` and infection rate `τ`, then
`n(t, a) = x₀ g(a - t)` for `0 ≤ t ≤ T` and `t ≤ a`.

Source: Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2. -/
theorem eq_initial (h : IsSolution T x₀ g τ n) {t a : ℝ} (ht : 0 ≤ t) (hT : t ≤ T)
    (hta : t ≤ a) : n t a = x₀ * g (a - t) := by
  have := h.transport.eq_initial_add_charIntegral ht hT hta
  simpa [McKendrickVonFoerster.charIntegral] using this

/-- **Transport of the inflow.** If `n` solves the age-of-infection model on `[0, T]` with
initial fraction `x₀`, initial age density `g` and infection rate `τ`, then
`n(t, a) = inflow τ n (t - a)`, the inflow at the infection time `t - a`, for `t ≤ T` and
`0 ≤ a < t`.

Source: Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2. -/
theorem eq_inflow (h : IsSolution T x₀ g τ n) {t a : ℝ} (hT : t ≤ T) (ha : 0 ≤ a)
    (hat : a < t) : n t a = inflow τ n (t - a) := by
  have := h.transport.eq_inflow_add_charIntegral hT ha hat
  simpa [McKendrickVonFoerster.charIntegral] using this

/-- **Weighted age profile.** If `n` solves the age-of-infection model on `[0, T]` with initial
fraction `x₀`, initial age density `g` and infection rate `τ`, `0 ≤ t ≤ T`, and
`a ↦ n(t, a) w(a)` is integrable on `(0, ∞)`, then
`∫_0^∞ n(t, a) w(a) da = ∫_0^t inflow τ n s · w(t - s) ds + ∫_0^∞ x₀ g(c) w(c + t) dc`. -/
theorem setIntegral_mul_eq (h : IsSolution T x₀ g τ n) {t : ℝ} (ht : 0 ≤ t) (hT : t ≤ T)
    {w : ℝ → ℝ} (hw : IntegrableOn (fun a => n t a * w a) (Ioi 0)) :
    ∫ a in Ioi 0, n t a * w a =
      (∫ s in 0..t, inflow τ n s * w (t - s)) + ∫ c in Ioi 0, x₀ * g c * w (c + t) := by
  conv_lhs => rw [← Ioc_union_Ioi_eq_Ioi ht]
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hw.mono_set Ioc_subset_Ioi_self) (hw.mono_set (Ioi_subset_Ioi ht))]
  congr 1
  · have h1 : ∫ a in Ioc 0 t, n t a * w a = ∫ a in Ioc 0 t, inflow τ n (t - a) * w a := by
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo (fun a ha => ?_)
      simp only [h.eq_inflow hT ha.1.le ha.2]
    rw [h1, ← intervalIntegral.integral_of_le ht]
    have h2 := intervalIntegral.integral_comp_sub_left
      (fun s => inflow τ n s * w (t - s)) (a := 0) (b := t) t
    simp only [sub_sub_cancel, sub_self, sub_zero] at h2
    exact h2
  · rw [← setIntegral_Ioi_comp_add_right (fun a => n t a * w a) t]
    refine setIntegral_congr_fun measurableSet_Ioi (fun c hc => ?_)
    simp only [h.eq_initial ht hT (by linarith [mem_Ioi.1 hc] : t ≤ c + t),
      add_sub_cancel_right]

/-- **Everyone ever infected.** If `n` solves the age-of-infection model on `[0, T]` with initial
fraction `x₀`, initial age density `g` and infection rate `τ`, and `0 ≤ t ≤ T`, then
`∫_0^∞ n(t, a) da = ∫_0^t inflow τ n s ds + ∫_0^∞ x₀ g(c) dc`. -/
theorem integral_eq (h : IsSolution T x₀ g τ n) {t : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    ∫ a in Ioi 0, n t a = (∫ s in 0..t, inflow τ n s) + ∫ c in Ioi 0, x₀ * g c := by
  have := h.setIntegral_mul_eq ht hT (w := fun _ => 1) (by simpa using h.integrableOn t ht hT)
  simpa using this

/-- **Susceptibles lose the inflow.** If `n` solves the age-of-infection model on `[0, T]` with
initial fraction `x₀`, initial age density `g` and infection rate `τ`, and `0 ≤ t ≤ T`, then
`susceptible n t = susceptible n 0 - ∫_0^t inflow τ n s ds`.

Source: Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2. -/
theorem susceptible_eq (h : IsSolution T x₀ g τ n) {t : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    susceptible n t = susceptible n 0 - ∫ s in 0..t, inflow τ n s := by
  have h0 := h.integral_eq le_rfl (ht.trans hT)
  have h1 := h.integral_eq ht hT
  simp only [intervalIntegral.integral_same, zero_add] at h0
  unfold susceptible
  rw [h1, h0]
  ring

/-- **Initial susceptibles.** If `n` solves the age-of-infection model on `[0, T]` with initial
fraction `x₀`, initial age density `g` and infection rate `τ`, the parameters are admissible
(`IsAdmissible x₀ g τ`) and `0 ≤ T`, then `susceptible n 0 = 1 - x₀`.

Source: Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2, Eq. (1). -/
theorem susceptible_zero (h : IsSolution T x₀ g τ n) (hA : IsAdmissible x₀ g τ) (hT : 0 ≤ T) :
    susceptible n 0 = 1 - x₀ := by
  have h0 := h.integral_eq le_rfl hT
  simp only [intervalIntegral.integral_same, zero_add, integral_const_mul, hA.integral_g,
    mul_one] at h0
  rw [susceptible, h0]

/-- **The inflow is locally integrable.** If `n` solves the age-of-infection model on `[0, T]`
with initial fraction `x₀`, initial age density `g` and infection rate `τ`, and `0 ≤ T`, then
`inflow τ n` is interval integrable on `[0, T]`. -/
theorem intervalIntegrable_inflow (h : IsSolution T x₀ g τ n) (hT : 0 ≤ T) :
    IntervalIntegrable (inflow τ n) volume 0 T := by
  have h1 : IntegrableOn (fun a => inflow τ n (T - a)) (Ioc 0 T) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact ((h.integrableOn T hT le_rfl).mono_set Ioo_subset_Ioi_self).congr_fun
      (fun a ha => h.eq_inflow le_rfl ha.1.le ha.2) measurableSet_Ioo
  have h2 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 h1).comp_sub_left T
  simp only [sub_sub_cancel, sub_zero, sub_self] at h2
  exact h2.symm

end IsSolution

section SIR

/-- Sum over the two SIR compartments. -/
private theorem sum_sirCompartment {M : Type*} [AddCommMonoid M] (f : SIRCompartment → M) :
    ∑ i, f i = f .infective + f .removed := by
  rw [show (Finset.univ : Finset SIRCompartment) = {.infective, .removed} from rfl,
    Finset.sum_pair (by decide)]

/-- **SIR occupation probabilities sum to `1`.** For every removal rate `γ` and age `a`,
`sirOccupancy γ a infective + sirOccupancy γ a removed = 1`, written as a sum over the two
compartments. -/
theorem sum_sirOccupancy (γ a : ℝ) : ∑ i, sirOccupancy γ a i = 1 := by
  rw [sum_sirCompartment]
  simp only [sirOccupancy]
  ring

/-- **Exponential jump time.** If the jump time `E` is measurable with law `expMeasure γ` under
the measure `P` (`P.map E = expMeasure γ`) for a rate `γ > 0`, then for every age `a ≥ 0` and
every compartment `i`, `occupancy P (sirLifeCycle E) a i = sirOccupancy γ a i`: the process is
in `I` with probability `e^{-γ a}` and in `R` with probability `1 - e^{-γ a}`.

Source: Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2. -/
theorem occupancy_sirLifeCycle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : Ω → ℝ}
    {γ : ℝ} (hγ : 0 < γ) (hE : Measurable E) (hlaw : P.map E = expMeasure γ) {a : ℝ}
    (ha : 0 ≤ a) (i : SIRCompartment) :
    occupancy P (sirLifeCycle E) a i = sirOccupancy γ a i := by
  have := isProbabilityMeasure_expMeasure hγ
  have hcdf := cdf_expMeasure_eq hγ a
  simp only [ha, ite_true, cdf_eq_real] at hcdf
  have hIic : P.real (E ⁻¹' Iic a) = 1 - exp (-(γ * a)) := by
    rw [← map_measureReal_apply hE measurableSet_Iic, hlaw, hcdf]
  have hIoi : P.real (E ⁻¹' Ioi a) = exp (-(γ * a)) := by
    rw [← map_measureReal_apply hE measurableSet_Ioi, hlaw, ← compl_Iic,
      measureReal_compl measurableSet_Iic, probReal_univ, hcdf]
    ring
  cases i
  · have hset : {ω | sirLifeCycle E a ω = .infective} = E ⁻¹' Ioi a := by
      ext ω
      simp [sirLifeCycle]
    rw [occupancy, hset, hIoi]
    rfl
  · have hset : {ω | sirLifeCycle E a ω = .removed} = E ⁻¹' Iic a := by
      ext ω
      simp [sirLifeCycle]
    rw [occupancy, hset, hIic]
    rfl

/-- **Integrable SIR compartments.** If `0 ≤ γ` and `a ↦ n(t, a)` is integrable on `(0, ∞)`, then
`a ↦ n(t, a) sirOccupancy γ a i` is integrable on `(0, ∞)` for every compartment `i`. -/
theorem integrableOn_mul_sirOccupancy {n : ℝ → ℝ → ℝ} {t γ : ℝ} (hγ : 0 ≤ γ)
    (hn : IntegrableOn (n t) (Ioi 0)) (i : SIRCompartment) :
    IntegrableOn (fun a => n t a * sirOccupancy γ a i) (Ioi 0) := by
  refine Integrable.mul_bdd (c := 1) hn ?_ ?_
  · cases i
    · exact (show Continuous fun a : ℝ => exp (-(γ * a)) by fun_prop).aestronglyMeasurable
    · exact (show Continuous fun a : ℝ => 1 - exp (-(γ * a)) by fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have h1 : exp (-(γ * a)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [mem_Ioi.1 ha])
    have h2 : 0 < exp (-(γ * a)) := exp_pos _
    cases i
    · simp only [sirOccupancy, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · simp only [sirOccupancy, Real.norm_eq_abs, abs_le]
      constructor <;> linarith

/-- **Force of infection of the SIR life cycle.** If `τ(a) = β e^{-γ a}` for every `a ≥ 0`, then
for every density `n` and time `t`, `∫_0^∞ n(t, a) τ(a) da = β I(t)` with
`I(t) = compartmentSize n (sirOccupancy γ) t infective`.

Source: Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2. -/
theorem forceOfInfection_eq {τ : ℝ → ℝ} {β γ : ℝ} (hτ : ∀ a, 0 ≤ a → τ a = β * exp (-(γ * a)))
    (n : ℝ → ℝ → ℝ) (t : ℝ) :
    forceOfInfection τ n t = β * compartmentSize n (sirOccupancy γ) t .infective := by
  unfold forceOfInfection compartmentSize
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun a ha => ?_)
  simp only [sirOccupancy, hτ a (le_of_lt ha)]
  ring

/-- **Conservation in the SIR case.** If `0 ≤ γ` and `a ↦ n(t, a)` is integrable on `(0, ∞)`,
then `susceptible n t + I(t) + R(t) = 1`, where `I(t)` and `R(t)` are the compartment sizes of
`sirOccupancy γ` at time `t` for the infective and the removed compartment.

Source: Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2. -/
theorem susceptible_add_infective_add_removed {n : ℝ → ℝ → ℝ} {t γ : ℝ} (hγ : 0 ≤ γ)
    (hn : IntegrableOn (n t) (Ioi 0)) :
    susceptible n t + compartmentSize n (sirOccupancy γ) t .infective +
      compartmentSize n (sirOccupancy γ) t .removed = 1 := by
  have h := susceptible_add_sum_compartmentSize (fun a _ => sum_sirOccupancy γ a)
    (integrableOn_mul_sirOccupancy hγ hn)
  rw [sum_sirCompartment] at h
  linarith

/-- Fundamental theorem of calculus on `[0, T]`. -/
private theorem hasDerivWithinAt_primitive {f : ℝ → ℝ} {T t : ℝ} (hf : ContinuousOn f (Icc 0 T))
    (ht : t ∈ Icc 0 T) : HasDerivWithinAt (fun s => ∫ u in 0..s, f u) (f t) (Icc 0 T) t := by
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (ContinuousOn.intervalIntegrable_of_Icc ht.1 (hf.mono (Icc_subset_Icc le_rfl ht.2)))
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)

namespace IsSolution

variable {T x₀ : ℝ} {g τ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}

/-- The infective compartment along a solution. -/
private theorem infective_eq (h : IsSolution T x₀ g τ n) {γ : ℝ} (hγ : 0 ≤ γ) {t : ℝ}
    (ht : 0 ≤ t) (hT : t ≤ T) :
    compartmentSize n (sirOccupancy γ) t .infective =
      exp (-(γ * t)) * ((∫ s in 0..t, inflow τ n s * exp (γ * s)) +
        ∫ c in Ioi 0, x₀ * g c * exp (-(γ * c))) := by
  have hw := integrableOn_mul_sirOccupancy hγ (h.integrableOn t ht hT) .infective
  simp only [sirOccupancy] at hw
  have key := h.setIntegral_mul_eq ht hT hw
  unfold compartmentSize
  simp only [sirOccupancy]
  rw [key, mul_add, ← intervalIntegral.integral_const_mul, ← integral_const_mul]
  congr 1
  · refine intervalIntegral.integral_congr (fun s _ => ?_)
    rw [show -(γ * (t - s)) = -(γ * t) + γ * s by ring, exp_add]
    ring
  · refine setIntegral_congr_fun measurableSet_Ioi (fun c _ => ?_)
    rw [show -(γ * (c + t)) = -(γ * t) + -(γ * c) by ring, exp_add]
    ring

/-- The inflow is continuous on `[0, T]` in the SIR case. -/
private theorem continuousOn_inflow (h : IsSolution T x₀ g τ n) {β γ : ℝ} (hγ : 0 ≤ γ)
    (hτ : ∀ a, 0 ≤ a → τ a = β * exp (-(γ * a))) (hT : 0 ≤ T) :
    ContinuousOn (inflow τ n) (Icc 0 T) := by
  have hb := h.intervalIntegrable_inflow hT
  have hu : uIcc 0 T = Icc 0 T := uIcc_of_le hT
  have hbI : IntegrableOn (inflow τ n) (uIcc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hb |>.mono_set hu.le
  have hP := intervalIntegral.continuousOn_primitive_interval hbI
  rw [hu] at hP
  have hq : IntervalIntegrable (fun s => inflow τ n s * exp (γ * s)) volume 0 T :=
    hb.mul_continuousOn (by fun_prop)
  have hqI : IntegrableOn (fun s => inflow τ n s * exp (γ * s)) (uIcc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hq |>.mono_set hu.le
  have hJ := intervalIntegral.continuousOn_primitive_interval hqI
  rw [hu] at hJ
  have hS : ContinuousOn (susceptible n) (Icc 0 T) :=
    (continuousOn_const.sub hP).congr (fun s hs => h.susceptible_eq hs.1 hs.2)
  have hI : ContinuousOn (fun s => compartmentSize n (sirOccupancy γ) s .infective)
      (Icc 0 T) :=
    ((show Continuous fun s : ℝ => exp (-(γ * s)) by fun_prop).continuousOn.mul
      (hJ.add continuousOn_const)).congr (fun s hs => h.infective_eq hγ hs.1 hs.2)
  have hm : ContinuousOn (fun s => β * susceptible n s *
      compartmentSize n (sirOccupancy γ) s .infective) (Icc 0 T) :=
    ((continuousOn_const (c := β)).mul hS).mul hI
  refine hm.congr (fun s _ => ?_)
  simp only [inflow, forceOfInfection_eq hτ]
  ring

/-- **Susceptible equation of the SIR case.** If `n` solves the age-of-infection model on
`[0, T]` with initial fraction `x₀`, initial age density `g` and infection rate `τ`, `0 ≤ γ`,
`τ(a) = β e^{-γ a}` for every `a ≥ 0`, and `t ∈ [0, T]`, then `S = susceptible n` has
derivative `-β S(t) I(t)` at `t` within `[0, T]`, where
`I(t) = compartmentSize n (sirOccupancy γ) t infective`.

Source: Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2, Eq. (2). -/
theorem hasDerivWithinAt_susceptible (h : IsSolution T x₀ g τ n) {β γ : ℝ} (hγ : 0 ≤ γ)
    (hτ : ∀ a, 0 ≤ a → τ a = β * exp (-(γ * a))) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (susceptible n)
      (-(β * susceptible n t * compartmentSize n (sirOccupancy γ) t .infective)) (Icc 0 T) t := by
  have hb := h.continuousOn_inflow hγ hτ (ht.1.trans ht.2)
  have hd := (hasDerivWithinAt_primitive hb ht).const_sub (susceptible n 0)
  refine (hd.congr_of_mem (fun s hs => h.susceptible_eq hs.1 hs.2) ht).congr_deriv ?_
  simp only [inflow, forceOfInfection_eq hτ]
  ring

/-- **Infective equation of the SIR case.** If `n` solves the age-of-infection model on `[0, T]`
with initial fraction `x₀`, initial age density `g` and infection rate `τ`, `0 ≤ γ`,
`τ(a) = β e^{-γ a}` for every `a ≥ 0`, and `t ∈ [0, T]`, then
`I(t) = compartmentSize n (sirOccupancy γ) t infective` has derivative `β S(t) I(t) - γ I(t)` at
`t` within `[0, T]`, where `S = susceptible n`.

Source: Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2, Eq. (2). -/
theorem hasDerivWithinAt_infective (h : IsSolution T x₀ g τ n) {β γ : ℝ} (hγ : 0 ≤ γ)
    (hτ : ∀ a, 0 ≤ a → τ a = β * exp (-(γ * a))) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => compartmentSize n (sirOccupancy γ) s .infective)
      (β * susceptible n t * compartmentSize n (sirOccupancy γ) t .infective -
        γ * compartmentSize n (sirOccupancy γ) t .infective) (Icc 0 T) t := by
  have hb := h.continuousOn_inflow hγ hτ (ht.1.trans ht.2)
  have hq : ContinuousOn (fun s => inflow τ n s * exp (γ * s)) (Icc 0 T) :=
    hb.mul (by fun_prop)
  have hE : HasDerivWithinAt (fun s : ℝ => exp (-(γ * s))) (exp (-(γ * t)) * -(γ * 1))
      (Icc 0 T) t :=
    ((hasDerivAt_id t).const_mul γ).neg.exp.hasDerivWithinAt
  have hd := hE.mul ((hasDerivWithinAt_primitive hq ht).add_const
    (∫ c in Ioi 0, x₀ * g c * exp (-(γ * c))))
  refine (hd.congr_of_mem (fun s hs => h.infective_eq hγ hs.1 hs.2) ht).congr_deriv ?_
  have hbt : inflow τ n t =
      β * susceptible n t * compartmentSize n (sirOccupancy γ) t .infective := by
    simp only [inflow, forceOfInfection_eq hτ]
    ring
  have hx : exp (-(γ * t)) * exp (γ * t) = 1 := by rw [← exp_add]; simp
  rw [hbt, h.infective_eq hγ ht.1 ht.2]
  generalize (∫ s in 0..t, inflow τ n s * exp (γ * s)) = J
  generalize (∫ c in Ioi 0, x₀ * g c * exp (-(γ * c))) = K
  linear_combination (β * susceptible n t * (exp (-(γ * t)) * (J + K))) * hx

/-- **Removed equation of the SIR case.** If `n` solves the age-of-infection model on `[0, T]`
with initial fraction `x₀`, initial age density `g` and infection rate `τ`, `0 ≤ γ`,
`τ(a) = β e^{-γ a}` for every `a ≥ 0`, and `t ∈ [0, T]`, then
`R(t) = compartmentSize n (sirOccupancy γ) t removed` has derivative `γ I(t)` at `t` within
`[0, T]`, where `I(t) = compartmentSize n (sirOccupancy γ) t infective`. The source's Eq. (2)
prints `-γ I`; the sign `+γ I` is a correction derived here.

Source: Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2, Eq. (2). -/
theorem hasDerivWithinAt_removed (h : IsSolution T x₀ g τ n) {β γ : ℝ} (hγ : 0 ≤ γ)
    (hτ : ∀ a, 0 ≤ a → τ a = β * exp (-(γ * a))) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => compartmentSize n (sirOccupancy γ) s .removed)
      (γ * compartmentSize n (sirOccupancy γ) t .infective) (Icc 0 T) t := by
  have hd := ((h.hasDerivWithinAt_susceptible hγ hτ ht).const_sub 1).sub
    (h.hasDerivWithinAt_infective hγ hτ ht)
  refine (hd.congr_of_mem (fun s hs => ?_) ht).congr_deriv (by ring)
  have := susceptible_add_infective_add_removed hγ (h.integrableOn s hs.1 hs.2)
  simp only [Pi.sub_apply]
  linarith

end IsSolution

/-- **The decorated model solves the Kermack–McKendrick SIR system.** If `n` solves the
age-of-infection model on `[0, T]` for every `T`, with initial fraction `x₀`, initial age density
`g` and infection rate `τ`, `0 ≤ γ`, `τ(a) = β e^{-γ a}` for every `a ≥ 0`, and `0 < t₀`, then
`t ↦ (S(t₀ + t), I(t₀ + t), R(t₀ + t))` solves the Kermack–McKendrick SIR system with
transmission rate `β`, removal rate `γ` and population size `1`, where `S = susceptible n` and
`I` and `R` are the compartment sizes of `sirOccupancy γ` for the infective and the removed
compartment. The shift by `t₀ > 0` makes every time `t ≥ 0` an interior time `t₀ + t > 0` of
the time intervals of the model. The source's Eq. (2) prints `R' = -γ I`; the sign `R' = γ I` is
a correction derived here.

Source: Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2, Eqs. (2)–(3). -/
theorem isSolution_sir_comp_const_add {x₀ : ℝ} {g τ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (h : ∀ T, IsSolution T x₀ g τ n) {β γ : ℝ} (hγ : 0 ≤ γ)
    (hτ : ∀ a, 0 ≤ a → τ a = β * exp (-(γ * a))) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    MathlibExt.Biology.Epidemiology.SIR.IsSolution β γ 1 (fun t => susceptible n (t₀ + t))
      (fun t => compartmentSize n (sirOccupancy γ) (t₀ + t) .infective)
      (fun t => compartmentSize n (sirOccupancy γ) (t₀ + t) .removed) where
  hasDerivAt_susceptible t ht := by
    have hd := ((h (t₀ + t + 1)).hasDerivWithinAt_susceptible hγ hτ (t := t₀ + t)
      ⟨by linarith, by linarith⟩).hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))
    rw [div_one]
    exact hd.comp_const_add t₀ t
  hasDerivAt_infected t ht := by
    have hd := ((h (t₀ + t + 1)).hasDerivWithinAt_infective hγ hτ (t := t₀ + t)
      ⟨by linarith, by linarith⟩).hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))
    rw [div_one]
    exact hd.comp_const_add t₀ t
  hasDerivAt_removed t ht := by
    have hd := ((h (t₀ + t + 1)).hasDerivWithinAt_removed hγ hτ (t := t₀ + t)
      ⟨by linarith, by linarith⟩).hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))
    exact hd.comp_const_add t₀ t

end SIR

end Domains.Biology.Epidemiology.DecoratedAgeOfInfection
