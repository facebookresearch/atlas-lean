/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Final-size relation for the age-of-infection model with arbitrary stage durations

Consider a newly invading infection in a closed, homogeneously mixing population of size `N`
with no demography, seeded at `t → -∞` by a vanishing number of infectives, with `S(t) → S₀`
as `t → -∞`. An individual infected at time `s` has, at infection age `τ ≥ 0`,
infectiousness `A(τ) ≥ 0`, so the force of infection on each susceptible at time `t` is

  `F(t) = (1/N) ∫_{-∞}^t A(t - s) ι(s) ds`,   `S'(t) = -F(t) S(t)`,

with incidence `ι(s) = -S'(s)` (`incidence`, `forceOfInfection`, `IsSolution`). The kernel `A`
may encode a latent stage, any number of distinct infectious stages and an isolation stage, each
with an arbitrary integrable duration distribution, and may vary between individuals (for
example super-spreaders) provided only its population average enters. The basic reproduction
number is `R₀ = ∫₀^∞ A(τ) dτ < ∞` (`R0`). This is the age-of-infection (Kermack–McKendrick)
model; writing the kernel as `a A`, with `a` the rate of contacts sufficient to transmit and
`A` the mean infectivity at infection age, gives the same model with `R₀ = a ∫₀^∞ A`.

With `S∞ = lim_{t→∞} S(t)`, the final-size relation holds exactly:

  `ln(S₀/S∞) = R₀ (S₀ - S∞)/N`   (`final_size_relation`, first conjunct).

The page's display form `ln(S(0)/S∞) = R₀ (S(0) - S∞)/N` is the approximation obtained by
neglecting the initial infectives' contribution. In particular, when `S₀ = N` the attack
fraction `Z = 1 - S∞/N` satisfies `1 - Z = e^{-R₀ Z}`, and that equation has a unique root
`Z ∈ (0, 1)` if and only if `R₀ > 1` (second conjunct). The `R₀ > 1` direction is the existing
`finalSizeRoot` API in `Domains.Biology.Epidemiology.EarlyEpidemicFinalSize`; the converse is
carried by the wanted statement. The relation is identical to the one for the SIR model with
exponentially distributed infectious periods, the proved
`MathlibExt.Biology.Epidemiology.SIR.IsSolution.final_size_eq`: given `R₀`, the expected
epidemic size does not depend on the distributions of latent and infectious periods. It can fail
under heterogeneous mixing (for example a core group), although it persists for a general class
of spatial contact structures.

The regularity hypotheses (positivity and antitonicity of `S` on all of `ℝ`, continuity and
integrability of `S'`, integrability of `A`, which also give measurability) are standard
regularity conditions that the planned page *Final size relation with arbitrary stage durations*
leaves implicit (Ma and Earn do not state continuity of `S'`); they justify the logarithmic
differentiation and Tonelli/Fubini steps of the derivation.

Sources: J. Ma and D. J. D. Earn, "Generality of the final size formula for an epidemic of a
newly invading infectious disease", Bull. Math. Biol. 68 (2006) 679–702,
https://doi.org/10.1007/s11538-005-9047-7; F. Brauer, "Mathematical epidemiology: past,
present, and future", Infect. Dis. Model. 2 (2017) 113–127, Section 5.1, Eqs. (4)–(5),
https://doi.org/10.1016/j.idm.2017.02.001; W. O. Kermack and A. G. McKendrick, "A contribution
to the mathematical theory of epidemics", Proc. R. Soc. Lond. A 115 (1927) 700–721,
https://doi.org/10.1098/rspa.1927.0118.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace WantedExt.Biology.Epidemiology.AgeOfInfectionFinalSizeWanted

open MeasureTheory Filter Set
open scoped Topology

/-- The basic reproduction number `R₀ = ∫₀^∞ A(τ) dτ`: the total infectiousness exerted by one
infected individual over its whole infection history (Ma and Earn 2006; Brauer 2017, §5.1).
Here `A` is any real function, and the integral is `0` when `A` is not integrable on `(0, ∞)`.
Ma and Earn define `R₀ = βT`, with `T` the mean infectious period (Section 6, Theorem 6.1), and
`R₀ = ∑ βᵢ Tᵢ` for `n` stages (Eq. (14)). -/
noncomputable def R0 (A : ℝ → ℝ) : ℝ :=
  ∫ τ in Ioi 0, A τ

/-- The incidence `ι(s) = -S'(s)`: new infections per unit time. -/
noncomputable def incidence (S : ℝ → ℝ) (s : ℝ) : ℝ :=
  -deriv S s

/-- The force of infection `F(t) = (1/N) ∫_{-∞}^t A(t - s) ι(s) ds` on each susceptible at time
`t`: the infectiousness-weighted past incidence, spread over the population of size `N`. -/
noncomputable def forceOfInfection (N : ℝ) (A S : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / N) * ∫ s in Iic t, A (t - s) * incidence S s

/-- `(A, S)` solves the age-of-infection (Kermack–McKendrick) model with population size `N`:
susceptibles are depleted at rate `S'(t) = -F(t) S(t)` for all times `t`. -/
structure IsSolution (N : ℝ) (A S : ℝ → ℝ) : Prop where
  /-- Susceptibles are infected at the force-of-infection rate. -/
  hasDerivAt_susceptible : ∀ t, HasDerivAt S (-forceOfInfection N A S t * S t) t

/-- **Final-size relation** (Ma and Earn 2006; Brauer 2017, §5.1, final size relation):
along a solution of the age-of-infection model in a population of size `N > 0` with
infectiousness `A(τ) ≥ 0` at infection ages `τ ≥ 0` and `R₀ < ∞`, positive antitone susceptibles
of continuous integrable derivative, `S(t) → S₀ > 0` as `t → -∞` and `S(t) → S∞ > 0` as `t → ∞`,
`ln(S₀/S∞) = R₀ (S₀ - S∞)/N`. Moreover, when `S₀ = N` the attack fraction `Z = 1 - S∞/N`
satisfies `1 - Z = e^{-R₀ Z}`, and that equation has a unique root in `(0, 1)` if and only
if `R₀ > 1`. Ma and Earn prove `Z = 1 - e^{-R₀ Z}` (Eq. (5), population normalised to 1) in the
limit of a vanishing initial number of infectives, with `R₀ = βT` (Theorem 6.1) and, for `n`
stages, `R₀ = ∑ βᵢ Tᵢ` (Theorem 7.1, Eq. (14)).

Sources: J. Ma and D. J. D. Earn, Bull. Math. Biol. 68 (2006) 679–702,
https://doi.org/10.1007/s11538-005-9047-7; F. Brauer, Infect. Dis. Model. 2 (2017) 113–127,
https://doi.org/10.1016/j.idm.2017.02.001. -/
theorem_wanted final_size_relation (N : ℝ) (A S : ℝ → ℝ) (hN : 0 < N)
    (hA_nonneg : ∀ τ, 0 ≤ τ → 0 ≤ A τ) (hA : IntegrableOn A (Ioi 0))
    (hsol : IsSolution N A S) (hS_pos : ∀ t, 0 < S t)
    (hS_anti : Antitone S) (hS_deriv : Continuous (deriv S))
    (hS_int : Integrable (deriv S))
    {S₀ Sinf : ℝ} (hS₀ : Tendsto S atBot (𝓝 S₀)) (hS₀pos : 0 < S₀)
    (hS : Tendsto S atTop (𝓝 Sinf)) (hSinf : 0 < Sinf) :
    Real.log (S₀ / Sinf) = R0 A * (S₀ - Sinf) / N ∧
      (S₀ = N →
        1 - (1 - Sinf / N) = Real.exp (-(R0 A * (1 - Sinf / N))) ∧
          ((∃! Z, 0 < Z ∧ Z < 1 ∧ 1 - Z = Real.exp (-(R0 A * Z))) ↔ 1 < R0 A))

end WantedExt.Biology.Epidemiology.AgeOfInfectionFinalSizeWanted
