/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace WantedExt.Biology.SEIRDropletFomiteWanted

open MeasureTheory Matrix

/-- Stage durations, inoculum lifetimes, shedding and uptake rates, and population size. -/
structure Parameters where
  τE : ℝ
  τA : ℝ
  τS : ℝ
  τD : ℝ
  τF : ℝ
  βA : ℝ
  βS : ℝ
  βD : ℝ
  βF : ℝ
  N : ℝ

/-- Positive durations and population size, with nonnegative transmission rates. -/
structure Admissible (p : Parameters) : Prop where
  τE_pos : 0 < p.τE
  τA_pos : 0 < p.τA
  τS_pos : 0 < p.τS
  τD_pos : 0 < p.τD
  τF_pos : 0 < p.τF
  βA_nonneg : 0 ≤ p.βA
  βS_nonneg : 0 ≤ p.βS
  βD_nonneg : 0 ≤ p.βD
  βF_nonneg : 0 ≤ p.βF
  N_pos : 0 < p.N

/-- The seven right-hand sides in order `(S, E, I_A, I_S, R, D, F)`, with `λ = βF mF F + βD mD D`:
`S' = -λ S`, `E' = λ S - E/τE`, `I_A' = E/τE - I_A/τA`, `I_S' = I_A/τA - I_S/τS`, `R' = I_S/τS`,
`D' = βA mA I_A + βS mS I_S - D/τD`, `F' = D/τD - F/τF`. Mask factors multiply the corresponding
rates; droplet loss feeds the fomite pool. -/
noncomputable def vectorField (p : Parameters) (mA mS mD mF : ℝ)
    (x : Fin 7 → ℝ) : Fin 7 → ℝ :=
  let pressure := p.βF * mF * x 6 + p.βD * mD * x 5
  ![-pressure * x 0,
    pressure * x 0 - x 1 / p.τE,
    x 1 / p.τE - x 2 / p.τA,
    x 2 / p.τA - x 3 / p.τS,
    x 3 / p.τS,
    p.βA * mA * x 2 + p.βS * mS * x 3 - x 5 / p.τD,
    x 5 / p.τD - x 6 / p.τF]

/-- The infected coordinates `(E, I_A, I_S, D, F)` of `vectorField`, with `S = N` and
`R = 0`. At infected state zero, the full state is `(N, 0, 0, 0, 0, 0, 0)`. -/
noncomputable def infectedField (p : Parameters) (mA mS mD mF : ℝ)
    (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let y := vectorField p mA mS mD mF ![p.N, x 0, x 1, x 2, 0, x 3, x 4]
  ![y 1, y 2, y 3, y 5, y 6]

/-- New host exposures at the fully susceptible state `S = N`, in infected-coordinate order
`(E, I_A, I_S, D, F)`: the only nonzero row is `E`, with `βD mD N` in column `D` and `βF mF N` in
column `F`. -/
noncomputable def newInfectionMatrix (p : Parameters) (mD mF : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, p.βD * mD * p.N, p.βF * mF * p.N;
    0, 0, 0, 0, 0;
    0, 0, 0, 0, 0;
    0, 0, 0, 0, 0;
    0, 0, 0, 0, 0]

/-- Transfers in order `(E, I_A, I_S, D, F)`: diagonal `1/τE, 1/τA, 1/τS, 1/τD, 1/τF`; off-diagonal
entries `-1/τE` at `(I_A, E)`, `-1/τA` at `(I_S, I_A)`, `-βA mA` at `(D, I_A)`, `-βS mS` at
`(D, I_S)` and `-1/τD` at `(F, D)`, all others zero. Only host exposures are new infections;
shedding belongs to this transfer matrix. -/
noncomputable def transitionMatrix (p : Parameters) (mA mS : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  !![1 / p.τE, 0, 0, 0, 0;
    -(1 / p.τE), 1 / p.τA, 0, 0, 0;
    0, -(1 / p.τA), 1 / p.τS, 0, 0;
    0, -(p.βA * mA), -(p.βS * mS), 1 / p.τD, 0;
    0, 0, 0, -(1 / p.τD), 1 / p.τF]

/-- The next-generation spectral radius, including the four mask factors. -/
noncomputable def reproductionNumber (p : Parameters) (mA mS mD mF : ℝ) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
    (newInfectionMatrix p mD mF) (transitionMatrix p mA mS)

/-- `βA τA + βS τS`, the unmasked inoculum shed by an individual passing through both infectious
stages. -/
noncomputable def sheddingPerCase (p : Parameters) : ℝ := p.βA * p.τA + p.βS * p.τS

/-- `μ = βD τD / (βD τD + βF τF)`, the droplet fraction of unmasked transmission. -/
noncomputable def dropletFraction (p : Parameters) : ℝ :=
  p.βD * p.τD / (p.βD * p.τD + p.βF * p.τF)

/-- The transfer-only history of one introduced exposed host, with no initial infectious
hosts or inoculum and no secondary exposures: setting both uptake factors to zero in
`vectorField` disables secondary infection. Coordinates are `(E, I_A, I_S, D, F)`. -/
def IsIntroducedCase (p : Parameters) (x : ℝ → Fin 5 → ℝ) : Prop :=
  x 0 = ![1, 0, 0, 0, 0] ∧
    ∀ t, 0 ≤ t → ∀ i,
      HasDerivAt (fun s => x s i) (infectedField p 1 1 0 0 (x t) i) t

/-- **SEIR with droplet and fomite inoculum.** The infected restriction of the seven
model equations in `vectorField` has derivative `newInfectionMatrix - transitionMatrix`
at the disease-free state `(N, 0, 0, 0, 0, 0, 0)`. Only host exposures are new infections;
progression, shedding, deposition and clearance are transfers. For this model,
the fully susceptible, unmasked reproduction number is
`(βD τD + βF τF) (βA τA + βS τS) N`. An introduced exposed host sheds
`βA τA + βS τS` units, all of which pass through the fomite pool; the integrated droplet
and fomite amounts are respectively `τD` and `τF` times this total.

Replacing every rate by its mask-scaled rate gives the masked spectral radius below. This masked
form, like the equal-shedding form `m (μ mD + (1 - μ) mF) R₀`, is obtained by substituting the
mask-scaled rates into the source's `R₀` and is not stated in the source.
Scaling all four transmission rates by a nonnegative lockdown factor `q` gives `q² R₀`.
For `μ = βD τD / (βD τD + βF τF)` in `(0, 1)`, the uptake rates and their ratio are
recovered from `R₀`; equal shedding factors `mA = mS = m` give
`m (μ mD + (1 - μ) mF) R₀`.

Durations and `N` are positive and finite real quantities; rates and mask factors are
nonnegative. Uptake reconstruction additionally requires positive total shedding and
`0 < μ < 1`, so its denominators are nonzero. No upper bound is imposed on `mF`.
The source assumes “N (large, ≫ R0)”: `N` is large and much greater than `R₀`.
Holding `S = N` in `infectedField` and the new-infection matrix implements this fully
susceptible approximation; no arbitrary numerical cutoff is imposed.

Source: R. O. J. H. Stutt, R. Retkute, M. Bradley, C. A. Gilligan and J. Colvin,
"A modelling framework to assess the likely effectiveness of facemasks in combination
with 'lock-down' in managing the COVID-19 pandemic", Proceedings of the Royal Society A
(2020), Section 2(b) and Table 1, https://doi.org/10.1098/rspa.2020.0376. -/
theorem_wanted reproductionNumber_eq (p : Parameters) (hp : Admissible p) :
    (∀ mA mS mD mF : ℝ, 0 ≤ mA → 0 ≤ mS → 0 ≤ mD → 0 ≤ mF →
      HasFDerivAt (infectedField p mA mS mD mF)
        (LinearMap.toContinuousLinearMap
          (Matrix.toLin' (newInfectionMatrix p mD mF - transitionMatrix p mA mS))) 0) ∧
    reproductionNumber p 1 1 1 1 =
      (p.βD * p.τD + p.βF * p.τF) * sheddingPerCase p * p.N ∧
    (∀ x : ℝ → Fin 5 → ℝ, IsIntroducedCase p x →
      (∀ i, IntegrableOn (fun t => x t i) (Set.Ici (0 : ℝ))) ∧
      (∫ t in Set.Ici (0 : ℝ), p.βA * x t 1 + p.βS * x t 2) = sheddingPerCase p ∧
      (∫ t in Set.Ici (0 : ℝ), x t 3 / p.τD) = sheddingPerCase p ∧
      (∫ t in Set.Ici (0 : ℝ), x t 4 / p.τF) = sheddingPerCase p ∧
      (∫ t in Set.Ici (0 : ℝ), x t 3) = p.τD * sheddingPerCase p ∧
      (∫ t in Set.Ici (0 : ℝ), x t 4) = p.τF * sheddingPerCase p) ∧
    (∀ mA mS mD mF : ℝ, 0 ≤ mA → 0 ≤ mS → 0 ≤ mD → 0 ≤ mF →
      reproductionNumber p mA mS mD mF =
        (p.βD * mD * p.τD + p.βF * mF * p.τF) *
          (p.βA * mA * p.τA + p.βS * mS * p.τS) * p.N) ∧
    (∀ q : ℝ, 0 ≤ q →
      reproductionNumber p q q q q = q ^ 2 * reproductionNumber p 1 1 1 1) ∧
    (∀ μ : ℝ, μ = dropletFraction p → 0 < μ → μ < 1 → 0 < sheddingPerCase p →
      p.βD = μ * reproductionNumber p 1 1 1 1 / (sheddingPerCase p * p.N * p.τD) ∧
      p.βF = (1 - μ) * reproductionNumber p 1 1 1 1 / (sheddingPerCase p * p.N * p.τF) ∧
      p.βD / p.βF = μ / (1 - μ) * (p.τF / p.τD) ∧
      ∀ m mD mF : ℝ, 0 ≤ m → 0 ≤ mD → 0 ≤ mF →
        reproductionNumber p m m mD mF =
          m * (μ * mD + (1 - μ) * mF) * reproductionNumber p 1 1 1 1)

end WantedExt.Biology.SEIRDropletFomiteWanted
