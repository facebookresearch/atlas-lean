/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Optimization Problem 77a: 3D critical Bochner--Riesz exponent
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Optimization Problem 77a: 3D critical Bochner--Riesz exponent

Source: `optimizationproblems/constants/77a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`, SHA-256
`4d3b9040c85617f26f07d0b08b68a1d82afc5c936922328f166a6282c72bcf55`.

Mathlib's Fourier pair uses `exp (2 * π * I * ·)`, with a negative sign in
the forward transform and a positive sign in the inverse. The operator below
uses that paired normalization. It is dilation-equivalent to the source's
displayed `exp (I * x · ξ)` convention, so the `Lᵖ` boundedness range and
critical exponent are unchanged.
-/

open scoped ENNReal NNReal
open MeasureTheory

namespace MathlibExt.Analysis.BochnerRieszCriticalExponent3DWanted

/-- Euclidean physical and frequency space `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Complex-valued Schwartz functions on `ℝ³`. -/
abbrev Schwartz3 := SchwartzMap R3 ℂ

/-- The positive part `(1 - ‖ξ‖²)₊`. -/
noncomputable def radialCutoff (ξ : R3) : ℝ :=
  max (1 - ‖ξ‖ ^ 2) 0

/-- The frequency-side Bochner--Riesz multiplier applied to a Schwartz function. -/
noncomputable def bochnerRieszMultiplier
    (order : ℝ) (f : Schwartz3) (ξ : R3) : ℂ :=
  (Real.rpow (radialCutoff ξ) order : ℝ) *
    (SchwartzMap.fourierTransformCLM ℂ f) ξ

/-- The paired inverse Fourier transform of the Bochner--Riesz multiplier. -/
noncomputable def bochnerRiesz (order : ℝ) (f : Schwartz3) : R3 → ℂ :=
  FourierTransform.fourierInv (bochnerRieszMultiplier order f)

/-- The source restriction `λ > 0`. -/
def ValidOrder (order : ℝ) : Prop :=
  0 < order

/-- `λ₃,p = max {0, 3 |1/p - 1/2| - 1/2}`, including `p = ∞`. -/
noncomputable def criticalExponent (p : ENNReal) : ℝ :=
  max 0 (3 * |(p⁻¹).toReal - (1 / 2 : ℝ)| - (1 / 2 : ℝ))

/-- The concrete multiplier has a bounded extension to Mathlib's `Lᵖ(ℝ³)`. -/
def HasBoundedExtension (p : ENNReal) (hp : 1 ≤ p) (order : ℝ) : Prop :=
  letI : Fact (1 ≤ p) := ⟨hp⟩
  ValidOrder order ∧
    ∃ extension :
        Lp ℂ p (volume : Measure R3) →L[ℂ]
          Lp ℂ p (volume : Measure R3),
      ∀ f : Schwartz3,
        ∃ multiplier_integrable : Integrable (bochnerRieszMultiplier order f),
          ∃ output_mem : MemLp (bochnerRiesz order f) p (volume : Measure R3),
            extension (f.toLp p (volume : Measure R3)) =
              output_mem.toLp (bochnerRiesz order f)

/-- The full endpoint-aware three-dimensional Bochner--Riesz conjecture. -/
def bochnerRieszConjecture : Prop :=
  ∀ (p p' : ENNReal) (hp : 1 ≤ p),
    p.HolderConjugate p' →
      ∀ order : ℝ, criticalExponent p < order →
        HasBoundedExtension p hp order

/-- A symmetric range threshold `Γ` for which all required extensions are established. -/
def AdmissibleGamma (Γ : ENNReal) : Prop :=
  3 ≤ Γ ∧
    ∀ (p p' : ENNReal) (hp : 1 ≤ p),
      p.HolderConjugate p' →
        Γ ≤ max p p' →
          ∀ order : ℝ, criticalExponent p < order →
            HasBoundedExtension p hp order

/-- Admissible symmetric thresholds. -/
def admissibleGammas : Set ENNReal :=
  {Γ | AdmissibleGamma Γ}

/-- `C₇₇`, the infimum of all admissible thresholds `Γ ≥ 3`. -/
noncomputable def C77 : ENNReal :=
  sInf admissibleGammas

/-- The conjectured exact value. -/
def conjecturalValue : Prop :=
  C77 = 3

/-- The lower bound immediate from the threshold definition. -/
def establishedLowerBound : Prop :=
  3 ≤ C77

/-- Tomas's classical `TT*` upper row. -/
def historicalUpperBoundFive : Prop :=
  C77 ≤ 5

/-- Lee's previous best upper row. -/
def historicalUpperBoundTenThirds : Prop :=
  C77 ≤ (10 : ENNReal) / 3

/-- Wu's current upper row, later recovered by a different argument. -/
def currentUpperBoundThirteenFourths : Prop :=
  C77 ≤ (13 : ENNReal) / 4

/-- The frozen source's best established range. -/
def bestEstablishedRange : Prop :=
  (3 : ENNReal) ≤ C77 ∧ C77 ≤ 13 / 4

/--
Claimed to hold (unrefereed): Machine-checked strict-range Bochner-Riesz in every dimension implies the 3D
conjecture and C77 = 3; the other rows are weaker bounds or the definitional lower bound. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
This target is claimed to hold (unrefereed): Registered target bochnerRieszConjecture: Target: R^3, all 1 <= p <=
infinity, order > max(0, 3|1/p-1/2|-1/2): the multiplier (1-|xi|^2)_+^order has a bounded CLM
extension on L^p(R^3) agreeing on Schwartz functions; C77 = inf of thresholds = 3. Lean
bochner_riesz (n = 3) gives uniform L^p bounds on Schwartz f for every R > 0 and every p in [1,
infinity] in exactly this strict range; for p < infinity density gives the extension; for p =
infinity the critical order is 1 and order > 1 gives an L^1 kernel (convolution extension).
Fourier convention differs by dilation, covered by the all-R quantifier. Machine-checked
strict-range Bochner-Riesz in every dimension implies the 3D conjecture and C77 = 3; the other
rows are weaker bounds or the definitional lower bound. Replayed Lean uniform Bochner-Riesz
bounds on Schwartz functions for all R > 0, n >= 2, p in [1, infinity] in the strict range imply
the registered CLM-extension form (density for p < infinity; L^1 kernel for p = infinity, where
the critical order is 1). The formalization retains its documented-abstraction classification.
Source: OpenAI, Local smoothing for the Euclidean wave equation (25 Oct 2026), Theorem 10.1;
also family 078 Bochner-Riesz multipliers in three dimensions,
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for BochnerRieszCriticalExponent3D,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Andreas Maier, AI Morning Read,
https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Neal McBurnett (nealmcb),
independent replay of LocalSmoothing (theorem bochner_riesz),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Analysis/BochnerRieszCriticalExponent3D`.
-/
public theorem_wanted bochnerRieszConjecture_holds : bochnerRieszConjecture

/--
Claimed to hold (unrefereed): Machine-checked strict-range Bochner-Riesz in every dimension implies the 3D
conjecture and C77 = 3; the other rows are weaker bounds or the definitional lower bound. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
This target is claimed to hold (unrefereed): Registered target conjecturalValue: Target: R^3, all 1 <= p <= infinity,
order > max(0, 3|1/p-1/2|-1/2): the multiplier (1-|xi|^2)_+^order has a bounded CLM extension on
L^p(R^3) agreeing on Schwartz functions; C77 = inf of thresholds = 3. Lean bochner_riesz (n = 3)
gives uniform L^p bounds on Schwartz f for every R > 0 and every p in [1, infinity] in exactly
this strict range; for p < infinity density gives the extension; for p = infinity the critical
order is 1 and order > 1 gives an L^1 kernel (convolution extension). Fourier convention differs
by dilation, covered by the all-R quantifier. Machine-checked strict-range Bochner-Riesz in
every dimension implies the 3D conjecture and C77 = 3; the other rows are weaker bounds or the
definitional lower bound. Replayed Lean uniform Bochner-Riesz bounds on Schwartz functions for
all R > 0, n >= 2, p in [1, infinity] in the strict range imply the registered CLM-extension
form (density for p < infinity; L^1 kernel for p = infinity, where the critical order is 1). The
formalization retains its documented-abstraction classification. Source: OpenAI, Local smoothing
for the Euclidean wave equation (25 Oct 2026), Theorem 10.1; also family 078 Bochner-Riesz
multipliers in three dimensions,
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for BochnerRieszCriticalExponent3D,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Andreas Maier, AI Morning Read,
https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Neal McBurnett (nealmcb),
independent replay of LocalSmoothing (theorem bochner_riesz),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Analysis/BochnerRieszCriticalExponent3D`.
-/
public theorem_wanted conjecturalValue_holds : conjecturalValue

/--
Claimed to hold (unrefereed): Machine-checked strict-range Bochner-Riesz in every dimension implies the 3D
conjecture and C77 = 3; the other rows are weaker bounds or the definitional lower bound. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
This target is claimed to hold (unrefereed): Registered target establishedLowerBound: Target: R^3, all 1 <= p <= infinity,
order > max(0, 3|1/p-1/2|-1/2): the multiplier (1-|xi|^2)_+^order has a bounded CLM extension on
L^p(R^3) agreeing on Schwartz functions; C77 = inf of thresholds = 3. Lean bochner_riesz (n = 3)
gives uniform L^p bounds on Schwartz f for every R > 0 and every p in [1, infinity] in exactly
this strict range; for p < infinity density gives the extension; for p = infinity the critical
order is 1 and order > 1 gives an L^1 kernel (convolution extension). Fourier convention differs
by dilation, covered by the all-R quantifier. Machine-checked strict-range Bochner-Riesz in
every dimension implies the 3D conjecture and C77 = 3; the other rows are weaker bounds or the
definitional lower bound. Replayed Lean uniform Bochner-Riesz bounds on Schwartz functions for
all R > 0, n >= 2, p in [1, infinity] in the strict range imply the registered CLM-extension
form (density for p < infinity; L^1 kernel for p = infinity, where the critical order is 1). The
formalization retains its documented-abstraction classification. Source: OpenAI, Local smoothing
for the Euclidean wave equation (25 Oct 2026), Theorem 10.1; also family 078 Bochner-Riesz
multipliers in three dimensions,
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for BochnerRieszCriticalExponent3D,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Andreas Maier, AI Morning Read,
https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Neal McBurnett (nealmcb),
independent replay of LocalSmoothing (theorem bochner_riesz),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Analysis/BochnerRieszCriticalExponent3D`.
-/
public theorem_wanted establishedLowerBound_holds : establishedLowerBound

/--
Claimed to hold (unrefereed): Machine-checked strict-range Bochner-Riesz in every dimension implies the 3D
conjecture and C77 = 3; the other rows are weaker bounds or the definitional lower bound. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
This target is claimed to hold (unrefereed): Registered target historicalUpperBoundFive: Target: R^3, all 1 <= p <=
infinity, order > max(0, 3|1/p-1/2|-1/2): the multiplier (1-|xi|^2)_+^order has a bounded CLM
extension on L^p(R^3) agreeing on Schwartz functions; C77 = inf of thresholds = 3. Lean
bochner_riesz (n = 3) gives uniform L^p bounds on Schwartz f for every R > 0 and every p in [1,
infinity] in exactly this strict range; for p < infinity density gives the extension; for p =
infinity the critical order is 1 and order > 1 gives an L^1 kernel (convolution extension).
Fourier convention differs by dilation, covered by the all-R quantifier. Machine-checked
strict-range Bochner-Riesz in every dimension implies the 3D conjecture and C77 = 3; the other
rows are weaker bounds or the definitional lower bound. Replayed Lean uniform Bochner-Riesz
bounds on Schwartz functions for all R > 0, n >= 2, p in [1, infinity] in the strict range imply
the registered CLM-extension form (density for p < infinity; L^1 kernel for p = infinity, where
the critical order is 1). The formalization retains its documented-abstraction classification.
Source: OpenAI, Local smoothing for the Euclidean wave equation (25 Oct 2026), Theorem 10.1;
also family 078 Bochner-Riesz multipliers in three dimensions,
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for BochnerRieszCriticalExponent3D,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Andreas Maier, AI Morning Read,
https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Neal McBurnett (nealmcb),
independent replay of LocalSmoothing (theorem bochner_riesz),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Analysis/BochnerRieszCriticalExponent3D`.
-/
public theorem_wanted historicalUpperBoundFive_holds : historicalUpperBoundFive

/--
Claimed to hold (unrefereed): Machine-checked strict-range Bochner-Riesz in every dimension implies the 3D
conjecture and C77 = 3; the other rows are weaker bounds or the definitional lower bound. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
This target is claimed to hold (unrefereed): Registered target historicalUpperBoundTenThirds: Target: R^3, all 1 <= p <=
infinity, order > max(0, 3|1/p-1/2|-1/2): the multiplier (1-|xi|^2)_+^order has a bounded CLM
extension on L^p(R^3) agreeing on Schwartz functions; C77 = inf of thresholds = 3. Lean
bochner_riesz (n = 3) gives uniform L^p bounds on Schwartz f for every R > 0 and every p in [1,
infinity] in exactly this strict range; for p < infinity density gives the extension; for p =
infinity the critical order is 1 and order > 1 gives an L^1 kernel (convolution extension).
Fourier convention differs by dilation, covered by the all-R quantifier. Machine-checked
strict-range Bochner-Riesz in every dimension implies the 3D conjecture and C77 = 3; the other
rows are weaker bounds or the definitional lower bound. Replayed Lean uniform Bochner-Riesz
bounds on Schwartz functions for all R > 0, n >= 2, p in [1, infinity] in the strict range imply
the registered CLM-extension form (density for p < infinity; L^1 kernel for p = infinity, where
the critical order is 1). The formalization retains its documented-abstraction classification.
Source: OpenAI, Local smoothing for the Euclidean wave equation (25 Oct 2026), Theorem 10.1;
also family 078 Bochner-Riesz multipliers in three dimensions,
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for BochnerRieszCriticalExponent3D,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Andreas Maier, AI Morning Read,
https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Neal McBurnett (nealmcb),
independent replay of LocalSmoothing (theorem bochner_riesz),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Analysis/BochnerRieszCriticalExponent3D`.
-/
public theorem_wanted historicalUpperBoundTenThirds_holds : historicalUpperBoundTenThirds

/--
Claimed to hold (unrefereed): Machine-checked strict-range Bochner-Riesz in every dimension implies the 3D
conjecture and C77 = 3; the other rows are weaker bounds or the definitional lower bound. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
This target is claimed to hold (unrefereed): Registered target currentUpperBoundThirteenFourths: Target: R^3, all 1 <= p
<= infinity, order > max(0, 3|1/p-1/2|-1/2): the multiplier (1-|xi|^2)_+^order has a bounded CLM
extension on L^p(R^3) agreeing on Schwartz functions; C77 = inf of thresholds = 3. Lean
bochner_riesz (n = 3) gives uniform L^p bounds on Schwartz f for every R > 0 and every p in [1,
infinity] in exactly this strict range; for p < infinity density gives the extension; for p =
infinity the critical order is 1 and order > 1 gives an L^1 kernel (convolution extension).
Fourier convention differs by dilation, covered by the all-R quantifier. Machine-checked
strict-range Bochner-Riesz in every dimension implies the 3D conjecture and C77 = 3; the other
rows are weaker bounds or the definitional lower bound. Replayed Lean uniform Bochner-Riesz
bounds on Schwartz functions for all R > 0, n >= 2, p in [1, infinity] in the strict range imply
the registered CLM-extension form (density for p < infinity; L^1 kernel for p = infinity, where
the critical order is 1). The formalization retains its documented-abstraction classification.
Source: OpenAI, Local smoothing for the Euclidean wave equation (25 Oct 2026), Theorem 10.1;
also family 078 Bochner-Riesz multipliers in three dimensions,
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for BochnerRieszCriticalExponent3D,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Andreas Maier, AI Morning Read,
https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Neal McBurnett (nealmcb),
independent replay of LocalSmoothing (theorem bochner_riesz),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Analysis/BochnerRieszCriticalExponent3D`.
-/
public theorem_wanted currentUpperBoundThirteenFourths_holds : currentUpperBoundThirteenFourths

/--
Claimed to hold (unrefereed): Machine-checked strict-range Bochner-Riesz in every dimension implies the 3D
conjecture and C77 = 3; the other rows are weaker bounds or the definitional lower bound. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
This target is claimed to hold (unrefereed): Registered target bestEstablishedRange: Target: R^3, all 1 <= p <= infinity,
order > max(0, 3|1/p-1/2|-1/2): the multiplier (1-|xi|^2)_+^order has a bounded CLM extension on
L^p(R^3) agreeing on Schwartz functions; C77 = inf of thresholds = 3. Lean bochner_riesz (n = 3)
gives uniform L^p bounds on Schwartz f for every R > 0 and every p in [1, infinity] in exactly
this strict range; for p < infinity density gives the extension; for p = infinity the critical
order is 1 and order > 1 gives an L^1 kernel (convolution extension). Fourier convention differs
by dilation, covered by the all-R quantifier. Machine-checked strict-range Bochner-Riesz in
every dimension implies the 3D conjecture and C77 = 3; the other rows are weaker bounds or the
definitional lower bound. Replayed Lean uniform Bochner-Riesz bounds on Schwartz functions for
all R > 0, n >= 2, p in [1, infinity] in the strict range imply the registered CLM-extension
form (density for p < infinity; L^1 kernel for p = infinity, where the critical order is 1). The
formalization retains its documented-abstraction classification. Source: OpenAI, Local smoothing
for the Euclidean wave equation (25 Oct 2026), Theorem 10.1; also family 078 Bochner-Riesz
multipliers in three dimensions,
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for BochnerRieszCriticalExponent3D,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Andreas Maier, AI Morning Read,
https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Neal McBurnett (nealmcb),
independent replay of LocalSmoothing (theorem bochner_riesz),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Analysis/BochnerRieszCriticalExponent3D`.
-/
public theorem_wanted bestEstablishedRange_holds : bestEstablishedRange

end MathlibExt.Analysis.BochnerRieszCriticalExponent3DWanted
