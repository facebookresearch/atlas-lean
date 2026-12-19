/-
Copyright (c) 2025 Sphere Packing in Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sphere Packing in Lean contributors
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/MagicFunction/a/Eigenfunction.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; adapted the proof to the current Mathlib
API; moved `SchwartzMap.fourierCLE_fourierCLE_of_even` here from
`MathlibExt/Geometry/SpherePacking/MagicFunction/Dim8/a/Eigenfunction.lean`.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# The Fourier transform of an even Schwartz function

For an even Schwartz function `f` on a finite-dimensional real inner product space, applying the
Fourier transform twice gives back `f` (`SchwartzMap.fourierCLE_fourierCLE_of_even`).
-/

namespace SchwartzMap

/-- For even Schwartz `f`, applying the Fourier transform twice gives back `f`. -/
public lemma fourierCLE_fourierCLE_of_even {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (f : 𝓢(V, E)) (hf : Function.Even f) :
    FourierTransform.fourierCLE ℂ (SchwartzMap V E)
        (FourierTransform.fourierCLE ℂ (SchwartzMap V E) f) = f := by
  ext x
  simpa [hf x, Real.fourierInv_eq_fourier_neg, neg_neg, SchwartzMap.fourier_coe] using congrFun
    (f.continuous.fourierInv_fourier_eq f.integrable
      (by simpa [SchwartzMap.fourier_coe] using
        (FourierTransform.fourierCLE ℂ (SchwartzMap V E) f).integrable)) (-x)

end SchwartzMap
