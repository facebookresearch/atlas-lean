/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import MathlibExt.Analysis.SpecialFunctions.Trigonometric.ArcsinQuotientDerivatives
public import MathlibExt.Analysis.SpecialFunctions.Trigonometric.CotangentLimit
public import MathlibExt.Analysis.SpecialFunctions.Trigonometric.HalfPeriodSineSumEven
public import MathlibExt.Analysis.SpecialFunctions.Trigonometric.CosineAlternatingIntegralLimit
public import MathlibExt.Analysis.SpecialFunctions.Trigonometric.CosinePowerAreaRecurrence
public import MathlibExt.Analysis.SpecialFunctions.Trigonometric.CosinePowerAreaDoubleFactorial
public import MathlibExt.Analysis.AreasBetweenCosinesTendstoCosPowAreaOfEven
public import MathlibExt.Analysis.AreasBetweenCosinesTendstoSumIntegralCosSubCosOddEven

namespace MetaMathlibExt

@[expose] public section

open Real Filter Topology

/-- **The area between cosine powers vanishes for exponent zero.** For natural numbers $n$ and
$k$, let $A_n(k) = \int_0^\pi |\cos^n x - \cos^n(kx)|\,dx$ be the area between $\cos^n x$ and
$\cos^n(kx)$ on $[0, \pi]$. Then $A_0(k) = 0$ for every natural number $k$, since both curves are
then the constant $1$.

Source: Muhammad Adam Dombrowski and Gregory Dresden, *Areas Between Cosines*,
Journal of Integer Sequences 28 (2025), Article 25.2.3, Eq. (1). -/
public theorem cosPowArea_zero_left (k : ℕ) : cosPowArea 0 k = 0 := by
  simp [cosPowArea]

/-- **The area between cosine powers vanishes at frequency one.** For natural numbers $n$ and $k$,
let $A_n(k) = \int_0^\pi |\cos^n x - \cos^n(kx)|\,dx$ be the area between $\cos^n x$ and
$\cos^n(kx)$ on $[0, \pi]$. Then $A_n(1) = 0$ for every natural number $n$, since the two curves
then coincide.

Source: Muhammad Adam Dombrowski and Gregory Dresden, *Areas Between Cosines*,
Journal of Integer Sequences 28 (2025), Article 25.2.3, Eq. (1). -/
public theorem cosPowArea_one_right (n : ℕ) : cosPowArea n 1 = 0 := by
  simp [cosPowArea]

end

end MetaMathlibExt
