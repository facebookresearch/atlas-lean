/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositions
public import MathlibExt.Combinatorics.Enumerative.SymmetricPeakHeightBivariateGeneratingFunction
public import MathlibExt.Combinatorics.Enumerative.SymmetricPeakHeightClosedForm
public import MathlibExt.Combinatorics.Enumerative.SymmetricPeakHeightGeneratingFunction
public import MathlibExt.Combinatorics.Enumerative.SymmetricValleyDepthClosedForm
public import MathlibExt.Combinatorics.Enumerative.SymmetricValleyDepthGeneratingFunction
public import MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositionsSymmetricPeakCompositionsTrivariateGenFun
public import MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositionsIntegralSymmetricPeakValleyGeometric
public import MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositionsSymmetricValleyDepthSumCompositionsLength
public import MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositionsSymmetricValleyCompositionsTrivariateGenFun

/-!
# Heights of symmetric peaks and depths of symmetric valleys over compositions

Statements from Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the
Depths of Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026),
Article A65.

In a word `w₁ w₂ ⋯` of positive integers, a *symmetric peak* is a factor `a b a` with
`b > a`, of height `b - a`, and a *symmetric valley* is a factor `a b a` with `b < a`, of
depth `a - b`. These are the readings fixed by the paper's worked examples (the five
compositions of `5` and the fourteen compositions of `8` listed after Corollaries 1 and 2)
and by its Maple coefficient lists; the extracted text does not display the definitions.
`hsp(n)` (`dsv(n)`) sums the heights (depths) over all compositions of `n`, and
`hsp(n, k)` (`dsv(n, k)`) over those with exactly `k` parts.

The paper's geometric variables take values in `{1, 2, …}`; Mathlib's
`ProbabilityTheory.geometricMeasure` lives on `{0, 1, …}`. The shift does not change any
of the four statistics.

The trivariate generating function of Theorem 3 is proved in
`MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositionsSymmetricValleyCompositionsTrivariateGenFun`;
it uses the corrected reading recorded in its docstring and audit row. This module
re-exports it, together with any definitions that moved with it, from that module along
with its other imports.

The univariate generating function of `hsp(n)` in Lemma 1, (5) is proved in
`MathlibExt.Combinatorics.Enumerative.SymmetricPeakHeightGeneratingFunction`, and the bivariate
generating function of `hsp(n, k)` in Lemma 1 in
`MathlibExt.Combinatorics.Enumerative.SymmetricPeakHeightBivariateGeneratingFunction`.
The closed form of `hsp(n)` in Corollary 1, (6) is proved in
`MathlibExt.Combinatorics.Enumerative.SymmetricPeakHeightClosedForm`.
The trivariate generating function of Theorem 1, stated coefficientwise as a multivariate
power series, is proved in
`MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositionsSymmetricPeakCompositionsTrivariateGenFun`.
The statement over geometric random variables, `integral_symmetricPeakValley_geometric`, is
proved in
`MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositionsIntegralSymmetricPeakValleyGeometric`.
`symmetricValleyDepthSum_compositions_length` is proved in
`MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositionsSymmetricValleyDepthSumCompositionsLength`.

Not stated (see the source audit table): the bivariate part of Lemma 2 (false as
extracted), Theorem 2(b) (false as extracted) and the variances of Theorem 6 (false as printed in
the journal).
-/
