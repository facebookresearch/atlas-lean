/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Ramanujan and a combinatorial identity involving harmonic numbers

Statements from Horst Alzer and Man Kam Kwong,
"Ramanujan and a Combinatorial Identity Involving Harmonic Numbers",
*Journal of Integer Sequences* 29 (2026), Article 26.4.8
(<https://cs.uwaterloo.ca/journals/JIS/VOL29/Alzer/alzer22.html>).
The publisher TeX at
<https://cs.uwaterloo.ca/journals/JIS/VOL29/Alzer/alzer22.tex>
is the source used for their formulas.
All of them are now proved in MathlibExt, and this module publicly imports the proved
modules under its original import path.

The diagonal uniqueness theorem, Ramanujan's binomial sine series and the Rung-Obaid
trigonometric identity are proved in `MathlibExt.NumberTheory.RamanujanHarmonicIdentity`,
`MathlibExt.NumberTheory.RamanujanBinomialSine` and `MathlibExt.NumberTheory.RungObaid`,
respectively.
The first shifted convolution (published Corollary 2) is proved in
`MathlibExt.NumberTheory.RamanujanShiftedHarmonicConvolution`.
The second shifted convolution (published Corollary 3) is proved in
`MathlibExt.NumberTheory.RamanujanHarmonicIdentitySumChooseSubChooseMulHarmonicEqAdd`.
Three other records from this paper are already proved in MathlibExt and
are not restated here: Theorem 1 is
`MetaMathlibExt.binomial_harmonic_convolution`; Lemma 2
is the third conjunct of `ramanujan_part1_ch9_entry33_zeta3integral_general`
in the namespace `MathlibExt.Analysis.Ramanujan.Part1Ch9.Entry33Zeta3integral`
(after unfolding `chapter9Entry33WeightedIntegrand`, and stronger:
it also proves integrability and holds at `n = 0`); and the final
theorem that `∑_{ν=2}^{n} H_ν` is not an integer is
`MetaMathlibExt.harmonic_partial_sum_not_int`.

Generalized binomial coefficients of a real top are Mathlib's `Ring.choose`.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import MathlibExt.NumberTheory.GouldReciprocalBinomial
public import MathlibExt.NumberTheory.RamanujanBinomialSine
public import MathlibExt.NumberTheory.RamanujanHarmonicIdentity
public import MathlibExt.NumberTheory.RamanujanShiftedHarmonicConvolution
public import MathlibExt.NumberTheory.RamanujanHarmonicIdentitySumChooseSubChooseMulHarmonicEqAdd
public import MathlibExt.NumberTheory.RungObaid
