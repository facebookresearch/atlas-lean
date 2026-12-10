/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.NarayanaSequence
public import MathlibExt.NumberTheory.BinomialParitySum
public import MathlibExt.NumberTheory.BinomialParitySumFive
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.PadovanSequence
public import MathlibExt.NumberTheory.RunLengthTransformLinearRecurrence
public import MathlibExt.NumberTheory.BinomialModTwoRunLengthRunLengthTransformChooseAddSubSucc
public import MathlibExt.NumberTheory.BinomialParityDoubledRunLength
public import MathlibExt.NumberTheory.BinomialModTwoRunLengthPadovanThree
public import MathlibExt.NumberTheory.BinomialModTwoRunLengthRunLengthTransformChooseSevenMulSubPadovanFive
public import MathlibExt.NumberTheory.BinomialModTwoRunLengthRunLengthTransformChooseSubSixMulNarayanaCows

/-!
# Sums of products of binomial coefficients mod 2 as run length transforms

This module re-exports a proved statement from Narad Rampersad and Max Wiebe, *Sums of Products of
Binomial Coefficients Mod 2 and 2-Regular Sequences*, INTEGERS 24 (2024), Article A73
(arXiv:2309.04012), and any definitions that moved with it, from
`MathlibExt.NumberTheory.BinomialModTwoRunLengthRunLengthTransformChooseSubSixMulNarayanaCows`,
along with its other imports.

The paper studies `T(n) = ∑_{k=0}^{n} [binom(a₁n + a₂k, a₃n + a₄k) binom(n, k) mod 2]`. Each summand
is written `(binom(·, ·) * binom(n, k)) % 2` in `ℕ`. The run length transform of `S` sends `n` to
the product of `S(ℓ)` over the lengths `ℓ` of the maximal runs of `1`s in the binary expansion of
`n` (the paper's example `T(11) = S(1) S(2)`; its display writes a sum by mistake).
-/
