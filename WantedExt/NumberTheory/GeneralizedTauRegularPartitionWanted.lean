/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ChooseAddModEqPrime
public import MathlibExt.NumberTheory.FourRegularPartitionParity
public import MathlibExt.NumberTheory.GeneralizedTau
public import MathlibExt.NumberTheory.GeneralizedTauPartitionSum
public import MathlibExt.NumberTheory.GeneralizedTauPentagonalVanishing
public import MathlibExt.NumberTheory.GeneralizedTauPrimeSquare
public import MathlibExt.NumberTheory.GeneralizedTauTwoMulPrime
public import MathlibExt.NumberTheory.NineRegularPartitionIteration
public import MathlibExt.NumberTheory.PartitionConvolutionModThree
public import MathlibExt.NumberTheory.RamanujanTauModNineteen
public import MathlibExt.NumberTheory.RamanujanTauModSeventeen
public import MathlibExt.NumberTheory.RamanujanTauModThree
public import MathlibExt.NumberTheory.GeneralizedTauRegularPartitionCardPrimeRegularModEqGeneralizedTauPred
public import MathlibExt.NumberTheory.GeneralizedTauCoprime
public import MathlibExt.NumberTheory.GeneralizedTauPrimePower
public import MathlibExt.NumberTheory.GeneralizedTauTwoMulPrimeAddOne
public import MathlibExt.NumberTheory.RamanujanTauModTwentyFive
public import MathlibExt.NumberTheory.RamanujanTauModSeven
public import MathlibExt.NumberTheory.GeneralizedTauRegularPartitionGeneralizedTauNegSuccModEqPartitionConvolution
public import MathlibExt.NumberTheory.GeneralizedTauRegularPartitionPartitionCompositionSumModEqZero
public import MathlibExt.NumberTheory.GeneralizedTauRegularPartitionCardTwentyfiveRegularModEqMulSigma
public import MathlibExt.NumberTheory.GeneralizedTauRegularPartitionCardNineRegularModEqSigma
public import MathlibExt.NumberTheory.GeneralizedTauRegularPartitionGeneralizedTauFourteenSixOddIndexModTwo
public import MathlibExt.NumberTheory.GeneralizedTauRegularPartition

/-!
# Regular partition functions and a generalized tau function

This module re-exports the proved statement `MetaMathlibExt.ramanujanTau_modEq_divisors_twentyfour`,
and any definitions that moved with it, from
`MathlibExt.NumberTheory.GeneralizedTauRegularPartition`, along with its other imports. The
source is S. Sriram and A. David Christopher, *Congruences Relating Regular Partition
Functions, a Generalized Tau Function, and Partition Function Weighted Composition Sums*,
INTEGERS 24 (2024), Article A39 (arXiv:2509.26559).

`generalizedTau k n` is the paper's `τ_k(n)`: `q ∏ (1 - q^m)^k = ∑ τ_k(n) q^n` (Definition 1.1),
built from Mathlib's `PowerSeries.pentagonalSeries ℤ = ∏ (1 - X^m)`, a unit of `ℤ⟦X⟧`, so that
negative `k` make sense. Ramanujan's `τ` is `generalizedTau 24`. The `t`-regular partition count
`R_t(n)` is `#(Nat.Partition.restricted n (¬ t ∣ ·))`, `p(n)` is `Fintype.card (Nat.Partition n)`,
and the generalized pentagonal numbers `(3r² ± r)/2` are Mathlib's `pentagonal r`, `r ∈ ℤ`.
-/
