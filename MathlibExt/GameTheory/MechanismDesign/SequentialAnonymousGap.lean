/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Basic
public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Reduction
public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Constant
public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Facts
public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.UpperBound
public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Theorem
public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.LowerBound
public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Laws
public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Sharp
public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Interfaces
public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.TriangularBridge

@[expose] public section

/-!
# Sequential posted pricing versus anonymous pricing (Jin, Lu, Tang and Xiao, Theorem 1)

For independent regular buyers of one item, the supremum of the ratio between the revenue of
the best sequential posted-price mechanism and the best anonymous price is
`C* = 2 + ∫₁^∞ (1 - e^{-Q(x)}) dx ≈ 2.62`. Here `isLUB_sequentialAnonymousRatios` states this
for the revenue formulas `seqRevenue` and `anonymousRevenue`; a later companion module on the
library benchmarks states it for the expected receipts of the library mechanisms
(`isLUB_benchmarkRatios`). Source: Jin, Lu, Tang and Xiao, *Tight revenue gaps among simple
mechanisms*, SIAM J. Comput., author version arXiv:1804.00480v2, §3.
-/
