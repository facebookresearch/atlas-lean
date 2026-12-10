/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# A counterexample to Szüsz and Volkmann's construction of normal numbers

Statements from John M. Campbell, *A Counterexample to a Purported Construction of Normal
Numbers*, Journal of Integer Sequences 29 (2026), Article 26.3.4.

The paper builds an integer sequence `h₂` (OEIS A380904) whose terms grow quadratically but carry
many trailing zeros, and a differentiable increasing interpolation `f` with `⌊f(n)⌋ = h₂(n)`,
`η(f) = 2` and `η(f') = 1`, where `η(h) = lim_{x → ∞} log h(x) / log x`. Szüsz and Volkmann's
Theorem 2 would make `0.h₂(1)h₂(2)…` normal; the paper shows it is not. Normality uses
`MetaMathlibExt.NormalNumber.IsNormalInBase`.

The definitions and the other proved statements are in
`MathlibExt.NumberTheory.Digits.SzuszVolkmannCounterexample`, which this module imports;
`MetaMathlibExt.tendsto_log_campbellF_div_log` is proved in
`MathlibExt.NumberTheory.Digits.SzuszVolkmannCounterexampleTendstoLogCampbellFDivLog`, which this
module also imports; `MetaMathlibExt.campbellH1_sum_and_y_relations` is proved in
`MathlibExt.NumberTheory.Digits.SzuszVolkmannCounterexampleCampbellH1SumAndYRelations`, which this
module also imports. The decimal nonnormality theorem is re-exported from
`MathlibExt.NumberTheory.Digits.CampbellNonnormality`. This module re-exports the proved statement
`MetaMathlibExt.tendsto_log_deriv_campbellF_div_log`, and any definitions that moved with it, from
`MathlibExt.NumberTheory.Digits.SzuszVolkmannCounterexampleTendstoLogDerivCampbellFDivLog`, along
with its other imports.
-/
module

public import MathlibExt.NumberTheory.Digits.CampbellNonnormality
public import MathlibExt.NumberTheory.Digits.SzuszVolkmannCounterexample
public import MathlibExt.NumberTheory.NormalNumber
public import MathlibExt.NumberTheory.Digits.SzuszVolkmannCounterexampleTendstoLogCampbellFDivLog
public import MathlibExt.NumberTheory.Digits.SzuszVolkmannCounterexampleCampbellH1SumAndYRelations
public import MathlibExt.NumberTheory.Digits.SzuszVolkmannCounterexampleTendstoLogDerivCampbellFDivLog
