/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.Set.Density
public import MathlibExt.NumberTheory.FermatNumberStrongPseudoprimeAddSub
public import MathlibExt.NumberTheory.FermatNumberStrongPseudoprimeTwoPow
public import MathlibExt.NumberTheory.FermatPseudoprimeBaseCount
public import MathlibExt.NumberTheory.FermatPseudoprimeBaseCountSquare
public import MathlibExt.NumberTheory.StrongPseudoprime
public import MathlibExt.NumberTheory.StrongPseudoprimeBaseCount
public import MathlibExt.NumberTheory.StrongPseudoprimePrimitivePart
public import MathlibExt.NumberTheory.StrongPseudoprimePrimitivePartPowers
public import MathlibExt.NumberTheory.StrongPseudoprimeZPowNeg
public import MathlibExt.NumberTheory.PseudoprimeBasesFermatNumbersFermatNumberStrongPseudoprimeBasesSubgroup
public import MathlibExt.NumberTheory.PseudoprimeBasesFermatNumbersDensity
public import MathlibExt.NumberTheory.PseudoprimeBasesFermatNumbers

/-!
# Pseudoprime bases and Fermat numbers

Results from Samuel S. Wagstaff, Jr., *Pseudoprimes and Fermat Numbers*, INTEGERS 24
(2024), Article A23. The paper's `F_n` (pseudoprime bases `1 ≤ b < n`) is written with
Mathlib's `Nat.FermatPsp`, and its `R_n` (strong pseudoprime bases `1 ≤ b < n`) with the
predicate `MetaMathlibExt.IsStrongPseudoprime` (`MathlibExt/NumberTheory/StrongPseudoprime.lean`),
which follows the paper's Congruences (2) and (3). Theorem 8
(`MetaMathlibExt.fermatNumber_strongPseudoprime_bases_subgroup`) is proved in
`MathlibExt.NumberTheory.PseudoprimeBasesFermatNumbersFermatNumberStrongPseudoprimeBasesSubgroup`.
This module re-exports the proved statement `MetaMathlibExt.strongPseudoprime_bases_subgroup_tfae`
from `MathlibExt.NumberTheory.PseudoprimeBasesFermatNumbers`, along with its other imports.
Theorems 1 and 9 (polynomial-time factoring algorithms) are not
stated; see the source audit table.
-/
