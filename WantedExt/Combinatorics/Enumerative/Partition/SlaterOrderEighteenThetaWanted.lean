/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.NonicProduct
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanOneTwo
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanProductDifference
public import MathlibExt.Combinatorics.Enumerative.Partition.SlaterOrderEighteenThetaRamanujanThetaEtaQuotients
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanProductSum
public import MathlibExt.Combinatorics.Enumerative.Partition.SlaterOrderEighteenThetaSlaterOrderEighteenModularRelations
public import MathlibExt.Combinatorics.Enumerative.Partition.SlaterOrderEighteenThetaSlaterOrderEighteenNonicRelations

/-!
# Theta-function lemmas for the order-eighteen Rogers-Ramanujan-Slater relations

Statements from A. Vanitha, M. P. Chaudhary, and Madiha Khanum, *Modular Relations for the
Rogers-Ramanujan-Slater Type Functions of Order Eighteen with Applications to Partitions*,
INTEGERS 24 (2024), Article A103: Section 2 (Lemmas 1-5, classical identities quoted from
Berndt's *Ramanujan's Notebooks*) and the modular relations of Theorems 1 and 2. The theorem
`ramanujanTheta_eta_quotients` is proved in
`MathlibExt.Combinatorics.Enumerative.Partition.SlaterOrderEighteenThetaRamanujanThetaEtaQuotients`.
The theorem `slaterOrderEighteen_modular_relations` is proved in
`MathlibExt.Combinatorics.Enumerative.Partition.SlaterOrderEighteenThetaSlaterOrderEighteenModularRelations`.
The theorem `slaterOrderEighteen_nonic_relations` is proved in
`MathlibExt.Combinatorics.Enumerative.Partition.SlaterOrderEighteenThetaSlaterOrderEighteenNonicRelations`.

Ramanujan's notation, on the open unit disk `‖q‖ < 1`:
* `f(a, b) = ∑_{n ∈ ℤ} a^{n(n+1)/2} b^{n(n-1)/2}` is `ramanujanThetaRaw a b`;
* `φ(q) = f(q, q)`, `ψ(q) = f(q, q³)`, `f(-q) = f(-q, -q²)`;
* `χ(q) = (-q; q²)_∞` is `qPochhammerInfRaw (-q) (q ^ 2)`.
All raw sums and products converge on the disk (for `f(a, b)`, when `‖ab‖ < 1`), where they
equal the canonical values. Identities with a theta quotient are stated with the denominator
cleared; the cleared factor does not vanish on the disk.
-/

namespace MetaMathlibExt

@[expose] public section

open MetaMathlibExt.QPochhammer

end

end MetaMathlibExt
