/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TraceIdealsAtAnInseparableResiduePrime

open Polynomial Algebra MetaMathlibExt

variable {F K L : Type*} [Field F] [Field K] [Field L] [Algebra F[X] K]
variable [IsFractionRing F[X] K] [Algebra K L] [Algebra F[X] L] [IsScalarTower F[X] K L]

example [CharP F 3] [CharP K 3] {a : F} (ha : ∀ b : F, b ^ 3 ≠ a) (x : L)
    (hx : x ^ 3 - (algebraMap F[X] L X) ^ (3 - 1 : ℕ) * x = algebraMap F[X] L (C a))
    (hg : Algebra.adjoin K {x} = ⊤) : integralClosure F[X] L = Algebra.adjoin F[X] {x} :=
  (inseparable_residue_normalization_and_trace (by decide : Nat.Prime 3) ha x hx hg).1

example [CharP F 3] [CharP K 3] {a : F} (ha : ∀ b : F, b ^ 3 ≠ a) (x : L)
    (hx : x ^ 3 - (algebraMap F[X] L X) ^ (3 - 1 : ℕ) * x = algebraMap F[X] L (C a))
    (hg : Algebra.adjoin K {x} = ⊤) : Algebra.trace K L (x ^ 2) = -(algebraMap F[X] K X) ^ 2 :=
  (inseparable_residue_normalization_and_trace (by decide : Nat.Prime 3) ha x hx hg).2.2.2.1
    2 (by decide)
