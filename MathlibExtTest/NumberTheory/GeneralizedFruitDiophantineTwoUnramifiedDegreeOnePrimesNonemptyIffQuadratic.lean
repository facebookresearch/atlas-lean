/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedFruitDiophantineTwoUnramifiedDegreeOnePrimesNonemptyIffQuadratic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Int.Basic

/-!
# Tests for unramified degree-one primes above two in quadratic fields
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExtTest.NumberTheory.GeneralizedFruitDiophantineTwoUnramifiedDegreeOnePrimesNonemptyIffQuadratic

variable {K : Type*} [Field K] [NumberField K]

/-- For `t = 17 ≡ 1 mod 8`, the set `T_K` is nonempty. -/
example (hK : Module.finrank ℚ K = 2) (α : K) (hα : α ^ 2 = ((17 : ℤ) : K)) :
    (MetaMathlibExt.twoUnramifiedDegreeOnePrimes K).Nonempty :=
  (MetaMathlibExt.twoUnramifiedDegreeOnePrimes_nonempty_iff_quadratic 17
    (Nat.prime_iff_prime_int.mp (by decide)).squarefree (by norm_num) K hK α hα).mpr
    (by decide)

/-- For `t = -7 ≡ 1 mod 8`, the set `T_K` is nonempty. -/
example (hK : Module.finrank ℚ K = 2) (α : K) (hα : α ^ 2 = ((-7 : ℤ) : K)) :
    (MetaMathlibExt.twoUnramifiedDegreeOnePrimes K).Nonempty :=
  (MetaMathlibExt.twoUnramifiedDegreeOnePrimes_nonempty_iff_quadratic (-7)
    (Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree (by norm_num) K hK α hα).mpr
    (by decide)

/-- For `t = 5 ≢ 1 mod 8`, the set `T_K` is empty. -/
example (hK : Module.finrank ℚ K = 2) (α : K) (hα : α ^ 2 = ((5 : ℤ) : K)) :
    ¬ (MetaMathlibExt.twoUnramifiedDegreeOnePrimes K).Nonempty := by
  rw [MetaMathlibExt.twoUnramifiedDegreeOnePrimes_nonempty_iff_quadratic 5
    (Nat.prime_iff_prime_int.mp (by decide)).squarefree (by norm_num) K hK α hα]
  decide

/-- For `t = 3 ≢ 1 mod 8`, the set `T_K` is empty. -/
example (hK : Module.finrank ℚ K = 2) (α : K) (hα : α ^ 2 = ((3 : ℤ) : K)) :
    ¬ (MetaMathlibExt.twoUnramifiedDegreeOnePrimes K).Nonempty := by
  rw [MetaMathlibExt.twoUnramifiedDegreeOnePrimes_nonempty_iff_quadratic 3
    (Nat.prime_iff_prime_int.mp (by decide)).squarefree (by norm_num) K hK α hα]
  decide

/-- For even `t = 2 ≢ 1 mod 8`, the set `T_K` is empty. -/
example (hK : Module.finrank ℚ K = 2) (α : K) (hα : α ^ 2 = ((2 : ℤ) : K)) :
    ¬ (MetaMathlibExt.twoUnramifiedDegreeOnePrimes K).Nonempty := by
  rw [MetaMathlibExt.twoUnramifiedDegreeOnePrimes_nonempty_iff_quadratic 2
    (Nat.prime_iff_prime_int.mp (by decide)).squarefree (by norm_num) K hK α hα]
  decide

end MathlibExtTest.NumberTheory.GeneralizedFruitDiophantineTwoUnramifiedDegreeOnePrimesNonemptyIffQuadratic
