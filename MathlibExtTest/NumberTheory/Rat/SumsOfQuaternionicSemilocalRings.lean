/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Rat.SumsOfQuaternionicSemilocalRings

/-!
# Tests for Koenigsmann's Definition 7 and Remark 8
-/

set_option autoImplicit false

@[expose] public section

open scoped Pointwise

namespace SumsOfQuaternionicSemilocalRingsTest

open QuaternionAlgebra

/-- $T_{a,b}$ unfolds to $S_{a,b} + S_{a,b}$. -/
example (a b : ℚ) :
    Rat.reducedTraceSumSet a b = reducedTraceSet ℚ a b + reducedTraceSet ℚ a b := rfl

/-- $R^{[3]}_5 = T_{-1,-5} + T_{2,-5}$. -/
example : Rat.koenigsmannR3 5 = Rat.reducedTraceSumSet (-1) (-5) + Rat.reducedTraceSumSet 2 (-5) :=
  rfl

/-- $R^{[1]}_{p,q} = T_{-2p,q} + T_{2p,q}$. -/
example (p q : ℚ) :
    Rat.koenigsmannR1 p q = Rat.reducedTraceSumSet (-2 * p) q + Rat.reducedTraceSumSet (2 * p) q :=
  rfl

/-- $5 \notin T_{-1,-1}$, by Proposition 6. -/
example : (5 : ℚ) ∉ Rat.reducedTraceSumSet (-1) (-1) := by
  rw [Rat.reducedTraceSumSet_eq (by norm_num) (by norm_num)]
  rintro ⟨-, h⟩
  have := h ⟨by norm_num, by norm_num⟩
  norm_num at this

/-- Remark 8(a) with a bounded summand: $T_{-1,-1} + T_{2,3}$ contains every integer, although
$5 \notin T_{-1,-1}$. -/
example (m : ℤ) : (m : ℚ) ∈ Rat.reducedTraceSumSet (-1) (-1) + Rat.reducedTraceSumSet 2 3 := by
  rw [Rat.reducedTraceSumSet_add_reducedTraceSumSet (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  exact Rat.intCast_mem_integralAtPrimes _ m

/-- The real place is no restriction on a sum with an unbounded summand. -/
example (Δ₁ Δ₂ : Set Nat.Primes) :
    Rat.integralAtPrimes Δ₁ + (Rat.integralAtPrimes Δ₂ ∩ {t | True → t ∈ Set.Icc (-4) 4}) =
      Rat.integralAtPrimes (Δ₁ ∩ Δ₂) :=
  Rat.integralAtPrimes_add_integralAtPrimes_inter_Icc Δ₁ Δ₂ True

/-- $R^{[7]}_p$ for negative $p$. -/
example : Rat.koenigsmannR7 (-3) =
    Rat.integralAtPrimes
      (Rat.quaternionRamifiedPrimes (-1) (-(-3)) ∩ Rat.quaternionRamifiedPrimes (-2) (-3)) :=
  Rat.koenigsmannR7_eq (by norm_num)

/-- The form over places. -/
example : Rat.reducedTraceSumSet (-1) (-1) + Rat.reducedTraceSumSet 2 3 =
    ⋂ v ∈ Rat.quaternionNonsplitPlaces (-1) (-1) ∩ Rat.quaternionNonsplitPlaces 2 3,
      Rat.koenigsmannIntegralAtPlace v :=
  Rat.reducedTraceSumSet_add_reducedTraceSumSet_eq_iInter (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

#check @Rat.reducedTraceSumSet
#check @Rat.reducedTraceSumSet_eq
#check @Rat.koenigsmannR3
#check @Rat.koenigsmannR5
#check @Rat.koenigsmannR7
#check @Rat.koenigsmannR1
#check @Rat.integralAtPrimes_add_integralAtPrimes_inter_Icc
#check @Rat.reducedTraceSumSet_eq_of_pos
#check @Rat.reducedTraceSumSet_add_reducedTraceSumSet
#check @Rat.reducedTraceSumSet_add_reducedTraceSumSet_eq_iInter
#check @Rat.koenigsmannR3_eq
#check @Rat.koenigsmannR5_eq
#check @Rat.koenigsmannR7_eq
#check @Rat.koenigsmannR1_eq

/-- Remark 8(b) for $R^{[3]}$, with coefficients from $\mathbb{Z}$. -/
example : MetaMathlibExt.IsDiophantine (Int.castRingHom ℚ)
    {x : Fin 2 → ℚ | x 0 ≠ 0 ∧ x 1 ∈ Rat.koenigsmannR3 (x 0)} :=
  Rat.isDiophantine_koenigsmannR3

/-- Remark 8(b) for $R^{[1]}$. -/
example : MetaMathlibExt.IsDiophantine (Int.castRingHom ℚ)
    {x : Fin 3 → ℚ | x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 2 ∈ Rat.koenigsmannR1 (x 0) (x 1)} :=
  Rat.isDiophantine_koenigsmannR1

/-- The general form with the parameters as coordinates: the set of $(a, b, x)$ with
$x \in T_{a,b} + T_{1,1}$. -/
example : MetaMathlibExt.IsDiophantine (Int.castRingHom ℚ)
    {x : Fin 3 → ℚ | x 2 ∈ Rat.reducedTraceSumSet (x 0) (x 1) + Rat.reducedTraceSumSet 1 1} := by
  convert Rat.isDiophantine_setOf_mem_reducedTraceSumSet_add (k := 3) (MvPolynomial.X 2)
    (MvPolynomial.X 0) (MvPolynomial.X 1) 1 1 using 1
  ext x
  simp

/-- $0 = 2 - 2 + 2 - 2$, the reduced traces of four elements of norm $1$ (`1, -1, 1, -1`). -/
example (a b c d : ℚ) : (0 : ℚ) ∈ Rat.reducedTraceSumSet a b + Rat.reducedTraceSumSet c d :=
  Rat.mem_reducedTraceSumSet_add_reducedTraceSumSet_iff.2
    ⟨fun ij => ![![1, 0, 0, 0], ![-1, 0, 0, 0], ![1, 0, 0, 0], ![-1, 0, 0, 0]] ij.1 ij.2,
      by simp, fun i => by fin_cases i <;> simp⟩

#check @Rat.mem_reducedTraceSumSet_add_reducedTraceSumSet_iff
#check @Rat.isDiophantine_setOf_mem_reducedTraceSumSet_add
#check @Rat.isDiophantine_koenigsmannR3
#check @Rat.isDiophantine_koenigsmannR5
#check @Rat.isDiophantine_koenigsmannR7
#check @Rat.isDiophantine_koenigsmannR1

end SumsOfQuaternionicSemilocalRingsTest
