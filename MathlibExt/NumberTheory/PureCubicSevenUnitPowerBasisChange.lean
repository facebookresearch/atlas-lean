/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Int.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A unit that generates the same integral subalgebra as the cube root of seven -/

namespace MetaMathlibExt
open Polynomial

private abbrev cubic {R : Type*} [CommRing R] (x : R) := x^3-12*x^2+6*x-1

/-- **A unit and the cube root of seven generate the same integral power order.**
For $t^3=7$ in characteristic zero, put $u=4+2t+t^2$. Its inverse is $2-t$, its rational
minimal polynomial is $X^3-12X^2+6X-1$, and the reverse substitution $t=-4+12u-u^2$
shows $\mathbb Z[u]=\mathbb Z[t]$. This concerns the cubic subfield.

Source: K. Conrad, [*The splitting field of $X^3-7$ over Q*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Qw7.pdf),
discussion after (1), p. 1, and Theorem 2, p. 2. -/
public theorem pure_cubic_seven_unit_power_basis_change {K : Type*} [Field K] [CharZero K]
    (t : K) (ht : t ^ 3 = 7) : let u := 4 + 2 * t + t ^ 2
    (2 - t) * u = 1 ∧ t = -4 + 12 * u - u ^ 2 ∧
    minpoly ℚ u = X ^ 3 - 12 * X ^ 2 + 6 * X - 1 ∧ Algebra.adjoin ℤ {u} = Algebra.adjoin ℤ {t} := by
  let u := 4+2*t+t^2
  have inv : (2-t)*u=1 := by dsimp [u]; linear_combination -ht
  have back : t= -4+12*u-u^2 := by dsimp [u]; linear_combination (t+4)*ht
  have root : cubic u=0 := by
    dsimp [cubic,u]; linear_combination (t^3+6*t^2+12*t+15)*ht
  have mon : (cubic (X:ℚ[X])).Monic := by dsimp [cubic]; monicity!
  have ir : Irreducible (cubic (X:ℚ[X])) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have D : (cubic (X:ℚ[X])).natDegree=3 := by dsimp [cubic]; compute_degree!
      rw [D]; decide
    · intro q Q; change (cubic (X:ℚ[X])).eval q=0 at Q
      have E : cubic q=0 := by simpa [cubic] using Q
      have I : IsIntegral ℤ q := by
        refine ⟨cubic (X:ℤ[X]),?_,?_⟩
        · dsimp [cubic]; monicity!
        · simpa [cubic,map_ofNat] using E
      obtain ⟨a,A⟩ := IsIntegrallyClosed.isIntegral_iff.mp I
      rw [eq_intCast] at A; rw [← A] at E
      have H : cubic a=0 := by dsimp [cubic] at E ⊢; exact_mod_cast E
      have J := congrArg (fun x : ℤ ↦ (x:ZMod 13)) H; dsimp only [cubic] at J; push_cast at J
      exact (show ∀ z : ZMod 13, cubic z≠0 by decide +kernel) a J
  have poly := minpoly.eq_of_irreducible_of_monic (x:=u) ir
    (by simpa [cubic,map_ofNat] using root) mon
  refine ⟨inv,back,poly.symm,le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)⟩
  · apply Set.singleton_subset_iff.mpr
    have H : t∈Algebra.adjoin ℤ ({t}:Set K) := Algebra.subset_adjoin (Set.mem_singleton t)
    let S := Algebra.adjoin ℤ ({t}:Set K)
    have four : (4:K)∈S := by exact_mod_cast S.intCast_mem 4
    have two : (2:K)∈S := by exact_mod_cast S.intCast_mem 2
    exact S.add_mem (S.add_mem four (S.mul_mem two H)) (S.pow_mem H 2)
  · apply Set.singleton_subset_iff.mpr
    have H : u∈Algebra.adjoin ℤ ({u}:Set K) := Algebra.subset_adjoin (Set.mem_singleton u)
    let S := Algebra.adjoin ℤ ({u}:Set K)
    have four : (4:K)∈S := by exact_mod_cast S.intCast_mem 4
    have dozen : (12:K)∈S := by exact_mod_cast S.intCast_mem 12
    change t∈S; rw [back]; exact S.sub_mem (S.add_mem (S.neg_mem four) (S.mul_mem dozen H))
      (S.pow_mem H 2)

end MetaMathlibExt
