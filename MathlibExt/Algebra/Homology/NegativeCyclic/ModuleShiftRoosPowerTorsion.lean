/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.ModuleShiftRoosScalarRegularity

/-!
# Actual power torsion and vanishing obstructions of the shift Roos cokernel

For a ring $R$, an $R$-module $M$, and the original direct-sum shift
tower, the actual native coefficient class $r_m$ has the same scalar
annihilator as $m$. In particular every power $a^n$ kills $r_m$ exactly
when it kills the original module coefficient.

A nonzero coefficient with power torsion gives an explicit nonzero
power-torsion class in the native Roos cokernel. If that actual cokernel
is zero, the original coefficient module must be zero; a nontrivial
coefficient module therefore gives an actual nonzero cokernel obstruction.
No derived-limit vanishing or nonzero-class assumption is used.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CochainComplex.NegativeCyclic

variable (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]

local notation "T" => moduleDirectSumShiftTower R M
local notation "L" => sequentialLimOne T

/-- **Exact original power annihilator of an actual native Roos class.**

For every $a\in R$, $n\in\mathbb N$, and $m\in M$, the actual class
satisfies $a^nr_m=0$ exactly when $a^nm=0$ in the original coefficient
module. The statement includes exponent zero.

Source: derived here. -/
theorem moduleShiftRoosClass_pow_smul_eq_zero_iff (a : R) (n : ℕ) (m : M) :
    a ^ n • moduleDirectSumShiftRoosClass R M m = 0 ↔ a ^ n • m = 0 :=
  moduleDirectSumShiftRoosClass_smul_eq_zero_iff R M (a ^ n) m

/-- **Exact original power-torsion criterion on the actual native class.**

The actual class $r_m$ is killed by some power of $a$ if and only if
its original coefficient $m$ is killed by some power of the same scalar.
The exponent is retained in both directions.

Source: derived here. -/
theorem moduleShiftRoosClass_exists_pow_smul_eq_zero_iff (a : R) (m : M) :
    (∃ n : ℕ, a ^ n • moduleDirectSumShiftRoosClass R M m = 0) ↔
      ∃ n : ℕ, a ^ n • m = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, (moduleShiftRoosClass_pow_smul_eq_zero_iff R M a n m).1 hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, (moduleShiftRoosClass_pow_smul_eq_zero_iff R M a n m).2 hn⟩

/-- **Actual nonzero power-torsion class from an original coefficient.**

For $m\ne0$ with $a^nm=0$, the actual class $r_m$ is a nonzero
element killed by $a^n$ in the native shift Roos cokernel. Both the class
and its annihilation are constructed from the same original coefficient.

Source: derived here. -/
theorem moduleShiftRoosClass_nonzero_pow_torsion (a : R) (n : ℕ) (m : M)
    (hm : m ≠ 0) (ham : a ^ n • m = 0) :
    moduleDirectSumShiftRoosClass R M m ≠ 0 ∧
      a ^ n • moduleDirectSumShiftRoosClass R M m = 0 :=
  moduleShiftRoos_nonzero_annihilated_class R M (a ^ n) m hm ham

/-- **Actual zero native Roos cokernel forces zero original coefficients.**

If the original native shift Roos cokernel is a zero object, every
original module coefficient is zero by the actual injective class map.
This is a necessary vanishing condition, not a premise of the construction.

Source: derived here. -/
theorem moduleShiftRoos_coefficient_zero_of_isZero (hL : IsZero L) (m : M) : m = 0 := by
  apply (moduleDirectSumShiftRoosClass_eq_zero_iff R M m).1
  have h := congrArg (fun f => f (moduleDirectSumShiftRoosClass R M m))
    ((IsZero.iff_id_eq_zero L).1 hL)
  exact h

/-- **A nonzero original coefficient gives an actual nonzero native Roos object.**

For an explicit $m\ne0$, the actual shift Roos cokernel is not zero.
Otherwise its canonical coefficient class would vanish, contradicting
the original finite-support nonvanishing theorem.

Source: derived here. -/
theorem moduleShiftRoos_not_isZero_of_coefficient (m : M) (hm : m ≠ 0) : ¬ IsZero L := by
  intro h
  exact hm (moduleShiftRoos_coefficient_zero_of_isZero R M h m)

/-- **Nontrivial original coefficient module obstructs native Roos vanishing.**

If the original module $M$ is nontrivial, its actual direct-sum shift
Roos cokernel is not a zero object. A nonzero coefficient is obtained
from the module's nontriviality and then sent through the actual class map.

Source: derived here. -/
theorem moduleShiftRoos_not_isZero [Nontrivial M] : ¬ IsZero L := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  exact moduleShiftRoos_not_isZero_of_coefficient R M m hm

end CochainComplex.NegativeCyclic
