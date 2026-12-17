/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.ModuleDirectSumShiftSupport
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Exact scalar annihilators of actual arbitrary-module shift Roos classes

Let $R$ be a ring, $M$ an $R$-module, and $A_N=\bigoplus_{i\ge0}M$
with original shift bonds $s(me_i)=me_{i+1}$. The actual constant input
$y_m=(me_0)_N$ gives a native class $r_m$ in the original Roos cokernel.

The coefficient map $m\mapsto r_m$ is linear and injective. Injectivity
is earned from the original finite-support recurrence, without assuming
a nonzero cokernel or completion comparison. Consequently the actual
class retains precisely its coefficient annihilator:
$ar_m=0$ if and only if $am=0$. This holds for arbitrary rings and modules.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CochainComplex.NegativeCyclic

variable (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]

local notation "T" => moduleDirectSumShiftTower R M
local notation "P" => sequentialProduct T
local notation "D" => sequentialDifference T
local notation "π" N => Pi.π (fun N : ℕ => T.obj (op N)) N

/-- **Actual linear coefficient map into the original chosen product.**

The linear map $y:M\to P$ sends $m$ to the actual constant product
vector $(me_0)_N$. It uses the native chosen-product chart and retains
both the original coefficient and row index.

Source: derived here. -/
def moduleDirectSumShiftProductLinear : M →ₗ[R] P :=
  (ModuleCat.piIsoPi (fun N : ℕ => T.obj (op N))).inv.hom.comp
    { toFun := fun m _ => Finsupp.single 0 m
      map_add' := by intro x y; funext N; exact Finsupp.single_add _ _ _
      map_smul' := by intro a x; funext N; exact (Finsupp.smul_single _ _ _).symm }

/-- **Original product-vector readout of the linear coefficient map.**

The actual linear map evaluates to the original chosen-product vector
$y_m$ from the shift-tower construction.

Source: derived here. -/
@[simp]
theorem moduleDirectSumShiftProductLinear_apply (m : M) :
    moduleDirectSumShiftProductLinear R M m = moduleDirectSumShiftProductElement R M m := rfl

/-- **Actual native Roos coefficient-class linear map.**

The native linear map $r:M\to\operatorname{coker}D$ is the original
cokernel projection composed with the actual product coefficient map.
It supplies the classes from their original representatives.

Source: derived here. -/
def moduleDirectSumShiftRoosLinear : M →ₗ[R] sequentialLimOne T :=
  (sequentialLimOneπ T).hom.comp (moduleDirectSumShiftProductLinear R M)

/-- **Original native class of an arbitrary module coefficient.**

The actual Roos class $r_m$ is the canonical native cokernel class of
$y_m=(me_0)_N$. No nonzero-class assumption enters its construction.

Source: derived here. -/
def moduleDirectSumShiftRoosClass (m : M) : sequentialLimOne T :=
  moduleDirectSumShiftRoosLinear R M m

/-- **Actual difference preimages satisfy the original module-valued recurrence.**

If $Dx=y_m$, the original rows $v_N=\pi_Nx$ satisfy
$v_N-sv_{N+1}=me_0$. This is the native difference projection equation
of the actual module-valued inverse diagram.

Source: derived here. -/
theorem moduleDirectSumShiftDifference_preimage_rows (m : M) (x : P)
    (hx : D x = moduleDirectSumShiftProductElement R M m) (N : ℕ) :
    π N x - moduleDirectSumShift R M (π (N + 1) x) = Finsupp.single 0 m := by
  have hD := congrArg (fun f => f x) (sequentialDifference_π T N)
  change π N (D x) = π N x -
    (T.map (homOfLE (Nat.le_succ N)).op) (π (N + 1) x) at hD
  rw [moduleDirectSumShiftTower_bond] at hD
  calc
    π N x - moduleDirectSumShift R M (π (N + 1) x) = π N (D x) := hD.symm
    _ = π N (moduleDirectSumShiftProductElement R M m) := congrArg (fun z => π N z) hx
    _ = Finsupp.single 0 m := moduleDirectSumShiftProductElement_π R M m N

/-- **A zero actual native Roos coefficient class has zero coefficient.**

If $r_m=0$, native module cokernel exactness supplies an actual
preimage $Dx=y_m$. Its original finite-support recurrence forces $m=0$.
The proof uses the actual canonical cokernel sequence and native exactness.

Source: derived here. -/
theorem moduleDirectSumShiftRoosClass_eq_zero_iff (m : M) :
    moduleDirectSumShiftRoosClass R M m = 0 ↔ m = 0 := by
  constructor
  · intro hzero
    have hseq := (ShortComplex.moduleCat_exact_iff (ShortComplex.cokernelSequence D)).1
      (ShortComplex.cokernelSequence_exact D)
    obtain ⟨x, hx⟩ := hseq (moduleDirectSumShiftProductElement R M m) hzero
    exact moduleDirectSumDifference_coefficient_eq_zero R M m (fun N => π N x)
      (moduleDirectSumShiftDifference_preimage_rows R M m x hx)
  · rintro rfl
    exact map_zero (moduleDirectSumShiftRoosLinear R M)

/-- **Injectivity of the actual arbitrary-module coefficient-class map.**

The original map $r:M\to\operatorname{coker}D$ is injective: equal
classes have zero difference, and the exact original zero criterion
recovers equality of their module coefficients.

Source: derived here. -/
theorem moduleDirectSumShiftRoosLinear_injective :
    Function.Injective (moduleDirectSumShiftRoosLinear R M) := by
  intro m n h
  apply sub_eq_zero.mp
  apply (moduleDirectSumShiftRoosClass_eq_zero_iff R M (m - n)).1
  change moduleDirectSumShiftRoosLinear R M (m - n) = 0
  rw [map_sub, h, sub_self]

/-- **Nonzero original module coefficient gives a genuine native Roos class.**

For $m\ne0$, the actual class $r_m$ is nonzero by the original
coefficient zero criterion. The construction imposes no finite generation
or splitting assumption on $M$.

Source: derived here. -/
theorem moduleDirectSumShiftRoosClass_ne_zero (m : M) (hm : m ≠ 0) :
    moduleDirectSumShiftRoosClass R M m ≠ 0 := by
  intro h
  exact hm ((moduleDirectSumShiftRoosClass_eq_zero_iff R M m).1 h)

/-- **Original scalar action on the actual arbitrary-module Roos class.**

For every $a\in R$ and $m\in M$, the actual native class satisfies
$ar_m=r_{am}$. This is the linearity of the original class map.

Source: derived here. -/
theorem moduleDirectSumShiftRoosClass_smul (a : R) (m : M) :
    a • moduleDirectSumShiftRoosClass R M m = moduleDirectSumShiftRoosClass R M (a • m) :=
  (map_smul (moduleDirectSumShiftRoosLinear R M) a m).symm

/-- **Exact original scalar annihilator of the actual native Roos class.**

For $a\in R$ and $m\in M$, the actual class has $ar_m=0$ exactly
when the original coefficient has $am=0$. The class therefore retains
its coefficient annihilator without extra products or exactness premises.

Source: derived here. -/
theorem moduleDirectSumShiftRoosClass_smul_eq_zero_iff (a : R) (m : M) :
    a • moduleDirectSumShiftRoosClass R M m = 0 ↔ a • m = 0 := by
  rw [moduleDirectSumShiftRoosClass_smul, moduleDirectSumShiftRoosClass_eq_zero_iff]

end CochainComplex.NegativeCyclic
