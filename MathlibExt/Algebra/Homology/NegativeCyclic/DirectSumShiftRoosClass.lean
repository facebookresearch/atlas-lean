/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.DirectSumShiftSupportObstruction
public import Mathlib.LinearAlgebra.Quotient.Basic
meta import Mathlib.Tactic.NormNum

/-!
# The actual nonzero direct-sum shift Roos class

For a commutative ring $k$, the original inverse tower has objects
$V=\mathbb N\to_0k$ and bonds $s(e_i)=e_{i+1}$. Its native difference is
$D(x)_N=x_N-s(x_{N+1})$. The actual chosen-product element
$y_a=(ae_0)_N$ defines a native Roos cokernel class $[y_a]$.

The finite-support recurrence obstruction proves $[y_a]\ne0$ for $a\ne0$:
a zero cokernel class would supply an actual difference preimage, forcing the
zeroth row to have coefficient $a$ in every coordinate. No nonzero Roos class
or completed mixed-model comparison is an input.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace CochainComplex.NegativeCyclic

variable (k : Type u) [CommRing k]

local notation "T" => directSumCoefficientTower k
local notation "D" => sequentialDifference T
local notation "P" => sequentialProduct T
local notation "π" N => Pi.π (fun N : ℕ => T.obj (op N)) N

/-- **Actual original coefficient class in the native direct-sum shift Roos cokernel.**

For the original chosen-product element $y_a=(ae_0)_N$, define
$r_a=\pi_D(y_a)\in\operatorname{coker}(D)$. The projection is the native
sequential Roos cokernel projection of the original shift tower.

Source: derived here. -/
def directSumCoefficientRoosClass (a : k) : sequentialLimOne T :=
  sequentialLimOneπ T (directSumCoefficientProductElement k a)

/-- **Any actual product-difference preimage supplies the original support recurrence.**

For $x\in P$ with $D(x)=y_a$, its actual original row projections
$v_N=\pi_N(x)$ satisfy $v_N-s(v_{N+1})=ae_0$. This is the native
identity-minus-shift projection equation of the same product and tower.

Source: derived here. -/
theorem directSumCoefficientDifference_preimage_rows (a : k) (x : P)
    (hx : D x = directSumCoefficientProductElement k a) (N : ℕ) :
    π N x - directSumCoefficientShift k (π (N + 1) x) = Finsupp.single 0 a := by
  have hD := congrArg (fun f => f x) (sequentialDifference_π T N)
  change π N (D x) = π N x -
    (T.map (homOfLE (Nat.le_succ N)).op) (π (N + 1) x) at hD
  rw [directSumCoefficientTower_bond] at hD
  have hrow := congrArg (fun z => π N z) hx
  calc
    π N x - directSumCoefficientShift k (π (N + 1) x) = π N (D x) := hD.symm
    _ = π N (directSumCoefficientProductElement k a) := hrow
    _ = Finsupp.single 0 a := directSumCoefficientProductElement_π k a N

/-- **Nonzero original scalar gives a nonzero actual native Roos class.**

For $a\ne0$, the actual cokernel class $r_a$ is nonzero. A zero class would
put $y_a$ in the range of the native difference, contradicting finite support
of its actual zeroth preimage row.

Source: derived here. -/
theorem directSumCoefficientRoosClass_ne_zero (a : k) (ha : a ≠ 0) :
    directSumCoefficientRoosClass k a ≠ 0 := by
  intro hzero
  let e := ModuleCat.cokernelIsoRangeQuotient D
  let y := directSumCoefficientProductElement k a
  have hπ := congrArg (fun f => f y) (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom D)
  change e.hom (directSumCoefficientRoosClass k a) = (LinearMap.range D.hom).mkQ y at hπ
  rw [hzero, map_zero] at hπ
  have hy : (LinearMap.range D.hom).mkQ y = 0 := hπ.symm
  have hyrange : y ∈ LinearMap.range D.hom := (Submodule.Quotient.eq_zero_iff_mem).1 hy
  obtain ⟨x, hx⟩ := hyrange
  apply directSumDifference_no_preimage k a ha
  refine ⟨fun N => π N x, ?_⟩
  intro N
  exact directSumCoefficientDifference_preimage_rows k a x hx N

/-- **Integer-scalar action on the actual chosen-product coefficient element.**

For an integer $z$ and coefficient $a$, the native product element satisfies
$zy_a=y_{za}$. Every original row is the same finite-support vector $ae_0$.

Source: derived here. -/
theorem directSumCoefficientProductElement_zsmul (z : ℤ) (a : k) :
    z • directSumCoefficientProductElement k a = directSumCoefficientProductElement k (z • a) := by
  unfold directSumCoefficientProductElement
  rw [← map_zsmul]
  congr 1
  funext N
  exact Finsupp.smul_single _ _ _

/-- **Zero original coefficient gives the zero native Roos class.**

For the actual native cokernel projection of the direct-sum shift difference,
the coefficient zero has class $r_0=0$.

Source: derived here. -/
theorem directSumCoefficientRoosClass_zero : directSumCoefficientRoosClass k 0 = 0 := by
  unfold directSumCoefficientRoosClass directSumCoefficientProductElement
  have h : (fun _ : ℕ => (Finsupp.single 0 (0 : k) : ℕ →₀ k)) = 0 := by
    funext N
    exact Finsupp.single_zero _
  rw [h, map_zero, map_zero]

/-- **Integer-scalar action on the actual non-ML native Roos class.**

For the actual class $r_a$, native linearity of the product and cokernel maps gives
$zr_a=r_{za}$ for every integer $z$. No nonzero or splitting outcome is a premise.

Source: derived here. -/
theorem directSumCoefficientRoosClass_zsmul (z : ℤ) (a : k) :
    z • directSumCoefficientRoosClass k a = directSumCoefficientRoosClass k (z • a) := by
  unfold directSumCoefficientRoosClass
  rw [← map_zsmul, directSumCoefficientProductElement_zsmul]

end CochainComplex.NegativeCyclic
