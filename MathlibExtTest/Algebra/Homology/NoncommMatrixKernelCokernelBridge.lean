/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductActionKernelCokernelBridgeCharts
public import MathlibExtTest.Algebra.Homology.RegularMatrixTwoActionKernelQuotient

/-!
# An original noncommutative matrix action has a zero bridge between nonzero objects

The published right-regular matrix action has selected defect E12.
Its actual kernel equals its range, so its native bridge vanishes.
The existing nonzero kernel and quotient controls remain original objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NoncommMatrixBridge

open CategoryTheory CategoryTheory.Limits
open MathlibExt.KernelCokernelBridge MathlibExt.ProductActionScalar
open MathlibExtTest.RegularMatrixTwoAction

local notation "g" => (Multiplicative.ofAdd 1 : Multiplicative ℕ)
local notation "d" => firstLoopActionDefect (R := S) g (fun m => mul_comm _ _) X

/-- **The complementary matrix unit supplies the original two-sided decomposition.**
For the published noncommutative ring \(S=M_2(\mathbb Z/4)\), let
\(e=E_{12}\) and \(f=E_{21}\). The actual matrix equation is \(ef+fe=1\).
It concerns multiplication in the original ring, not a splitting premise.

Source: derived here.
-/
theorem matrix_unit_decomposition :
    e * (Matrix.stdBasisMatrix 1 0 1 : S) +
      (Matrix.stdBasisMatrix 1 0 1 : S) * e = 1 := by decide

/-- **Every original matrix kernel element is an actual right-multiplication image.**
For \(x\in S\) with \(xe=0\), the original witness \(xf\), with \(f=E_{21}\),
satisfies \((xf)e=x\). The proof retains the noncommutative factor order.

Source: derived here.
-/
theorem matrix_kernel_range_witness (x : S) (hx : x * e = 0) :
    (x * (Matrix.stdBasisMatrix 1 0 1 : S)) * e = x := by
  have he : x * (e * (Matrix.stdBasisMatrix 1 0 1 : S)) = 0 := by
    rw [← mul_assoc, hx, zero_mul]
  calc
    (x * (Matrix.stdBasisMatrix 1 0 1 : S)) * e =
        x * ((Matrix.stdBasisMatrix 1 0 1 : S) * e) := mul_assoc _ _ _
    _ = x * (e * (Matrix.stdBasisMatrix 1 0 1 : S)) +
        x * ((Matrix.stdBasisMatrix 1 0 1 : S) * e) := by rw [he, zero_add]
    _ = x * (e * (Matrix.stdBasisMatrix 1 0 1 : S) +
        (Matrix.stdBasisMatrix 1 0 1 : S) * e) := (mul_add _ _ _).symm
    _ = x := by rw [matrix_unit_decomposition, mul_one]

/-- **The published matrix defect has identical original kernel and range.**
For the selected defect \(d\) on the original action \(X\), whose underlying
linear map is right multiplication by \(e=E_{12}\), one has \(\ker d=\mathrm{range}\,d\).
The forward direction uses the actual witness above; the reverse uses \(e^2=0\).

Source: derived here.
-/
theorem matrix_defect_kernel_eq_range : d.hom.hom.ker = d.hom.hom.range := by
  apply Submodule.ext
  intro x
  rw [X_defect_hom]
  change x * e = 0 ↔ ∃ y : S, y * e = x
  constructor
  · intro hx
    exact ⟨x * (Matrix.stdBasisMatrix 1 0 1 : S), matrix_kernel_range_witness x hx⟩
  · rintro ⟨y, rfl⟩
    rw [mul_assoc, e_values.2, mul_zero]

/-- **The actual matrix module bridge is zero.**
For this original \(d\), the proven equality \(\ker d=\mathrm{range}\,d\)
gives the actual linear class-map equation \(\beta_S=0\), with no zero-result hypothesis.

Source: derived here.
-/
theorem matrix_module_bridge_zero : moduleBridge d.hom.hom = 0 :=
  (moduleBridge_eq_zero_iff d.hom.hom).mpr (le_of_eq matrix_defect_kernel_eq_range)

/-- **The native action bridge is zero on the original noncommutative action.**
The actual kernel and quotient charts carry the proven module equation to
\(\beta_d=0\) in \(\mathrm{Action}(\mathrm{ModuleCat}\,S)(\mathbb N\times\mathbb N)\).
Both original monoid actions and native objects are retained.

Source: derived here.
-/
theorem matrix_native_bridge_zero : nativeBridge d = 0 :=
  productActionBridge_eq_zero_of_module g (fun m => mul_comm _ _) X matrix_module_bridge_zero

/-- **The original nonzero matrix kernel element is killed by the native bridge.**
For the published element \(k_e\), whose inclusion has value \(e\ne0\),
the actual bridge satisfies \(\beta_d(k_e)=0\), while \(k_e\ne0\).

Source: derived here.
-/
theorem matrix_nonzero_kernel_bridge_value :
    kernelE ≠ 0 ∧ (nativeBridge d).hom kernelE = 0 := by
  refine ⟨kernelE_nonzero, ?_⟩
  rw [matrix_native_bridge_zero]
  rfl

/-- **The original zero bridge is not monic.**
The actual native kernel has the nonzero original element \(k_e\), whereas
\(\beta_d(k_e)=\beta_d(0)=0\). Thus the original action bridge is not monic.

Source: derived here.
-/
theorem matrix_bridge_not_mono : ¬ Mono (nativeBridge d) := by
  intro h
  letI := h
  have hm : Mono (nativeBridge d).hom := inferInstance
  have hi := (ModuleCat.mono_iff_injective (nativeBridge d).hom).mp hm
  have hk : (nativeBridge d).hom kernelE = (nativeBridge d).hom 0 := by
    rw [matrix_native_bridge_zero]
    rfl
  exact kernelE_nonzero (hi hk)

/-- **The original zero bridge is not epic.**
The published cokernel has the nonzero original class \(q_I=[1]\), while
every actual bridge value is zero. Hence this original action bridge is not epic.

Source: derived here.
-/
theorem matrix_bridge_not_epi : ¬ Epi (nativeBridge d) := by
  intro h
  letI := h
  have he : Epi (nativeBridge d).hom := inferInstance
  have hs := (ModuleCat.epi_iff_surjective (nativeBridge d).hom).mp he
  obtain ⟨x, hx⟩ := hs quotientI
  rw [matrix_native_bridge_zero] at hx
  exact quotientI_nonzero hx.symm

/-- **The original matrix defect is square-zero but does not satisfy the inverse relation.**
For the published actual \(d(x)=xe\), one has \(d^2=0\) since \(e^2=0\),
but \(d^2+d\ne0\) since the original \(d\ne0\). Thus the polynomial inverse
criterion cannot be applied to this genuine zero-bridge example.

Source: derived here.
-/
theorem matrix_polynomial_boundary : d ≫ d = 0 ∧ d ≫ d + d ≠ 0 := by
  have hs : d ≫ d = 0 := by
    apply Action.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change d.hom (d.hom x) = 0
    rw [X_defect_hom]
    change (x * e) * e = 0
    rw [mul_assoc, e_values.2, mul_zero]
  refine ⟨hs, ?_⟩
  intro hp
  rw [hs, zero_add] at hp
  exact defect_nonzero hp

end MathlibExtTest.NoncommMatrixBridge
