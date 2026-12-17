/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.ScalarPrincipalDerivedAdjunction
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalPresentationAdditive
public import MathlibExtTest.Algebra.Category.ModuleCat.ScalarExtensionPolynomialMatrixChainTests

/-!
**Local Ext adjunction for a nonflat polynomial matrix extension.**

Use the original rings $R=M_2(\mathbb Z[X])$ and $S=M_2((\mathbb Z/4)[X])$,
entrywise coefficient reduction $f:R\to S$, scalar $a=XI$ and right coefficient
$N=M_2(\mathbb Z/4)$ by evaluation at zero. Put $M=U_fN$.

The native source Ext generator is defined from the regular-module coefficient
map of $E_{21}$; the target generator is defined from its inverse adjoint map
on the constructed mapped projective resolution. The local Ext comparison
reads these generators, and both are nonzero. Doubling the coefficient is
noninvertible but its action on the primitive Ext class is still nonzero.

Scalar extension sends the monomorphism $\lambda_4$ to zero, while the
principal scalar $XI$ stays left regular and its mapped resolution stays exact.
The client distinguishes this local condition from global exactness.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.ProjectiveResolution
open MulOpposite

namespace ModuleCat.RegularElement.ScalarLocalExtMatrix

open ScalarExtensionPolynomialMatrixChain

/-- **Primitive and doubled characteristic-four coefficient.**

In $M=U_fN$ for the original polynomial matrix rings, put $m_1=E_{21}$.

Source: derived here.
-/
def m₁ : M := m₀

/-- **Doubled characteristic-four coefficient.**

In the original right coefficient $M$, put $m_2=2E_{21}$.

Source: derived here.
-/
def m₂ : M := m

/-- **Specified regular principal source model.**

Let $P$ be the original projective resolution of $R/aR$ for $a=XI$.

Source: derived here.
-/
abbrev P := projectiveResolution.{0, 0} R a a_leftRegular

/-- **Specified locally mapped target model.**

Let $Q$ be the constructed scalar-extended projective resolution of $E_f(R/aR)$,
using the earned left regularity of $a$ and $f(a)$.

Source: derived here.
-/
abbrev Q := localMappedResolution (principalScalarExtension.{0, 0, 0} R S f) P
  (principalScalarLocalDegreewiseProjective R S f a a_leftRegular)
  (principalScalarLocalAugmentation_quasiIso R S f a a_leftRegular fa_leftRegular)

private theorem differential_two_one_zero : P.complex.d 2 1 = 0 :=
  (projectiveResolution_isZero_above R a a_leftRegular 2 (by decide)).eq_of_src _ _

/-- **Original regular-module coefficient map.**

For $x\in M$, the coefficient map $\theta_x:R_R\to M$ reads the regular
right-module input $r$ as $xr$. It is the existing regular-Hom constructor.

Source: derived here.
-/
def coefficient (x : M) : P.complex.X 1 ⟶ M := regularHomFrom.{0, 0} R M x

/-- **Inverse adjoint coefficient map.**

For $x\in M=U_fN$, let $\sigma_x:E_f(P_1)\to N$ be the inverse adjoint
of the original coefficient map $\theta_x:P_1\to U_fN$.
This map is defined independently of any Ext equivalence output.

Source: derived here.
-/
def adjointCoefficient (x : M) : (principalScalarExtension.{0, 0, 0} R S f).obj
    (P.complex.X 1) ⟶ N :=
  ((principalScalarExtensionRestrictionAdjunction R S f).homEquiv (P.complex.X 1) N).symm
    (coefficient x)

/-- **Native first Ext source generator of a coefficient.**

For $x\in M$, define $\xi_x\in\operatorname{Ext}^1_R(R/aR,M)$ by the
native Ext constructor on $P$ and $\theta_x$. The next source differential is zero.

Source: derived here.
-/
def sourceClass (x : M) : Ext.{0} (quotient.{0, 0} R a) M 1 :=
  P.extMk (coefficient x) 2 rfl (by rw [differential_two_one_zero, zero_comp])

/-- **Native first Ext target generator of the inverse adjoint coefficient.**

For $x\in M=U_fN$, define $\gamma_x\in\operatorname{Ext}^1_S(E_f(R/aR),N)$
by the native Ext constructor on the actual mapped model $Q$ and $\sigma_x$.
The next differential is $E_f$ of the zero source differential.

Source: derived here.
-/
def targetClass (x : M) : Ext.{0}
    ((principalScalarExtension.{0, 0, 0} R S f).obj (quotient.{0, 0} R a)) N 1 :=
  Q.extMk (adjointCoefficient x) 2 rfl (by
    change (principalScalarExtension R S f).map (P.complex.d 2 1) ≫ adjointCoefficient x = 0
    rw [differential_two_one_zero, Functor.map_zero, zero_comp])

/-- **The local derived comparison reads the already defined generators.**

For every coefficient $x\in M$, the local scalar Ext adjunction sends
the independently constructed target generator $\gamma_x$ to $\xi_x$.
The coefficient equality is the inverse law of the original Hom adjunction.

Source: derived here.
-/
theorem targetClass_read (x : M) :
    principalScalarLocalExtAddEquiv R S f a a_leftRegular fa_leftRegular N 1
      (targetClass x) = sourceClass x := by
  rw [targetClass, principalScalarLocalExtAddEquiv_extMk]
  simp only [adjointCoefficient, Equiv.apply_symm_apply]
  rfl

/-- **The inverse adjoint coefficient reads the original tensor unit.**

For $x\in M$, applying $\sigma_x$ to the scalar-extension unit of the
regular ring unit gives $x\in N$. This is an independent value computation
on the coefficient map used before defining $\gamma_x$.

Source: derived here.
-/
theorem adjointCoefficient_unit (x : M) :
    (adjointCoefficient x).hom
      ((principalScalarExtensionUnit R S f (P.complex.X 1)).hom
        (ULift.up (1 : Rᵐᵒᵖ))) = x := by
  have h := ((principalScalarExtensionRestrictionAdjunction R S f).homEquiv
    (P.complex.X 1) N).apply_symm_apply (coefficient x)
  rw [Adjunction.homEquiv_apply] at h
  change (principalScalarExtensionRestrictionAdjunction R S f).unit.app (P.complex.X 1) ≫
    (ModuleCat.restrictScalars f.op).map (adjointCoefficient x) = coefficient x at h
  rw [principalScalarExtensionRestrictionAdjunction_unit] at h
  have hv := ConcreteCategory.congr_hom h (ULift.up (1 : Rᵐᵒᵖ))
  change (adjointCoefficient x).hom
    ((principalScalarExtensionUnit R S f (P.complex.X 1)).hom (ULift.up (1 : Rᵐᵒᵖ))) =
      (regularHomFrom R M x).hom (ULift.up (1 : Rᵐᵒᵖ)) at hv
  simpa only [regularHomFrom_apply, one_smul] using hv

/-- **Primitive coefficient is nonzero.**

The entry $(2,1)$ of $m_1=E_{21}$ is the nonzero scalar $1\in\mathbb Z/4$.

Source: derived here.
-/
theorem m₁_ne_zero : m₁ ≠ 0 := by
  intro h
  have he := congrArg (fun x : M => x 1 0) h
  change (1 : ZMod 4) = 0 at he
  exact one_ne_zero he

/-- **Doubled coefficient is nonzero.**

The coefficient $m_2=2E_{21}$ is the original nonzero doubled matrix coefficient.

Source: derived here.
-/
theorem m₂_ne_zero : m₂ ≠ 0 := m_ne_zero

/-- **Native source generator is nonzero for every nonzero coefficient.**

Since $a=XI$ acts as zero on $M$, an Ext boundary from degree zero has
zero regular-Hom unit value. The native generator $\xi_x$ has unit value $x$,
so it is nonzero when $x\ne0$. This uses the native Ext boundary criterion on $P$.

Source: derived here.
-/
theorem sourceClass_ne_zero (x : M) (hx : x ≠ 0) : sourceClass x ≠ 0 := by
  intro he
  obtain ⟨g, hg⟩ := (P.extMk_eq_zero_iff (coefficient x) 2 rfl
    (by rw [differential_two_one_zero, zero_comp]) 0 rfl).1 he
  rw [projectiveResolution_d_one_zero] at hg
  have hv := congrArg (regularHomEquiv.{0, 0} R M) hg
  have hc : regularHomEquiv.{0, 0} R M (coefficient x) = x :=
    (regularHomEquiv.{0, 0} R M).apply_symm_apply x
  rw [regularHomEquiv_leftMultiplication, hc, source_action_zero,
    AddMonoidHom.zero_apply] at hv
  exact hx hv.symm

/-- **Both primitive and doubled source classes are nonzero.**

The native source classes of $E_{21}$ and $2E_{21}$ are nonzero by the
actual zero action of $XI$ on the characteristic-four coefficient.

Source: derived here.
-/
theorem source_classes_nonzero : sourceClass m₁ ≠ 0 ∧ sourceClass m₂ ≠ 0 :=
  ⟨sourceClass_ne_zero m₁ m₁_ne_zero, sourceClass_ne_zero m₂ m₂_ne_zero⟩

/-- **Both constructed target classes are nonzero.**

The target classes $\gamma_{m_1}$ and $\gamma_{m_2}$ are constructed from
the actual inverse adjoint coefficient maps, and their local Ext images are
the independently proved nonzero source classes.

Source: derived here.
-/
theorem target_classes_nonzero : targetClass m₁ ≠ 0 ∧ targetClass m₂ ≠ 0 := by
  constructor <;> intro h
  · have he := targetClass_read m₁
    rw [h, map_zero] at he
    exact source_classes_nonzero.1 he.symm
  · have he := targetClass_read m₂
    rw [h, map_zero] at he
    exact source_classes_nonzero.2 he.symm

/-- **Noninvertible coefficient endomorphism.**

Let $d:N\to N$ be twice the identity. It is right $S$-linear and
maps $E_{21}$ to $2E_{21}$ while killing $2E_{21}$.

Source: derived here.
-/
def doubleCoefficient : N ⟶ N := 2 • 𝟙 N

/-- **Primitive coefficient doubles to the nonzero doubled coefficient.**

For $d=2\operatorname{id}_N$, the actual value $d(m_1)$ is $m_2$.

Source: derived here.
-/
theorem doubleCoefficient_m₁ : doubleCoefficient.hom m₁ = m₂ := by
  simp only [doubleCoefficient, two_nsmul, ModuleCat.hom_add, ModuleCat.hom_id,
    LinearMap.add_apply, LinearMap.id_apply]
  change (Matrix.single 1 0 1 : K) + Matrix.single 1 0 1 = Matrix.single 1 0 2
  decide

/-- **Doubled coefficient is killed by the coefficient map.**

The value $d(m_2)$ is zero in characteristic four, although $m_2\ne0$.

Source: derived here.
-/
theorem doubleCoefficient_m₂ : doubleCoefficient.hom m₂ = 0 := by
  simp only [doubleCoefficient, two_nsmul, ModuleCat.hom_add, ModuleCat.hom_id,
    LinearMap.add_apply, LinearMap.id_apply]
  change (Matrix.single 1 0 2 : K) + Matrix.single 1 0 2 = 0
  decide

/-- **The coefficient endomorphism is not monic.**

The right-linear map $d=2\operatorname{id}_N$ kills the nonzero matrix $m_2$,
so its underlying coefficient transformation is not injective or monic.

Source: derived here.
-/
theorem doubleCoefficient_not_mono : ¬ Mono doubleCoefficient := by
  intro h
  have hi := (ModuleCat.mono_iff_injective doubleCoefficient).1 h
  have hz : doubleCoefficient.hom m₂ = doubleCoefficient.hom 0 := by
    rw [doubleCoefficient_m₂, map_zero]
  exact m₂_ne_zero (hi hz)

/-- **Restriction carries the actual primitive coefficient value.**

The coefficient map $U_f(d)$ still sends $m_1$ to $m_2$ in the original right $R$-module.

Source: derived here.
-/
theorem restricted_double_m₁ : ((ModuleCat.restrictScalars f.op).map doubleCoefficient).hom m₁ = m₂ :=
  doubleCoefficient_m₁

/-- **Yoneda coefficient map of the source native class.**

Postcomposition of $\xi_{m_1}$ by the degree-zero class of $U_f(d)$ is
$\xi_{m_2}$. The equality reads the regular-Hom coefficient map at the ring unit.

Source: derived here.
-/
theorem source_class_double :
    (sourceClass m₁).comp (Ext.mk₀ ((ModuleCat.restrictScalars f.op).map doubleCoefficient))
        (add_zero 1) = sourceClass m₂ := by
  have hc : coefficient m₁ ≫ (ModuleCat.restrictScalars f.op).map doubleCoefficient = coefficient m₂ := by
    apply (regularHomEquiv.{0, 0} R M).injective
    change ((ModuleCat.restrictScalars f.op).map doubleCoefficient).hom
        ((regularHomFrom R M m₁).hom (ULift.up (1 : Rᵐᵒᵖ))) =
      (regularHomFrom R M m₂).hom (ULift.up (1 : Rᵐᵒᵖ))
    simp only [regularHomFrom_apply, one_smul]
    exact restricted_double_m₁
  rw [sourceClass, P.extMk_comp_mk₀, hc]

/-- **Local adjunction reads the nonzero coefficient-transformed target class.**

Apply the actual degree-zero Yoneda coefficient map of $d$ to the constructed
target class $\gamma_{m_1}$. Its image under the local Ext comparison is
the nonzero source class $\xi_{m_2}$.

Source: derived here.
-/
theorem target_class_double_read :
    principalScalarLocalExtAddEquiv R S f a a_leftRegular fa_leftRegular N 1
      ((targetClass m₁).comp (Ext.mk₀ doubleCoefficient) (add_zero 1)) = sourceClass m₂ := by
  change (principalScalarExtensionRestrictionAdjunction R S f).extAddEquivOfLocalMappedResolution
      P (principalScalarLocalDegreewiseProjective R S f a a_leftRegular)
      (principalScalarLocalAugmentation_quasiIso R S f a a_leftRegular fa_leftRegular) N 1
        ((targetClass m₁).comp (Ext.mk₀ doubleCoefficient) (add_zero 1)) = _
  rw [Adjunction.extAddEquivOfLocalMappedResolution_coefficient]
  change (principalScalarLocalExtAddEquiv R S f a a_leftRegular fa_leftRegular N 1
    (targetClass m₁)).comp
      (Ext.mk₀ ((ModuleCat.restrictScalars f.op).map doubleCoefficient)) (add_zero 1) = _
  rw [targetClass_read, source_class_double]

/-- **The coefficient-transformed target Ext class remains nonzero.**

The nonmonic coefficient map $d$ takes the actual class $\gamma_{m_1}$
to a nonzero Ext class: its local image is $\xi_{m_2}\ne0$.

Source: derived here.
-/
theorem target_class_double_nonzero :
    (targetClass m₁).comp (Ext.mk₀ doubleCoefficient) (add_zero 1) ≠ 0 := by
  intro h
  have he := target_class_double_read
  rw [h, map_zero] at he
  exact source_classes_nonzero.2 he.symm

/-- **The integral scalar four is left regular in the source matrix ring.**

In $R=M_2(\mathbb Z[X])$, left multiplication by $4I$ is injective.
Entrywise polynomial coefficients reduce the equality to cancellation by the nonzero integer $4$.

Source: derived here.
-/
theorem four_leftRegular : IsLeftRegular (4 : R) := by
  intro A B h
  apply Matrix.ext
  intro i j
  apply Polynomial.ext
  intro n
  have hs : (4 : ℤ) • A = (4 : ℤ) • B := by
    simpa only [zsmul_eq_mul, Int.cast_ofNat] using h
  have hc := congrArg (fun C : R => (C i j).coeff n) hs
  have he : (4 : ℤ) * (A i j).coeff n = 4 * (B i j).coeff n := by
    simpa only [Matrix.smul_apply, Polynomial.coeff_smul, zsmul_eq_mul, Int.cast_id] using hc
  exact mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) he

/-- **The original regular-module multiplication by four is monic.**

For the source ring $R=M_2(\mathbb Z[X])$, the map $\lambda_4:R_R\to R_R$
is monic by the original regular-element criterion.

Source: derived here.
-/
theorem multiplication_four_mono : Mono (leftMultiplication.{0, 0} R 4) :=
  (leftMultiplication_mono_iff R 4).2 four_leftRegular

/-- **Scalar extension sends the original monomorphism to zero.**

Entrywise coefficient reduction to $S=M_2((\mathbb Z/4)[X])$ sends $4I$ to zero.
The full regular scalar-extension unit identifies $E_f(\lambda_4)$ with
left multiplication by zero, so the actual image map is zero.

Source: derived here.
-/
theorem mapped_multiplication_four_zero :
    (principalScalarExtension.{0, 0, 0} R S f).map (leftMultiplication.{0, 0} R 4) = 0 := by
  have h := principalScalarExtensionFullRegularIso_leftMultiplication.{0, 0, 0} R S f 4
  have hf : f (4 : R) = 0 := by
    rw [map_ofNat]
    exact CharP.cast_eq_zero S 4
  rw [hf, leftMultiplication_zero, comp_zero] at h
  apply (cancel_mono (principalScalarExtensionFullRegularIso.{0, 0, 0} R S f).hom).1
  simpa only [zero_comp] using h

/-- **The image monomorphism is not monic.**

The actual image $E_f(\lambda_4)$ is zero on an object isomorphic to the
nonzero regular right $S$-module. The inverse full regular unit transports
the ring unit to a nonzero element in its kernel.

Source: derived here.
-/
theorem mapped_multiplication_four_not_mono :
    ¬ Mono ((principalScalarExtension.{0, 0, 0} R S f).map (leftMultiplication.{0, 0} R 4)) := by
  intro h
  let I := principalScalarExtensionFullRegularIso.{0, 0, 0} R S f
  let u : rightRegular.{0, 0} S := ULift.up (1 : Sᵐᵒᵖ)
  let x : (principalScalarExtension.{0, 0, 0} R S f).obj (rightRegular.{0, 0} R) := I.inv.hom u
  have hi := (ModuleCat.mono_iff_injective
    ((principalScalarExtension.{0, 0, 0} R S f).map (leftMultiplication.{0, 0} R 4))).1 h
  have hx : x = 0 := hi (by rw [mapped_multiplication_four_zero]; rfl)
  have hu : I.hom.hom x = u := by
    have he := ConcreteCategory.congr_hom I.inv_hom_id u
    simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using he
  have he := congrArg I.hom.hom hx
  rw [hu, map_zero] at he
  have h1 := congrArg (fun y : rightRegular.{0, 0} S => y.down.unop) he
  change (1 : S) = 0 at h1
  exact one_ne_zero h1

end ModuleCat.RegularElement.ScalarLocalExtMatrix
