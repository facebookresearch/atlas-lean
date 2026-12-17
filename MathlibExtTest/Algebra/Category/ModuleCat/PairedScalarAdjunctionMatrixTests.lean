/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.ScalarLocalDerivedAdjunctionComposition
public import MathlibExt.CategoryTheory.Abelian.Ext.LocalDerivedAdjunctionPairedNaturality
public import MathlibExtTest.Algebra.Category.ModuleCat.ExplicitPrincipalMatrixVarianceTests

/-!
**Noncommuting paired maps through two actual scalar adjunctions.**

Use the existing polynomial matrix rings $R=M_2(\mathbb Z[X])$,
$S=M_2((\mathbb Z/4)[X])$ and $T=M_2((\mathbb Z/2)[X])$, with
coefficient reductions $f:R\to S$, $g:S\to T$ and $a=XI$.
The coefficient $N=M_2(\mathbb Z/2)$ is right $T$-linear by evaluation at zero.

The source class is the native generator of $E_{21}$ on the original
principal resolution. The target class is constructed from the inverse composite
Hom adjunction on the actual composite mapped model, before any Ext readout.
Source presentation maps act on coefficients on the right; coefficient maps
multiply on the left by $E_{12}$ and $E_{21}$. Their paired order is detected
by nonzero and zero matrix values.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.ProjectiveResolution
open MulOpposite

namespace ModuleCat.RegularElement.PairedScalarAdjunctionMatrix

open ScalarExtensionPolynomialMatrixChain ExplicitPrincipalMatrixVariance

/-- **Characteristic-two matrix coefficient.**

Let $K_2=M_2(\mathbb Z/2)$ with its ordinary matrix multiplication.

Source: derived here.
-/
abbrev K₂ := Matrix (Fin 2) (Fin 2) (ZMod 2)

/-- **Evaluation of the final polynomial matrix ring.**

The map $e_2:T\to K_2$ evaluates each characteristic-two polynomial at zero.

Source: derived here.
-/
def e₂ : T →+* K₂ := (Polynomial.evalRingHom (0 : ZMod 2)).mapMatrix

/-- **Right action of the final ring on the matrix coefficient.**

The coefficient $K_2$ is a right $T$-module by right multiplication after $e_2$.

Source: derived here.
-/
instance finalRightModule : Module Tᵐᵒᵖ K₂ := Module.compHom K₂ e₂.op

/-- **Actual final coefficient object.**

Let $N$ be $K_2$ as the right $T$-module through entrywise evaluation.

Source: derived here.
-/
def N : ModuleCat.{0} Tᵐᵒᵖ := ModuleCat.of Tᵐᵒᵖ K₂

/-- **Actual twice-restricted source coefficient.**

Let $M=U_f(U_gN)$ with the original source right-module action.

Source: derived here.
-/
abbrev M := (ModuleCat.restrictScalars f.op).obj ((ModuleCat.restrictScalars g.op).obj N)

/-- **The primitive source matrix.**

In $M=U_fU_gN$, put $v=E_{21}$.

Source: derived here.
-/
def v : M := Matrix.single 1 0 1

/-- **The first paired image matrix.**

In the twice-restricted coefficient, put $w=E_{12}$.

Source: derived here.
-/
def w : M := Matrix.single 0 1 1

/-- **Actual first mapped projective model.**

Let $P$ be the original projective resolution of $R/aR$ and $Q_1$ its
locally mapped model under the first coefficient reduction.

Source: derived here.
-/
abbrev P := projectiveResolution.{0, 0} R a a_leftRegular

abbrev Q₁ := localMappedResolution (principalScalarExtension.{0, 0, 0} R S f) P
  (principalScalarLocalDegreewiseProjective R S f a a_leftRegular)
  (principalScalarLocalAugmentation_quasiIso R S f a a_leftRegular fa_leftRegular)

/-- **Actual composite mapped projective model.**

Let $Q$ be the mapped model of $P$ under $E_g\circ E_f$.
Its projectivity and augmentation quasi-isomorphism are earned from the two stage models.

Source: derived here.
-/
abbrev Q := localMappedResolution
  (principalScalarExtension.{0, 0, 0} R S f ⋙ principalScalarExtension.{0, 0, 0} S T g) P
  (localMappedResolution_comp_projective
    (principalScalarExtension R S f) (principalScalarExtension S T g) P
    (principalScalarLocalDegreewiseProjective R S f a a_leftRegular)
    (principalScalarLocalAugmentation_quasiIso R S f a a_leftRegular fa_leftRegular)
    (principalScalarSecondLocalDegreewiseProjective R S T f g a a_leftRegular fa_leftRegular))
  (localMappedResolution_comp_quasiIso
    (principalScalarExtension R S f) (principalScalarExtension S T g) P
    (principalScalarLocalDegreewiseProjective R S f a a_leftRegular)
    (principalScalarLocalAugmentation_quasiIso R S f a a_leftRegular fa_leftRegular)
    (principalScalarSecondLocalAugmentation_quasiIso R S T f g a a_leftRegular fa_leftRegular gfa_leftRegular))

private theorem differential_two_one_zero : P.complex.d 2 1 = 0 :=
  (projectiveResolution_isZero_above R a a_leftRegular 2 (by decide)).eq_of_src _ _

/-- **Original source coefficient map.**

For $x\in M$, the coefficient map $\theta_x:P_1\to M$ is the existing
regular-Hom map with ring-unit value $x$.

Source: derived here.
-/
def coefficient (x : M) : P.complex.X 1 ⟶ M := regularHomFrom R M x

/-- **Inverse composite adjoint coefficient map.**

For $x\in M$, take the inverse Hom adjunction for the actual two additive
adjunctions. Its coefficient map $E_g(E_f(P_1))\to N$ is defined before the target Ext class.

Source: derived here.
-/
def compositeCoefficient (x : M) :
    (principalScalarExtension.{0, 0, 0} S T g).obj
      ((principalScalarExtension.{0, 0, 0} R S f).obj (P.complex.X 1)) ⟶ N :=
  (((principalScalarExtensionRestrictionAdjunction R S f).comp
    (principalScalarExtensionRestrictionAdjunction S T g)).homEquiv (P.complex.X 1) N).symm
      (coefficient x)

/-- **Native source class from the actual regular-Hom coefficient.**

For $x\in M$, define $\xi_x$ on $P$ by the native first Ext constructor.

Source: derived here.
-/
def sourceClass (x : M) : Ext.{0} (quotient.{0, 0} R a) M 1 :=
  P.extMk (coefficient x) 2 rfl (by rw [differential_two_one_zero, zero_comp])

/-- **Native target class from the independently constructed composite coefficient.**

For $x\in M$, define $\gamma_x$ on the actual composite mapped model $Q$.
The coefficient is the inverse composite Hom adjunction map and its next differential is zero.

Source: derived here.
-/
def targetClass (x : M) : Ext.{0}
    ((principalScalarExtension S T g).obj ((principalScalarExtension R S f).obj (quotient R a))) N 1 :=
  Q.extMk (compositeCoefficient x) 2 rfl (by
    change (principalScalarExtension S T g).map
      ((principalScalarExtension R S f).map (P.complex.d 2 1)) ≫ compositeCoefficient x = 0
    rw [differential_two_one_zero, Functor.map_zero, Functor.map_zero, zero_comp])

/-- **Left matrix multiplication as a right-linear coefficient map.**

For $A\in K_2$, the map $N\to N$, $x\mapsto Ax$, is right $T$-linear
because left and right matrix multiplication associate. It need not be invertible.

Source: derived here.
-/
def leftCoefficient (A : K₂) : N ⟶ N := ModuleCat.ofHom
  { toFun := fun x => A * x
    map_add' := fun x y => mul_add A x y
    map_smul' := fun c x => by
      change A * (x * e₂ c.unop) = (A * x) * e₂ c.unop
      exact (mul_assoc A x (e₂ c.unop)).symm }

/-- **First noncommuting coefficient map.**

Let $A=E_{12}$ and let $a_N$ multiply coefficients by $A$ on the left.

Source: derived here.
-/
def coefficientA : N ⟶ N := leftCoefficient (Matrix.single 0 1 1)

/-- **Second noncommuting coefficient map.**

Let $B=E_{21}$ and let $b_N$ multiply coefficients by $B$ on the left.

Source: derived here.
-/
def coefficientB : N ⟶ N := leftCoefficient (Matrix.single 1 0 1)

/-- **The composite local derived comparison on the original source model.**

Use the actual two stage image-projectivity and augmentation hypotheses to
instantiate the composite local Ext adjunction. This is a specialization of the existing factory.

Source: derived here.
-/
abbrev comparison :=
  ((principalScalarExtensionRestrictionAdjunction R S f).comp
    (principalScalarExtensionRestrictionAdjunction S T g)).extAddEquivOfLocalMappedResolution P
      (localMappedResolution_comp_projective
        (principalScalarExtension R S f) (principalScalarExtension S T g) P
        (principalScalarLocalDegreewiseProjective R S f a a_leftRegular)
        (principalScalarLocalAugmentation_quasiIso R S f a a_leftRegular fa_leftRegular)
        (principalScalarSecondLocalDegreewiseProjective R S T f g a a_leftRegular fa_leftRegular))
      (localMappedResolution_comp_quasiIso
        (principalScalarExtension R S f) (principalScalarExtension S T g) P
        (principalScalarLocalDegreewiseProjective R S f a a_leftRegular)
        (principalScalarLocalAugmentation_quasiIso R S f a a_leftRegular fa_leftRegular)
        (principalScalarSecondLocalAugmentation_quasiIso R S T f g a a_leftRegular fa_leftRegular gfa_leftRegular)) N 1

/-- **The composite comparison reads the actual target generator.**

For every $x\in M$, the independently constructed native class $\gamma_x$
has image $\xi_x$ under the local composite Ext adjunction.

Source: derived here.
-/
theorem targetClass_read (x : M) : comparison (targetClass x) = sourceClass x := by
  rw [targetClass, Adjunction.extAddEquivOfLocalMappedResolution_extMk]
  simp only [compositeCoefficient, Equiv.apply_symm_apply]
  rfl

private theorem evaluated_scalar_zero : e₂ (g (f a)) = 0 := by
  rw [f_a, g_b]
  ext i j
  simp [e₂, c]

private theorem source_action_zero : coefficientRightAction R a M = 0 := by
  ext x
  change x * e₂ (g (f a)) = 0
  rw [evaluated_scalar_zero, mul_zero]

/-- **Primitive source matrix is nonzero.**

The $(2,1)$ entry of $v=E_{21}$ is $1\ne0$ in $\mathbb Z/2$.

Source: derived here.
-/
theorem v_ne_zero : v ≠ 0 := by
  intro h
  have he := congrArg (fun x : M => x 1 0) h
  change (1 : ZMod 2) = 0 at he
  exact one_ne_zero he

/-- **Native source class detects each nonzero matrix coefficient.**

Since $XI$ acts as zero on $M$, the native source generator of a nonzero
matrix cannot be a boundary from degree zero. The regular-Hom unit value
reads the coefficient and the native Ext boundary criterion detects its nonvanishing.

Source: derived here.
-/
theorem sourceClass_ne_zero (x : M) (hx : x ≠ 0) : sourceClass x ≠ 0 := by
  intro he
  obtain ⟨h, hh⟩ := (P.extMk_eq_zero_iff (coefficient x) 2 rfl
    (by rw [differential_two_one_zero, zero_comp]) 0 rfl).1 he
  rw [projectiveResolution_d_one_zero] at hh
  have hv := congrArg (regularHomEquiv R M) hh
  have hc : regularHomEquiv R M (coefficient x) = x := (regularHomEquiv R M).apply_symm_apply x
  rw [regularHomEquiv_leftMultiplication, hc, source_action_zero,
    AddMonoidHom.zero_apply] at hv
  exact hx hv.symm

/-- **Actual target generator of the primitive matrix is nonzero.**

The constructed target class $\gamma_v$ has composite local Ext image
$\xi_v\ne0$, with $v=E_{21}$. Its coefficient map and native generator were defined before readout.

Source: derived here.
-/
theorem targetClass_v_ne_zero : targetClass v ≠ 0 := by
  intro h
  have he := targetClass_read v
  rw [h, map_zero] at he
  exact sourceClass_ne_zero v v_ne_zero he.symm

/-- **The original zero matrix gives the zero target class.**

The zero coefficient has a zero regular-Hom map and a zero native source generator.
The actual composite local comparison reflects its zero target generator.

Source: derived here.
-/
theorem targetClass_zero : targetClass 0 = 0 := by
  apply comparison.injective
  rw [targetClass_read, map_zero]
  have hc : coefficient 0 = 0 := (regularHomEquiv R M).symm.map_zero
  rw [sourceClass, hc, P.extMk_zero]

/-- **Actual paired target operation.**

For a source parameter $d$ commuting with $a=XI$ and a right-linear
coefficient map $h:N\to N$, the paired operation on a target Ext class
pulls back along the composite scalar image of $q_{d,d}$ and postcomposes with $h$.

Source: derived here.
-/
def pairedTarget (d : R) (hd : d * a = a * d) (h : N ⟶ N)
    (e : Ext.{0} ((principalScalarExtension S T g).obj
      ((principalScalarExtension R S f).obj (quotient R a))) N 1) :
    Ext.{0} ((principalScalarExtension S T g).obj
      ((principalScalarExtension R S f).obj (quotient R a))) N 1 :=
  (Ext.mk₀ ((principalScalarExtension R S f ⋙ principalScalarExtension S T g).map
      (principalQuotientMap R a a d d hd))).comp (e.comp (Ext.mk₀ h) (add_zero 1)) (zero_add 1)

private theorem pairedSourceClass_value (d : R) (hd : d * a = a * d) (h : N ⟶ N) (x : M) :
    (Ext.mk₀ (principalQuotientMap R a a d d hd)).comp
      ((sourceClass x).comp
        (Ext.mk₀ (((ModuleCat.restrictScalars g.op) ⋙ ModuleCat.restrictScalars f.op).map h))
          (add_zero 1)) (zero_add 1) = sourceClass (h.hom (op d • x)) := by
  let φ := principalProjectivePresentationHom R a a d d hd a_leftRegular a_leftRegular
  have hc : φ.hom.f 1 ≫
      (coefficient x ≫ ((ModuleCat.restrictScalars g.op) ⋙ ModuleCat.restrictScalars f.op).map h) =
      coefficient (h.hom (op d • x)) := by
    rw [principalProjectivePresentationHom_f_one]
    apply (regularHomEquiv R M).injective
    change h.hom ((regularHomFrom R M x).hom
        ((leftMultiplication R d).hom (ULift.up (1 : Rᵐᵒᵖ)))) =
      (regularHomFrom R M (h.hom (op d • x))).hom (ULift.up (1 : Rᵐᵒᵖ))
    simp only [regularHomFrom_apply, one_smul]
    change h.hom ((1 : Rᵐᵒᵖ) * op d • x) = h.hom (op d • x)
    rw [one_mul]
  rw [sourceClass, P.extMk_comp_mk₀, ProjectiveResolution.mk₀_comp_extMk _ 2 rfl _ φ, hc]

/-- **The paired local comparison has the original two-sided matrix value.**

For a source parameter $d$ commuting with $XI$, a right-linear coefficient map
$h$ and $x\in M$, the actual paired target class has composite local image
$\xi_{h(xd)}$. The right source action and left coefficient action retain their separate positions.

Source: derived here.
-/
theorem pairedTarget_read (d : R) (hd : d * a = a * d) (h : N ⟶ N) (x : M) :
    comparison (pairedTarget d hd h (targetClass x)) = sourceClass (h.hom (op d • x)) := by
  change comparison
    ((Ext.mk₀ ((principalScalarExtension R S f ⋙ principalScalarExtension S T g).map
      (principalQuotientMap R a a d d hd))).comp
      ((targetClass x).comp (Ext.mk₀ h) (add_zero 1)) (zero_add 1)) = _
  rw [Adjunction.extAddEquivOfLocalMappedResolution_paired
    ((principalScalarExtensionRestrictionAdjunction R S f).comp
      (principalScalarExtensionRestrictionAdjunction S T g)) P P
    _ _ _ _ (principalProjectivePresentationHom R a a d d hd a_leftRegular a_leftRegular),
    targetClass_read]
  exact pairedSourceClass_value d hd h x

/-- **The paired operation gives the actual corresponding target generator.**

For the same two inputs, the paired image of $\gamma_x$ equals the target
generator constructed from the matrix $h(xd)$, because both have that actual native Ext readout.

Source: derived here.
-/
theorem pairedTarget_class (d : R) (hd : d * a = a * d) (h : N ⟶ N) (x : M) :
    pairedTarget d hd h (targetClass x) = targetClass (h.hom (op d • x)) := by
  apply comparison.injective
  rw [pairedTarget_read, targetClass_read]

private theorem evaluated_r : e₂ (g (f r)) = (Matrix.single 0 1 1 : K₂) := by
  ext i j
  simp [e₂, f, g, r, Matrix.single]

private theorem evaluated_t : e₂ (g (f t)) = (Matrix.single 1 0 1 : K₂) := by
  ext i j
  simp [e₂, f, g, t, Matrix.single]

/-- **First paired operation reads the first nonzero matrix.**

For $r=E_{12}$, coefficient map $A=E_{12}$ and input $v=E_{21}$,
the paired value $A(vr)$ is $w=E_{12}$ in $M_2(\mathbb Z/2)$.

Source: derived here.
-/
theorem coefficientA_v_r : coefficientA.hom (op r • v) = w := by
  change (Matrix.single 0 1 1 : K₂) * ((Matrix.single 1 0 1 : K₂) * e₂ (g (f r))) =
    Matrix.single 0 1 1
  rw [evaluated_r]
  simp only [Matrix.single_mul_single_same, one_mul]

/-- **Second paired operation returns the primitive matrix.**

For $t=E_{21}$, coefficient map $B=E_{21}$ and input $w=E_{12}$,
the paired value $B(wt)$ is $v=E_{21}$.

Source: derived here.
-/
theorem coefficientB_w_t : coefficientB.hom (op t • w) = v := by
  change (Matrix.single 1 0 1 : K₂) * ((Matrix.single 0 1 1 : K₂) * e₂ (g (f t))) =
    Matrix.single 1 0 1
  rw [evaluated_t]
  simp only [Matrix.single_mul_single_same, one_mul]

/-- **The reversed first paired operation kills the primitive matrix.**

For $t=E_{21}$ and coefficient map $B=E_{21}$, the value $B(vt)$
on $v=E_{21}$ is zero, independently of the paired-square equality.

Source: derived here.
-/
theorem coefficientB_v_t_zero : coefficientB.hom (op t • v) = 0 := by
  change (Matrix.single 1 0 1 : K₂) * ((Matrix.single 1 0 1 : K₂) * e₂ (g (f t))) = 0
  rw [evaluated_t]
  simp [Matrix.single_mul_single_of_ne]

/-- **Ordered paired target operations return the original nonzero class.**

The paired operation $(r,A)$ takes $\gamma_v$ to $\gamma_w$, and the
operation $(t,B)$ then returns $\gamma_v$. Both values are actual constructed native classes.

Source: derived here.
-/
theorem ordered_paired_target_class :
    pairedTarget t condition_t coefficientB
      (pairedTarget r condition_r coefficientA (targetClass v)) = targetClass v := by
  rw [pairedTarget_class, coefficientA_v_r, pairedTarget_class, coefficientB_w_t]

/-- **The reversed first paired target operation gives zero.**

The operation $(t,B)$ on $\gamma_v$ gives the zero class, because its
independently computed matrix coefficient is zero.

Source: derived here.
-/
theorem reversed_first_paired_target_zero :
    pairedTarget t condition_t coefficientB (targetClass v) = 0 := by
  rw [pairedTarget_class, coefficientB_v_t_zero, targetClass_zero]

/-- **The ordered paired result is nonzero.**

The ordered two-step paired operation has value $\gamma_v\ne0$,
where $v=E_{21}$ is the original primitive matrix coefficient.

Source: derived here.
-/
theorem ordered_paired_target_nonzero :
    pairedTarget t condition_t coefficientB
      (pairedTarget r condition_r coefficientA (targetClass v)) ≠ 0 := by
  rw [ordered_paired_target_class]
  exact targetClass_v_ne_zero

private theorem commuting_product (d e : R) (hd : d * a = a * d) (he : e * a = a * e) :
    (d * e) * a = a * (d * e) := by
  calc
    _ = d * (e * a) := mul_assoc d e a
    _ = d * (a * e) := by rw [he]
    _ = (d * a) * e := (mul_assoc d a e).symm
    _ = (a * d) * e := by rw [hd]
    _ = _ := mul_assoc a d e

private theorem condition_rt : (r * t) * a = a * (r * t) :=
  commuting_product r t condition_r condition_t

private theorem condition_tr : (t * r) * a = a * (t * r) :=
  commuting_product t r condition_t condition_r

/-- **Merged ordered coefficient and source parameters have a nonzero value.**

For $v=E_{21}$, $r=E_{12}$, $t=E_{21}$, $A=E_{12}$ and $B=E_{21}$,
the single paired coefficient map $B\circ A$ and source parameter $rt$
have value $BA(vrt)=v$. Right source products and left coefficient products
are evaluated separately in $M_2(\mathbb Z/2)$.

Source: derived here.
-/
theorem coefficientBA_v_rt :
    (coefficientA ≫ coefficientB).hom (op (r * t) • v) = v := by
  change (Matrix.single 1 0 1 : K₂) *
    ((Matrix.single 0 1 1 : K₂) * ((Matrix.single 1 0 1 : K₂) * e₂ (g (f (r * t))))) =
      Matrix.single 1 0 1
  rw [map_mul, map_mul, map_mul, evaluated_r, evaluated_t]
  simp only [Matrix.single_mul_single_same, one_mul]

/-- **Merged reversed input order has zero value.**

With the same matrices, the single coefficient map $A\circ B$ and source
parameter $tr$ have value $AB(vtr)=0$. This is an independent matrix calculation.

Source: derived here.
-/
theorem coefficientAB_v_tr_zero :
    (coefficientB ≫ coefficientA).hom (op (t * r) • v) = 0 := by
  change (Matrix.single 0 1 1 : K₂) *
    ((Matrix.single 1 0 1 : K₂) * ((Matrix.single 1 0 1 : K₂) * e₂ (g (f (t * r))))) = 0
  rw [map_mul, map_mul, map_mul, evaluated_t, evaluated_r]
  simp [Matrix.single_mul_single_of_ne]

/-- **The merged ordered native operation preserves the constructed target class.**

The source parameter $rt$ and coefficient map $B\circ A$ act on the
actual class $\gamma_v$ as the identity at this input, because their separately
computed matrix value is $v$.

Source: derived here.
-/
theorem merged_ordered_target_class :
    pairedTarget (r * t) condition_rt (coefficientA ≫ coefficientB) (targetClass v) =
      targetClass v := by
  rw [pairedTarget_class, coefficientBA_v_rt]

/-- **The merged reversed native operation kills the constructed target class.**

The source parameter $tr$ and coefficient map $A\circ B$ give zero on
$\gamma_v$, because their independently computed coefficient matrix is zero.

Source: derived here.
-/
theorem merged_reversed_target_zero :
    pairedTarget (t * r) condition_tr (coefficientB ≫ coefficientA) (targetClass v) = 0 := by
  rw [pairedTarget_class, coefficientAB_v_tr_zero, targetClass_zero]

/-- **Two independently evaluated ordered routes agree.**

The two successive paired operations $(r,A)$ then $(t,B)$ and the
single merged operation $(rt,B\circ A)$ have the same actual target class.
Each route was evaluated from its own native input operation.

Source: derived here.
-/
theorem ordered_routes_agree :
    pairedTarget t condition_t coefficientB
      (pairedTarget r condition_r coefficientA (targetClass v)) =
        pairedTarget (r * t) condition_rt (coefficientA ≫ coefficientB) (targetClass v) := by
  rw [ordered_paired_target_class, merged_ordered_target_class]

/-- **Merged source and coefficient order is detected by the target Ext class.**

The merged ordered input $(rt,B\circ A)$ has nonzero value $\gamma_v$,
whereas the reversed merged input $(tr,A\circ B)$ has zero value.

Source: derived here.
-/
theorem merged_orders_differ :
    pairedTarget (r * t) condition_rt (coefficientA ≫ coefficientB) (targetClass v) ≠
      pairedTarget (t * r) condition_tr (coefficientB ≫ coefficientA) (targetClass v) := by
  rw [merged_ordered_target_class, merged_reversed_target_zero]
  exact targetClass_v_ne_zero

/-- **Intermediate coefficient map from the second Hom adjunction.**

For $x\in M$, apply the actual $E_g\dashv U_g$ Hom adjunction to the
independently constructed composite coefficient. Its result is a map
$E_f(P_1)\to U_gN$ on the original first mapped model.

Source: derived here.
-/
def firstAdjointCoefficient (x : M) : Q₁.complex.X 1 ⟶ (ModuleCat.restrictScalars g.op).obj N :=
  (principalScalarExtensionRestrictionAdjunction S T g).homEquiv
    ((principalScalarExtension R S f).obj (P.complex.X 1)) N (compositeCoefficient x)

/-- **Independent native intermediate Ext class.**

Define $\beta_x\in\operatorname{Ext}^1_S(E_f(R/aR),U_gN)$ using the
native generator on $Q_1$ and the intermediate coefficient map. The next
differential is zero on this actual model, so the coefficient is closed.

Source: derived here.
-/
def firstStageClass (x : M) :
    Ext.{0} ((principalScalarExtension R S f).obj (quotient R a))
      ((ModuleCat.restrictScalars g.op).obj N) 1 :=
  Q₁.extMk (firstAdjointCoefficient x) 2 rfl (by
    change (principalScalarExtension R S f).map (P.complex.d 2 1) ≫ firstAdjointCoefficient x = 0
    rw [differential_two_one_zero, Functor.map_zero, zero_comp])

/-- **Actual second-stage local Ext comparison.**

The comparison for $E_g\dashv U_g$ uses the original first mapped model
$Q_1$ and its earned second-stage projectivity and augmentation data.

Source: derived here.
-/
abbrev secondComparison :=
  (principalScalarExtensionRestrictionAdjunction S T g).extAddEquivOfLocalMappedResolution Q₁
    (principalScalarSecondLocalDegreewiseProjective R S T f g a a_leftRegular fa_leftRegular)
    (principalScalarSecondLocalAugmentation_quasiIso R S T f g a a_leftRegular fa_leftRegular gfa_leftRegular)
      N 1

/-- **Actual first-stage local Ext comparison.**

The comparison for $E_f\dashv U_f$ uses $P$, the original first-stage
projectivity and augmentation data, and coefficient object $U_gN$.

Source: derived here.
-/
abbrev firstComparison := principalScalarLocalExtAddEquiv R S f a a_leftRegular fa_leftRegular
  ((ModuleCat.restrictScalars g.op).obj N) 1

/-- **The second local comparison reads the independent intermediate class.**

For every $x\in M$, the actual class $\gamma_x$ on the composite model
has second-stage image $\beta_x$. The native identity-base model comparison
first identifies the composite and iterated generators.

Source: derived here.
-/
theorem secondComparison_targetClass (x : M) :
    secondComparison (targetClass x) = firstStageClass x := by
  rw [targetClass, Adjunction.localMappedResolution_composite_extMk P
    (principalScalarLocalDegreewiseProjective R S f a a_leftRegular)
    (principalScalarLocalAugmentation_quasiIso R S f a a_leftRegular fa_leftRegular)
    (principalScalarSecondLocalDegreewiseProjective R S T f g a a_leftRegular fa_leftRegular)
    (principalScalarSecondLocalAugmentation_quasiIso R S T f g a a_leftRegular fa_leftRegular gfa_leftRegular)]
  rw [Adjunction.extAddEquivOfLocalMappedResolution_extMk]
  rfl

/-- **The first local comparison reads the original source class.**

The independently generated intermediate class $\beta_x$ has first-stage
image $\xi_x$. Native composite Hom adjunction identifies the two coefficient maps.

Source: derived here.
-/
theorem firstComparison_firstStageClass (x : M) :
    firstComparison (firstStageClass x) = sourceClass x := by
  rw [firstStageClass, Adjunction.extAddEquivOfLocalMappedResolution_extMk]
  change P.extMk
    (((principalScalarExtensionRestrictionAdjunction R S f).homEquiv (P.complex.X 1)
      ((ModuleCat.restrictScalars g.op).obj N))
      ((principalScalarExtensionRestrictionAdjunction S T g).homEquiv
        ((principalScalarExtension R S f).obj (P.complex.X 1)) N (compositeCoefficient x))) 2 rfl _ = _
  have hEquiv := congrFun (congrFun
    (Adjunction.comp_homEquiv
      (principalScalarExtensionRestrictionAdjunction R S f)
      (principalScalarExtensionRestrictionAdjunction S T g)) (P.complex.X 1)) N
  have hcomp := congrFun (congrArg Equiv.toFun hEquiv) (compositeCoefficient x)
  change ((principalScalarExtensionRestrictionAdjunction R S f).comp
      (principalScalarExtensionRestrictionAdjunction S T g)).homEquiv
        (P.complex.X 1) N (compositeCoefficient x) =
    (principalScalarExtensionRestrictionAdjunction R S f).homEquiv (P.complex.X 1)
      ((ModuleCat.restrictScalars g.op).obj N)
      ((principalScalarExtensionRestrictionAdjunction S T g).homEquiv
        ((principalScalarExtension R S f).obj (P.complex.X 1)) N (compositeCoefficient x)) at hcomp
  rw [← hcomp]
  simp only [compositeCoefficient, Equiv.apply_symm_apply]
  rfl

/-- **The intermediate class of the primitive matrix is nonzero.**

The independently generated class $\beta_v$ is nonzero, because its
actual first-stage local Ext image is the nonzero native source class $\xi_v$.

Source: derived here.
-/
theorem firstStageClass_v_ne_zero : firstStageClass v ≠ 0 := by
  intro h
  have he := firstComparison_firstStageClass v
  rw [h, map_zero] at he
  exact sourceClass_ne_zero v v_ne_zero he.symm

/-- **Iterated local adjunctions recover the nonzero original source class.**

The two actual locally derived adjunctions send $\gamma_v$ through the
independent intermediate class $\beta_v$ to $\xi_v\ne0$. The classes are
constructed native generators before their comparison values are established.

Source: derived here.
-/
theorem iterated_targetClass_v :
    firstComparison (secondComparison (targetClass v)) = sourceClass v := by
  rw [secondComparison_targetClass, firstComparison_firstStageClass]

end ModuleCat.RegularElement.PairedScalarAdjunctionMatrix
