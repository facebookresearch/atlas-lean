/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.CategoryTheory.Abelian.HomExtBoundaryCoefficientDiagrams
public import MathlibExt.CategoryTheory.Abelian.HomExtBoundaryFunctorComparison
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic

/-!
# A nonsplit integral presentation and its Hom/tensor boundaries

The original sequence is the actual cokernel short exact sequence of
`4 : ℤ ⟶ ℤ`. It has no retraction in `ModuleCat ℤ`. With coefficient module
`T = (ZMod 4)²`, the native contravariant Ext boundary is an additive equivalence
from `Hom(ℤ,T)` onto `Ext¹(cokernel 4,T)`. Its two basis values are nonzero.
The coefficient endomorphisms `P(y,z)=(y,0)` and `Q(y,z)=(z,0)` have `PQ=0`
and `QP=Q`, and these orders act differently on the second boundary class.

Products of coefficient morphisms use diagrammatic order:
`f g := f ≫ g = g ∘ f`; the left factor acts first.

Tensoring the original integral embedding with `T` sends it to zero. This
failure of monicity is kept separate from preservation of a degreewise split
sequence of complexes. The tensor-unit chart transports the nonzero native Ext
boundary without asserting that tensor preserves this original short exact sequence.

Source: the actual native Ext boundary and exactness, the native cokernel short
exact sequence, and native ModuleCat tensor/unit structures. All computations
use the original maps and genuinely nonzero order-four coefficient vectors.
-/

@[expose] public section

namespace CategoryTheory.NonsplitIntegralHomTensorBoundary

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory
open scoped TensorProduct

local instance : HasExt.{0} (ModuleCat.{0} ℤ) :=
  hasExt_of_enoughInjectives (ModuleCat.{0} ℤ)

/-- **Integral source and modular coefficient module.**
In `ModuleCat.{0} ℤ`, the objects are
\[
  U=\mathbb Z,\qquad T=(\mathbb Z/4)^2.
\]
The first object is the native tensor unit and a native free projective module.

Source: native `ModuleCat.of` and the standard integer action on `ZMod 4`. -/
abbrev U : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- **Actual order-four coefficient module.**
In `ModuleCat.{0} ℤ`, the coefficient object is
\[
  T=(\mathbb Z/4)^2.
\]

Source: the native integer module structure on the product `ZMod 4 × ZMod 4`. -/
abbrev T : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 4 × ZMod 4)

/-- **The actual integral embedding.**
For `U = ℤ` in `ModuleCat ℤ`, the original morphism is
\[
  i:U\to U,\qquad i(x)=4x.
\]

Source: the native scalar multiple of the identity linear map. -/
def fourEmbedding : U ⟶ U :=
  ModuleCat.ofHom ((4 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

/-- **Component of the integral embedding.**
For the actual morphism `i = fourEmbedding` on `U = ℤ`, and `x : ℤ`,
\[
  i(x)=4x.
\]

Source: native scalar action on the identity linear map. -/
lemma fourEmbedding_apply (x : ℤ) : fourEmbedding x = 4 * x := by
  change (4 : ℤ) • x = 4 * x
  simp only [smul_eq_mul]

/-- **Actual monicity of multiplication by four.**
In `ModuleCat ℤ`, the original morphism `i(x)=4x` is monic:
\[
  4x=4y\Longrightarrow x=y.
\]

Source: native ModuleCat monicity/injectivity and nonzero integer cancellation. -/
instance : Mono fourEmbedding :=
  (ModuleCat.mono_iff_injective fourEmbedding).2 (by
    intro x y h
    rw [fourEmbedding_apply, fourEmbedding_apply] at h
    exact mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) h)

/-- **The original nonsplit cokernel sequence.**
With `i = fourEmbedding : ℤ ⟶ ℤ` in `ModuleCat ℤ`, the actual short complex is
\[
  S=(\mathbb Z\xrightarrow{4}\mathbb Z
    \xrightarrow{\pi}\operatorname{coker}(4)).
\]
The second map is the native cokernel projection of the original `i`.

Source: native `ShortComplex.mk`, `cokernel.π`, and `cokernel.condition`. -/
noncomputable def integralSequence : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk fourEmbedding (cokernel.π fourEmbedding) (cokernel.condition fourEmbedding)

/-- **Actual short exactness of the integral sequence.**
For the original `S = integralSequence` in `ModuleCat ℤ`,
\[
  0\to\mathbb Z\xrightarrow{4}\mathbb Z\xrightarrow{\pi}
    \operatorname{coker}(4)\to0
\]
is short exact, with the native cokernel and the proved integral monomorphism.

Source: native `exact_of_g_is_cokernel` and `cokernelIsCokernel`. -/
lemma integralSequence_shortExact : integralSequence.ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel integralSequence
    (cokernelIsCokernel fourEmbedding)
  mono_f := by
    change Mono fourEmbedding
    infer_instance
  epi_g := by
    change Epi (cokernel.π fourEmbedding)
    infer_instance

/-- **No retraction of the original integral embedding.**
For the original `S` in `ModuleCat ℤ`, the obstruction is
\[
  \neg\exists r:\mathbb Z\to\mathbb Z,\quad 4r=1.
\]
Thus the original short exact sequence is genuinely nonsplit.

Source: evaluation of an actual retraction at `1` and integer linearity. -/
lemma integralSequence_no_retraction :
    ¬ ∃ r : integralSequence.X₂ ⟶ integralSequence.X₁,
      integralSequence.f ≫ r = 𝟙 integralSequence.X₁ := by
  rintro ⟨r, hr⟩
  have h := congrArg (fun f : U ⟶ U ↦ f (1 : ℤ)) hr
  change r ((4 : ℤ) • (1 : ℤ)) = 1 at h
  rw [r.hom.map_smul] at h
  change 4 * r 1 = 1 at h
  omega

/-- **Four annihilates the actual coefficient module.**
For `T = (ZMod 4)²` with its standard integer module structure, every `x : T`
satisfies
\[
  4x=0.
\]

Source: the finite native `ZMod 4` integer action on both coordinates. -/
lemma four_coefficient (x : T) : (4 : ℤ) • x = 0 := by
  have h : ∀ y : ZMod 4 × ZMod 4, (4 : ℤ) • y = 0 := by decide
  exact h x

/-- **Every actual Hom restriction along four is zero.**
For the original integral embedding `i : U ⟶ U`, coefficient module
`T=(ZMod 4)²`, and any actual `r : U ⟶ T`,
\[
  i\,r=0.
\]

Source: integer linearity and the proved annihilation of `T` by four. -/
lemma restriction_four_zero (r : U ⟶ T) : fourEmbedding ≫ r = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change r ((4 : ℤ) • x) = 0
  rw [r.hom.map_smul, four_coefficient]

/-- **The two original coefficient basis morphisms.**
With `U=ℤ`, `T=(ZMod 4)²`, and basis vectors `e₁=(1,0)`, `e₂=(0,1)`, the maps
\[
  a_1(r)=r e_1,\qquad a_2(r)=r e_2
\]
are ordinary integer-linear morphisms `U ⟶ T`.

Source: native `LinearMap.toSpanSingleton`. -/
def firstAxis : U ⟶ T :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (ZMod 4 × ZMod 4) (1, 0))

/-- **Second original coefficient basis morphism.**
For `U=ℤ` and `T=(ZMod 4)²` in `ModuleCat ℤ`, the actual morphism is
\[
  a_2(r)=r(0,1):U\to T.
\]

Source: native `LinearMap.toSpanSingleton` at the original second basis vector. -/
def secondAxis : U ⟶ T :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (ZMod 4 × ZMod 4) (0, 1))

/-- **Nonzero first coefficient basis.**
For the original `a₁ : ℤ ⟶ (ZMod 4)²`,
\[
  a_1(1)=(1,0)\ne0.
\]

Source: native singleton-span evaluation and the actual modular vector. -/
lemma firstAxis_one : firstAxis (1 : ℤ) = ((1, 0) : ZMod 4 × ZMod 4) :=
  LinearMap.toSpanSingleton_apply_one _ _ _

/-- **Nonzero actual first basis morphism.**
For `a₁ : U=ℤ ⟶ T=(ZMod 4)²`,
\[
  a_1\ne0.
\]

Source: evaluation at `1` gives the original nonzero coefficient vector `(1,0)`. -/
lemma firstAxis_ne_zero : firstAxis ≠ 0 := by
  intro h
  have hz := congrArg (fun f : U ⟶ T ↦ f (1 : ℤ)) h
  rw [firstAxis_one] at hz
  exact (by decide : ((1, 0) : ZMod 4 × ZMod 4) ≠ 0) hz

/-- **Nonzero second coefficient basis.**
For the original `a₂ : ℤ ⟶ (ZMod 4)²`,
\[
  a_2(1)=(0,1)\ne0.
\]

Source: native singleton-span evaluation and the actual modular vector. -/
lemma secondAxis_one : secondAxis (1 : ℤ) = ((0, 1) : ZMod 4 × ZMod 4) :=
  LinearMap.toSpanSingleton_apply_one _ _ _

/-- **Nonzero actual second basis morphism.**
For `a₂ : U=ℤ ⟶ T=(ZMod 4)²`,
\[
  a_2\ne0.
\]

Source: evaluation at `1` gives the original nonzero coefficient vector `(0,1)`. -/
lemma secondAxis_ne_zero : secondAxis ≠ 0 := by
  intro h
  have hz := congrArg (fun f : U ⟶ T ↦ f (1 : ℤ)) h
  rw [secondAxis_one] at hz
  exact (by decide : ((0, 1) : ZMod 4 × ZMod 4) ≠ 0) hz

/-- **The entire original native Ext boundary is bijective.**
For the actual nonsplit `S`, coefficient `T=(ZMod 4)²`, and native `HasExt.{0}`
chosen from enough injectives of `ModuleCat ℤ`, the map
\[
  \partial_{S,T}:\operatorname{Hom}(\mathbb Z,T)\to
    \operatorname{Ext}^1(\operatorname{coker}(4),T)
\]
is bijective. Surjectivity uses projectivity of the actual middle module `ℤ`.

Source: the proved extension criterion, native `Ext.δ_exact₃`, and native
positive Ext vanishing for a projective source. -/
lemma integralBoundary_bijective :
    Function.Bijective (integralSequence_shortExact.homExtensionBoundary T) := by
  constructor
  · intro a b hab
    have hz : integralSequence_shortExact.homExtensionBoundary T (a - b) = 0 := by
      rw [map_sub, hab, sub_self]
    obtain ⟨r, hr⟩ :=
      (integralSequence_shortExact.homExtensionBoundary_eq_zero_iff (a - b)).1 hz
    apply sub_eq_zero.mp
    exact hr.symm.trans (restriction_four_zero r)
  · intro e
    have he : (Ext.mk₀ integralSequence.g).comp e (zero_add 1) = 0 :=
      Ext.eq_zero_of_projective _
    obtain ⟨a, ha⟩ := Ext.δ_exact₃ integralSequence_shortExact e he rfl
    obtain ⟨b, hb⟩ := (Ext.mk₀_bijective integralSequence.X₁ T).2 a
    refine ⟨b, ?_⟩
    rw [ShortComplex.ShortExact.homExtensionBoundary_apply, hb]
    exact ha

/-- **Actual additive computation of the nonsplit Ext group.**
For the original integral sequence `S` and `T=(ZMod 4)²`, the earned additive
equivalence is
\[
  \operatorname{Hom}(\mathbb Z,T)\simeq_+
    \operatorname{Ext}^1(\operatorname{coker}(4),T).
\]
Its function is the original native signed boundary, not a supplied Ext model.

Source: native `AddEquiv.ofBijective` applied to the proved boundary bijectivity. -/
noncomputable def integralBoundaryEquiv :
    (U ⟶ T) ≃+ Ext integralSequence.X₃ T 1 :=
  AddEquiv.ofBijective (integralSequence_shortExact.homExtensionBoundary T)
    integralBoundary_bijective

/-- **The two actual nonzero boundary classes.**
For the original nonsplit `S`, coefficient `T=(ZMod 4)²`, and basis maps `a₁,a₂`,
the classes are
\[
  c_1=\partial_{S,T}(a_1),\qquad c_2=\partial_{S,T}(a_2).
\]

Source: the native signed boundary under the original Hom/Ext chart. -/
noncomputable def firstBoundary : Ext integralSequence.X₃ T 1 :=
  integralSequence_shortExact.homExtensionBoundary T firstAxis

/-- **Second actual nonsplit boundary class.**
For the original nonsplit integral `S`, coefficient `T=(ZMod 4)²`, and second
basis morphism `a₂`, the native class is
\[
  c_2=\partial_{S,T}(a_2)\in\operatorname{Ext}^1(\operatorname{coker}(4),T).
\]

Source: the native signed Hom-extension boundary of the original second basis map. -/
noncomputable def secondBoundary : Ext integralSequence.X₃ T 1 :=
  integralSequence_shortExact.homExtensionBoundary T secondAxis

/-- **First native boundary is genuinely nonzero.**
For the original nonsplit `S`, coefficient `T=(ZMod 4)²`, and first basis map,
\[
  c_1\ne0.
\]

Source: the actual boundary injectivity and the nonzero original first basis map. -/
lemma firstBoundary_ne_zero : firstBoundary ≠ 0 := by
  intro h
  have hz := integralBoundary_bijective.1
    (show integralSequence_shortExact.homExtensionBoundary T firstAxis =
      integralSequence_shortExact.homExtensionBoundary T 0 by simpa using h)
  exact firstAxis_ne_zero hz

/-- **Second native boundary is genuinely nonzero.**
For the original nonsplit `S`, coefficient `T=(ZMod 4)²`, and second basis map,
\[
  c_2\ne0.
\]

Source: the actual boundary injectivity and the nonzero original second basis map. -/
lemma secondBoundary_ne_zero : secondBoundary ≠ 0 := by
  intro h
  have hz := integralBoundary_bijective.1
    (show integralSequence_shortExact.homExtensionBoundary T secondAxis =
      integralSequence_shortExact.homExtensionBoundary T 0 by simpa using h)
  exact secondAxis_ne_zero hz

/-- **Two noncommuting coefficient endomorphisms.**
On the actual coefficient module `T=(ZMod 4)²`, the morphisms are
\[
  P(y,z)=(y,0),\qquad Q(y,z)=(z,0).
\]
Both are ordinary integer-linear morphisms; no coefficient commutativity is assumed.

Source: native product linear maps with the first and second projections. -/
def P : T ⟶ T := ModuleCat.ofHom
  ((LinearMap.fst ℤ (ZMod 4) (ZMod 4)).prod (0 : (ZMod 4 × ZMod 4) →ₗ[ℤ] ZMod 4))

/-- **Actual noninvertible coefficient shear.**
For `T=(ZMod 4)²` in `ModuleCat ℤ`, the integer-linear endomorphism is
\[
  Q(y,z)=(z,0).
\]

Source: the native product of the second projection and the zero linear map. -/
def Q : T ⟶ T := ModuleCat.ofHom
  ((LinearMap.snd ℤ (ZMod 4) (ZMod 4)).prod (0 : (ZMod 4 × ZMod 4) →ₗ[ℤ] ZMod 4))

/-- **Original projection coordinates.**
For `T=(ZMod 4)²`, actual `P : T ⟶ T`, and `x : T`,
\[
  P(x)=(x_1,0).
\]

Source: the defining native product linear map. -/
lemma P_apply (x : T) : P x = (x.1, 0) := rfl

/-- **Original shear coordinates.**
For `T=(ZMod 4)²`, actual `Q : T ⟶ T`, and `x : T`,
\[
  Q(x)=(x_2,0).
\]

Source: the defining native product linear map. -/
lemma Q_apply (x : T) : Q x = (x.2, 0) := rfl

/-- **The first coefficient order is zero.**
For the actual `P,Q : T ⟶ T` on `T=(ZMod 4)²`,
Products mean `f g := f ≫ g = g ∘ f`; thus `P Q` applies `P` before `Q`.
\[
  P\,Q=0.
\]

Source: the actual coordinate formulas of the original coefficient maps. -/
lemma P_comp_Q : P ≫ Q = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> rfl

/-- **The reverse coefficient order is nonzero.**
For the actual `P,Q : T ⟶ T` on `T=(ZMod 4)²`,
Products mean `f g := f ≫ g = g ∘ f`; thus `Q P` applies `Q` before `P`.
\[
  Q\,P=Q,\qquad Q\ne0.
\]

Source: the actual coordinates and evaluation of `Q` at the second basis vector. -/
lemma Q_comp_P : Q ≫ P = Q := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> rfl

/-- **The actual coefficient shear is nonzero.**
For the original `Q : T ⟶ T`, with `T=(ZMod 4)²`,
\[
  Q\ne0.
\]

Source: evaluation at the original second coefficient vector gives `(1,0) ≠ 0`. -/
lemma Q_ne_zero : Q ≠ 0 := by
  intro h
  have hz := congrArg (fun f : T ⟶ T ↦ f ((0, 1) : ZMod 4 × ZMod 4)) h
  exact (by decide : ((1, 0) : ZMod 4 × ZMod 4) ≠ 0) hz

/-- **The actual coefficient orders do not commute.**
For the original `P,Q : T ⟶ T`, with `T=(ZMod 4)²`,
Products use `f g := f ≫ g = g ∘ f`, with the left coefficient acting first.
\[
  P\,Q=0\ne Q=Q\,P.
\]

Source: the original coordinate compositions and nonzero shear. -/
lemma coefficient_orders_differ : P ≫ Q ≠ Q ≫ P := by
  rw [P_comp_Q, Q_comp_P]
  exact Ne.symm Q_ne_zero

/-- **Original basis maps under the coefficient operators.**
For the actual `a₁,a₂ : ℤ ⟶ T` and `P,Q : T ⟶ T`,
\[
  a_2P=0,\quad a_2Q=a_1,\quad a_1P=a_1.
\]

Source: native singleton-span composition with the actual linear coefficient maps. -/
lemma secondAxis_comp_P : secondAxis ≫ P = 0 := by
  apply ModuleCat.hom_ext
  change P.hom ∘ₗ LinearMap.toSpanSingleton ℤ (ZMod 4 × ZMod 4) (0, 1) = 0
  rw [LinearMap.comp_toSpanSingleton]
  exact LinearMap.toSpanSingleton_zero _ _

/-- **The shear sends the second basis to the first.**
For original `a₁,a₂ : ℤ ⟶ T=(ZMod 4)²` and `Q : T ⟶ T`,
\[
  a_2Q=a_1.
\]

Source: native singleton-span composition with the actual coefficient shear. -/
lemma secondAxis_comp_Q : secondAxis ≫ Q = firstAxis := by
  apply ModuleCat.hom_ext
  change Q.hom ∘ₗ LinearMap.toSpanSingleton ℤ (ZMod 4 × ZMod 4) (0, 1) =
    LinearMap.toSpanSingleton ℤ (ZMod 4 × ZMod 4) (1, 0)
  rw [LinearMap.comp_toSpanSingleton]
  rfl

/-- **The projection fixes the first basis morphism.**
For original `a₁ : ℤ ⟶ T=(ZMod 4)²` and `P : T ⟶ T`,
\[
  a_1P=a_1.
\]

Source: native singleton-span composition with the actual coefficient projection. -/
lemma firstAxis_comp_P : firstAxis ≫ P = firstAxis := by
  apply ModuleCat.hom_ext
  change P.hom ∘ₗ LinearMap.toSpanSingleton ℤ (ZMod 4 × ZMod 4) (1, 0) =
    LinearMap.toSpanSingleton ℤ (ZMod 4 × ZMod 4) (1, 0)
  rw [LinearMap.comp_toSpanSingleton]
  rfl

/-- **A noninvertible coefficient kills the actual second boundary.**
For the original nonsplit `S`, coefficient module `T`, second class `c₂`, and
actual projection `P`,
\[
  c_2\circ P=0.
\]

Source: the original Hom boundary square and `a₂P=0`. -/
lemma secondBoundary_comp_P : secondBoundary.comp (Ext.mk₀ P) (add_zero 1) = 0 := by
  change (integralSequence_shortExact.homExtensionBoundary T secondAxis).comp
    (Ext.mk₀ P) (add_zero 1) = 0
  rw [ShortComplex.ShortExact.homExtensionBoundary_postcomp, secondAxis_comp_P, map_zero]

/-- **The other noninvertible coefficient gives a nonzero boundary.**
For the original nonsplit `S`, coefficient `T`, actual second class `c₂`, and
actual `Q`,
\[
  c_2\circ Q=c_1\ne0.
\]

Source: the original Hom boundary square, `a₂Q=a₁`, and the proved first-class nonzero. -/
lemma secondBoundary_comp_Q : secondBoundary.comp (Ext.mk₀ Q) (add_zero 1) = firstBoundary := by
  change (integralSequence_shortExact.homExtensionBoundary T secondAxis).comp
    (Ext.mk₀ Q) (add_zero 1) = firstBoundary
  rw [ShortComplex.ShortExact.homExtensionBoundary_postcomp, secondAxis_comp_Q]

/-- **The coefficient projection fixes the first actual boundary.**
For original nonsplit `S`, coefficient `T=(ZMod 4)²`, native class `c₁`, and
actual `P : T ⟶ T`,
\[
  c_1\circ P=c_1.
\]

Source: the original Hom boundary square and `a₁P=a₁`. -/
lemma firstBoundary_comp_P : firstBoundary.comp (Ext.mk₀ P) (add_zero 1) = firstBoundary := by
  change (integralSequence_shortExact.homExtensionBoundary T firstAxis).comp
    (Ext.mk₀ P) (add_zero 1) = firstBoundary
  rw [ShortComplex.ShortExact.homExtensionBoundary_postcomp, firstAxis_comp_P]

/-- **The two coefficient orders differ on the actual native boundary.**
For the original `S`, coefficient `T`, native nonzero class `c₂`, and the actual
noncommuting `P,Q`,
\[
  (c_2\circ P)\circ Q=0\ne c_1=(c_2\circ Q)\circ P.
\]

Source: the actual boundary coefficient squares; no commutation hypothesis is inserted. -/
lemma boundary_coefficient_orders_differ :
    (secondBoundary.comp (Ext.mk₀ P) (add_zero 1)).comp (Ext.mk₀ Q) (add_zero 1) ≠
      (secondBoundary.comp (Ext.mk₀ Q) (add_zero 1)).comp (Ext.mk₀ P) (add_zero 1) := by
  rw [secondBoundary_comp_P, Ext.zero_comp, secondBoundary_comp_Q, firstBoundary_comp_P]
  exact Ne.symm firstBoundary_ne_zero

/-- **The original tensor embedding becomes zero.**
For the actual integral embedding `i : ℤ ⟶ ℤ`, coefficient module
`T=(ZMod 4)²`, and the native functor `tensorRight T`,
\[
  i\otimes1_T=0:\mathbb Z\otimes T\to\mathbb Z\otimes T.
\]
The original `i` is still monic before tensoring.

Source: native tensor map on pure tensors, the balancing relation, and `4T=0`. -/
lemma tensor_fourEmbedding_zero : (tensorRight T).map fourEmbedding = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  intro r x
  change TensorProduct.map fourEmbedding.hom (LinearMap.id : T →ₗ[ℤ] T)
    (r ⊗ₜ[ℤ] x) = 0
  rw [TensorProduct.map_tmul]
  change ((4 : ℤ) • r) ⊗ₜ[ℤ] x = 0
  rw [TensorProduct.smul_tmul, four_coefficient, TensorProduct.tmul_zero]

/-- **Tensoring the original monomorphism does not preserve monicity.**
For the original `i : ℤ ⟶ ℤ` and actual coefficient `T=(ZMod 4)²`,
\[
  \neg\operatorname{Mono}(i\otimes1_T).
\]
The domain is nonzero by the actual native tensor-unit inverse applied to `(1,0)`.

Source: the zero tensor map, native ModuleCat injectivity, and the actual unit isomorphism. -/
lemma tensor_fourEmbedding_not_mono : ¬ Mono ((tensorRight T).map fourEmbedding) := by
  intro hm
  have hi := (ModuleCat.mono_iff_injective ((tensorRight T).map fourEmbedding)).1 hm
  have hx : (λ_ T).inv ((1, 0) : ZMod 4 × ZMod 4) = 0 := hi (by
    rw [tensor_fourEmbedding_zero]
    rfl)
  have hu := (ModuleCat.mono_iff_injective (λ_ T).inv).1 (by infer_instance)
  have he : ((1, 0) : ZMod 4 × ZMod 4) = 0 := hu (by simpa using hx)
  exact (by decide : ((1, 0) : ZMod 4 × ZMod 4) ≠ 0) he

/-- **Actual tensor image of the original integral short complex.**
For the original `S=(ℤ →₄ ℤ → coker(4))` and `T=(ZMod 4)²`, the tensor short
complex is
\[
  S\otimes T=(\mathbb Z\otimes T\xrightarrow0\mathbb Z\otimes T
    \to\operatorname{coker}(4)\otimes T).
\]
It uses native tensor functor maps of the original `S`.

Source: native `ShortComplex.map (tensorRight T)`. -/
noncomputable def originalTensorComplex : ShortComplex (ModuleCat.{0} ℤ) :=
  integralSequence.map (tensorRight T)

/-- **The original tensor short complex is not short exact.**
For the actual tensor image `S ⊗ T` of the original nonsplit integral sequence,
with `T=(ZMod 4)²`,
\[
  \neg\operatorname{ShortExact}(S\otimes T).
\]
This conclusion concerns the original sequence, not a degreewise split resolution diagram.

Source: the proved failure of monicity of its actual first tensor map. -/
lemma originalTensorComplex_not_shortExact : ¬ originalTensorComplex.ShortExact := by
  intro hs
  exact tensor_fourEmbedding_not_mono hs.mono_f

/-- **Actual contravariant Hom image of the original sequence.**
For the original integral `S` and coefficient `T=(ZMod 4)²`, the Hom short complex
is
\[
  \operatorname{Hom}(\operatorname{coker}(4),T)\to
  \operatorname{Hom}(\mathbb Z,T)\xrightarrow{4^*}\operatorname{Hom}(\mathbb Z,T).
\]
It is the native preadditive Yoneda image of `S.op`, with the original source maps.

Source: native `ShortComplex.op` and `preadditiveYoneda.obj T`. -/
noncomputable def originalHomComplex : ShortComplex AddCommGrpCat :=
  integralSequence.op.map (preadditiveYoneda.obj T)

/-- **The actual last Hom restriction is zero.**
For the original Hom image of the integral sequence and `T=(ZMod 4)²`,
\[
  4^*:\operatorname{Hom}(\mathbb Z,T)\to\operatorname{Hom}(\mathbb Z,T)=0.
\]

Source: the actual restriction formula `i r = 0`, without an injectivity assumption on `T`. -/
lemma originalHomComplex_g_zero : originalHomComplex.g = 0 :=
  AddCommGrpCat.ext fun r ↦ restriction_four_zero r

/-- **The original Hom restriction is not epic.**
For the original Hom complex of the nonsplit integral sequence, with
`T=(ZMod 4)²`,
\[
  \neg\operatorname{Epi}(4^*).
\]
The second basis morphism is a nonzero element of the actual target Hom group.

Source: the zero restriction, native AddCommGrp epimorphism/surjectivity, and `a₂ ≠ 0`. -/
lemma originalHomComplex_g_not_epi : ¬ Epi originalHomComplex.g := by
  intro hg
  have hs := (AddCommGrpCat.epi_iff_surjective originalHomComplex.g).1 hg
  obtain ⟨r, hr⟩ := hs secondAxis
  rw [originalHomComplex_g_zero] at hr
  exact secondAxis_ne_zero hr.symm

/-- **Actual tensor-unit coefficient transport of the two Hom representatives.**
For `U=ℤ`, `T=(ZMod 4)²`, original `a₁,a₂ : U ⟶ T`, and native unit isomorphism
`λ_T : U ⊗ T ≅ T`, the transported representatives are
\[
  \widetilde a_1=a_1\lambda_T^{-1},\qquad
  \widetilde a_2=a_2\lambda_T^{-1}.
\]
The unit isomorphism is constructed by the native tensor structure.

Source: actual composition with the native left tensor-unit inverse. -/
noncomputable def tensorFirstAxis : U ⟶ U ⊗ T := firstAxis ≫ (λ_ T).inv

/-- **Second tensor-unit Hom representative.**
For `U=ℤ`, `T=(ZMod 4)²`, original `a₂ : U ⟶ T`, and native tensor unit chart,
\[
  \widetilde a_2=a_2\lambda_T^{-1}:U\to U\otimes T.
\]

Source: actual composition with the native left tensor-unit inverse. -/
noncomputable def tensorSecondAxis : U ⟶ U ⊗ T := secondAxis ≫ (λ_ T).inv

/-- **Actual nonzero boundary after tensor-unit coefficient transport.**
For the original nonsplit integral `S` and coefficient `U ⊗ T`, the class is
\[
  \widetilde c_2=\partial_{S,U\otimes T}(\widetilde a_2).
\]
This is native Ext with a changed coefficient object, not the tensor image of a boundary.

Source: the actual signed Hom boundary and native tensor-unit representative. -/
noncomputable def tensorSecondBoundary : Ext integralSequence.X₃ (U ⊗ T) 1 :=
  integralSequence_shortExact.homExtensionBoundary (U ⊗ T) tensorSecondAxis

/-- **First actual tensor-unit coefficient boundary.**
For original nonsplit integral `S`, coefficient `U ⊗ T`, with `U=ℤ` and
`T=(ZMod 4)²`, the native class is
\[
  \widetilde c_1=\partial_{S,U\otimes T}(a_1\lambda_T^{-1}).
\]

Source: the native signed Hom boundary of the actual transported first representative. -/
noncomputable def tensorFirstBoundary : Ext integralSequence.X₃ (U ⊗ T) 1 :=
  integralSequence_shortExact.homExtensionBoundary (U ⊗ T) tensorFirstAxis

/-- **Native unit chart reads the original nonzero boundary.**
For the actual tensor-unit coefficient class `c̃₂`, original `c₂`, and native
`λ_T : U ⊗ T ≅ T`,
\[
  \widetilde c_2\circ\lambda_T=c_2.
\]

Source: the actual Hom boundary coefficient square and the native unit inverse law. -/
lemma tensorSecondBoundary_unit :
    tensorSecondBoundary.comp (Ext.mk₀ (λ_ T).hom) (add_zero 1) = secondBoundary := by
  change (integralSequence_shortExact.homExtensionBoundary (U ⊗ T)
    (secondAxis ≫ (λ_ T).inv)).comp (Ext.mk₀ (λ_ T).hom) (add_zero 1) = secondBoundary
  rw [ShortComplex.ShortExact.homExtensionBoundary_postcomp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rfl

/-- **The actual tensor-unit coefficient boundary remains nonzero.**
For the original nonsplit `S` and coefficient `U ⊗ (ZMod 4)²`,
\[
  \widetilde c_2\ne0.
\]

Source: its native unit readout is the proved nonzero original class `c₂`. -/
lemma tensorSecondBoundary_ne_zero : tensorSecondBoundary ≠ 0 := by
  intro h
  have hz := congrArg (fun x : Ext integralSequence.X₃ (U ⊗ T) 1 ↦
    x.comp (Ext.mk₀ (λ_ T).hom) (add_zero 1)) h
  rw [tensorSecondBoundary_unit, Ext.zero_comp] at hz
  exact secondBoundary_ne_zero hz

/-- **The tensor coefficient projection kills the actual transported boundary.**
For the original `S`, tensor coefficient `U ⊗ T`, actual class `c̃₂`, and native
whiskering of `P : T ⟶ T`,
\[
  \widetilde c_2\circ(1_U\otimes P)=0.
\]
This is a coefficient morphism in Ext, with no original-sequence tensor-exactness premise.

Source: the actual boundary square, native unit inverse naturality, and `a₂P=0`. -/
lemma tensorSecondBoundary_comp_P :
    tensorSecondBoundary.comp (Ext.mk₀ (U ◁ P)) (add_zero 1) = 0 := by
  change (integralSequence_shortExact.homExtensionBoundary (U ⊗ T)
    (secondAxis ≫ (λ_ T).inv)).comp (Ext.mk₀ (U ◁ P)) (add_zero 1) = 0
  rw [ShortComplex.ShortExact.homExtensionBoundary_postcomp, Category.assoc,
    ← MonoidalCategory.leftUnitor_inv_naturality, ← Category.assoc,
    secondAxis_comp_P, Limits.zero_comp, map_zero]

/-- **The tensor coefficient shear reads the other transported boundary.**
For the original `S`, tensor coefficient `U ⊗ T`, actual classes `c̃₁,c̃₂`, and
native whiskering of `Q : T ⟶ T`,
\[
  \widetilde c_2\circ(1_U\otimes Q)=\widetilde c_1.
\]

Source: the actual boundary square, native unit inverse naturality, and `a₂Q=a₁`. -/
lemma tensorSecondBoundary_comp_Q :
    tensorSecondBoundary.comp (Ext.mk₀ (U ◁ Q)) (add_zero 1) = tensorFirstBoundary := by
  change (integralSequence_shortExact.homExtensionBoundary (U ⊗ T)
    (secondAxis ≫ (λ_ T).inv)).comp (Ext.mk₀ (U ◁ Q)) (add_zero 1) = tensorFirstBoundary
  rw [ShortComplex.ShortExact.homExtensionBoundary_postcomp, Category.assoc,
    ← MonoidalCategory.leftUnitor_inv_naturality, ← Category.assoc, secondAxis_comp_Q]
  rfl

/-- **Actual nonsplit boundary cocycle in every native injective model.**
For the original integral `S`, coefficient `T=(ZMod 4)²`, native nonzero class
`c₂`, and any actual `R : InjectiveResolution T`, there is a genuine morphism
`f : coker(4) ⟶ R.cocomplex.X 1` such that
\[
  f\,d_R^{1,2}=0,\qquad \operatorname{extMk}_R(f)=c_2,
  \qquad [f]_R\ne0.
\]
The last expression is the native cohomology class obtained from the actual
`R.extEquivCohomologyClass`. The lift across four is earned from injectivity of
`R.cocomplex.X 0`, and its boundary descends through the original cokernel.

Source: native `extMk_surjective`, native injective factorization, the original
cokernel descent, and native `InjectiveResolution.δ_extMk`; no boundary equality
or comparison is supplied as an input. -/
lemma integralBoundaryCocycle_exists (R : InjectiveResolution T) :
    ∃ (f : integralSequence.X₃ ⟶ R.cocomplex.X 1)
      (hf : f ≫ R.cocomplex.d 1 2 = 0),
      R.extMk f 2 rfl hf = secondBoundary ∧
        R.extEquivCohomologyClass (R.extMk f 2 rfl hf) ≠ 0 := by
  obtain ⟨f₁, hf₁, hrep⟩ := R.extMk_surjective (Ext.mk₀ secondAxis) 1 rfl
  let f₂ := Injective.factorThru f₁ fourEmbedding
  have hf₂ : fourEmbedding ≫ f₂ = f₁ := Injective.comp_factorThru f₁ fourEmbedding
  have hw : fourEmbedding ≫ (f₂ ≫ R.cocomplex.d 0 1) = 0 := by
    rw [← Category.assoc, hf₂, hf₁]
  let f₃ := cokernel.desc fourEmbedding (f₂ ≫ R.cocomplex.d 0 1) hw
  have hf₃ : integralSequence.g ≫ f₃ = f₂ ≫ R.cocomplex.d 0 1 :=
    cokernel.π_desc _ _ _
  letI : Epi integralSequence.g := integralSequence_shortExact.epi_g
  have hc : f₃ ≫ R.cocomplex.d 1 2 = 0 := by
    apply (cancel_epi integralSequence.g).1
    rw [← Category.assoc, hf₃, Category.assoc, R.cocomplex.d_comp_d, Limits.comp_zero]
  have hd := R.δ_extMk integralSequence_shortExact f₁ 1 rfl f₂ hf₂ f₃ hf₃ 2 rfl
  have hr : R.extMk f₃ 2 rfl hc = secondBoundary := by
    simpa only [hrep, secondBoundary, ShortComplex.ShortExact.homExtensionBoundary_apply]
      using hd.symm
  refine ⟨f₃, hc, hr, ?_⟩
  intro hz
  have hzero : R.extEquivCohomologyClass (0 : Ext integralSequence.X₃ T 1) = 0 :=
    (R.extAddEquivCohomologyClass (X := integralSequence.X₃) (n := 1)).map_zero
  have he : R.extMk f₃ 2 rfl hc = 0 :=
    R.extEquivCohomologyClass.injective (hz.trans hzero.symm)
  rw [hr] at he
  exact secondBoundary_ne_zero he

end CategoryTheory.NonsplitIntegralHomTensorBoundary
