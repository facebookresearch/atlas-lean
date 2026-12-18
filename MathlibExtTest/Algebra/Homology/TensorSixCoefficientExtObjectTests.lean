/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientTargetEnd
public import MathlibExt.CategoryTheory.Abelian.Ext.FiniteCyclic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Positive Ext of a nonexact tensor image with coefficient modules

Let $T(M)=(\mathbb Z/6\mathbb Z)\otimes_{\mathbb Z}M$ and let $F$ be its original
underlying-abelian-group functor. The actual tensor unitor identifies $F(\mathbb Z)$
with $\mathbb Z/6\mathbb Z$. The existing cyclic quotient chart constructs a nonzero
class in $\operatorname{Ext}^1(F(\mathbb Z),\mathbb Z/6\mathbb Z)$.

Natural source coefficients of the identity module functor map through $T$ and give
the coefficient-module action on this mapped-source Ext group. The nonzero integer-six
coefficient kills the original positive class, while the nonidentity integer-seven
coefficient fixes it. The same functor destroys an actual integer-six monomorphism.
This uses Ext of the original mapped object and no map on Ext induced by $T$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace MathlibExtTest.TensorSixCoefficientExtObject

/-- **The original source category.** Use integer modules in the small module universe.

Source: derived here.
-/
abbrev C := ModuleCat.{0} ℤ
/-- **The original Ext target category.** Use small abelian groups, with the existing
cyclic quotient computation of Ext.

Source: derived here.
-/
abbrev D := AddCommGrpCat.{0}
/-- **The original identity source functor.** Natural source coefficients are
endomorphisms of the identity on integer modules.

Source: derived here.
-/
abbrev I : C ⥤ C := 𝟭 C
/-- **The original regular source module.** The input is the integer module $\mathbb Z$.

Source: derived here.
-/
abbrev regular : C := ModuleCat.of ℤ ℤ
/-- **The original residue tensor module.** Use $\mathbb Z/6\mathbb Z$ as an integer module.

Source: derived here.
-/
abbrev residue : C := ModuleCat.of ℤ (ZMod 6)
/-- **The original cyclic Ext target.** The target group is $\mathbb Z/6\mathbb Z$.

Source: derived here.
-/
abbrev target : D := AddCommGrpCat.of (ZMod 6)
/-- **The actual tensor functor.** The original object map is
$T(M)=(\mathbb Z/6\mathbb Z)\otimes_{\mathbb Z}M$.

Source: derived here.
-/
abbrev T : C ⥤ C := tensorLeft residue
/-- **The original underlying-group tensor functor.** Forget the module structure
after tensoring with $\mathbb Z/6\mathbb Z$.

Source: derived here.
-/
abbrev H : C ⥤ D := T ⋙ forget₂ C D
/-- **The source-coefficient tensor functor.** Composing the original identity with
the underlying-group tensor functor retains its original objects and morphisms.

Source: derived here.
-/
abbrev F : C ⥤ D := I ⋙ H

/-- **A native Ext universe.** The existing standard construction supplies Ext groups
for the actual small abelian-group category in universe one.

Source: derived here.
-/
theorem nativeHasExt : HasExt.{1} D := HasExt.standard D
attribute [local instance] nativeHasExt

/-- **The original natural source coefficient.** For the identity functor on
integer modules, $r\in\mathbb Z$ acts by its original scalar map on every module.

Source: derived here.
-/
def scalar (r : ℤ) : End I := End.of (r • 𝟙 I)

/-- **The original mapped coefficient ring.** For tensoring with
$\mathbb Z/6\mathbb Z$ followed by the underlying-group functor, the existing
whiskering functor maps the source identity's endomorphism ring into $\operatorname{End}(F)$.

Source: derived here.
-/
def coefficients : End I →+* End F :=
  ((Functor.whiskeringRight C C D).obj H).mapEndRingHom I

/-- **Six kills the original residue module.** On $\mathbb Z/6\mathbb Z$,
the original integer-six scalar is zero.

Source: derived here.
-/
theorem six_smul (x : ZMod 6) : (6 : ℤ) • x = 0 := by
  rw [zsmul_eq_mul, show (6 : ZMod 6) = 0 from by decide, zero_mul]

/-- **Seven fixes the original residue module.** On $\mathbb Z/6\mathbb Z$,
the original integer-seven scalar acts as identity.

Source: derived here.
-/
theorem seven_smul (x : ZMod 6) : (7 : ℤ) • x = x := by
  rw [zsmul_eq_mul, show (7 : ZMod 6) = 1 from by decide, one_mul]

/-- **The actual tensor image of coefficient six is zero.** Tensoring any integer
module with $\mathbb Z/6\mathbb Z$ sends its original scalar-six map to zero.

Source: derived here.
-/
theorem tensor_scalar_six (M : C) : T.map ((scalar 6).asHom.app M) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | zero => simp only [map_zero]
  | tmul x m =>
    change (residue ◁ (scalar 6).asHom.app M) (x ⊗ₜ[ℤ] m) = 0
    rw [ModuleCat.MonoidalCategory.whiskerLeft_apply]
    change x ⊗ₜ[ℤ] ((6 : ℤ) • m) = 0
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', six_smul, TensorProduct.zero_tmul]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

/-- **The actual tensor image of coefficient seven is identity.** Tensoring any
integer module with $\mathbb Z/6\mathbb Z$ sends the original scalar-seven map to identity.

Source: derived here.
-/
theorem tensor_scalar_seven (M : C) : T.map ((scalar 7).asHom.app M) = 𝟙 (T.obj M) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | zero => simp only [map_zero]
  | tmul x m =>
    change (residue ◁ (scalar 7).asHom.app M) (x ⊗ₜ[ℤ] m) = x ⊗ₜ[ℤ] m
    rw [ModuleCat.MonoidalCategory.whiskerLeft_apply]
    change x ⊗ₜ[ℤ] ((7 : ℤ) • m) = x ⊗ₜ[ℤ] m
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', seven_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The original mapped source-six component is zero.** For the coefficient ring
map of tensoring with $\mathbb Z/6\mathbb Z$, its six component at $\mathbb Z$ is zero
as an original abelian-group morphism.

Source: derived here.
-/
theorem coefficients_six : (coefficients (scalar 6)).asHom.app regular = 0 := by
  change (forget₂ C D).map (T.map ((scalar 6).asHom.app regular)) = 0
  rw [tensor_scalar_six, Functor.map_zero]

/-- **The original mapped source-seven component is identity.** For the same
coefficient ring map, seven acts by identity at the actual mapped source object.

Source: derived here.
-/
theorem coefficients_seven : (coefficients (scalar 7)).asHom.app regular = 𝟙 (F.obj regular) := by
  change (forget₂ C D).map (T.map ((scalar 7).asHom.app regular)) = 𝟙 _
  rw [tensor_scalar_seven, Functor.map_id]

/-- **The source-six coefficient is genuinely nonzero.** Its original component
on the regular integer module sends $1$ to $6\ne0$.

Source: derived here.
-/
theorem scalar_six_ne_zero : scalar 6 ≠ 0 := by
  intro h
  have hc := congrArg (fun r : End I => r.asHom.app regular) h
  have hv := ConcreteCategory.congr_hom hc (1 : ℤ)
  change (6 : ℤ) * 1 = 0 at hv
  exact (by decide : (6 : ℤ) ≠ 0) (by simpa only [mul_one] using hv)

/-- **The source-seven coefficient is nonidentity.** Its original component
on the regular integer module sends $1$ to $7$, which differs from $1$.

Source: derived here.
-/
theorem scalar_seven_ne_one : scalar 7 ≠ 1 := by
  intro h
  have hc := congrArg (fun r : End I => r.asHom.app regular) h
  have hv := ConcreteCategory.congr_hom hc (1 : ℤ)
  change (7 : ℤ) * 1 = 1 at hv
  exact (by decide : (7 : ℤ) ≠ 1) (by simpa only [mul_one] using hv)

/-- **The original tensor source unitor.** The existing right unitor identifies
$(\mathbb Z/6\mathbb Z)\otimes_{\mathbb Z}\mathbb Z$ with the original residue module.

Source: derived here.
-/
def tensorUnitIso : T.obj regular ≅ residue := ρ_ residue

/-- **An original nonzero tensor source element.** The actual tensor unitor lifts
$1\in\mathbb Z/6\mathbb Z$ into $T(\mathbb Z)$.

Source: derived here.
-/
def unitVector : T.obj regular := tensorUnitIso.inv (1 : ZMod 6)

/-- **The original tensor source element is nonzero.** The actual tensor unitor
sends this element to $1\ne0$ in the original residue module.

Source: derived here.
-/
theorem unitVector_ne_zero : unitVector ≠ 0 := by
  intro h
  have hv := congrArg (fun x : T.obj regular => tensorUnitIso.hom x) h
  have hi : tensorUnitIso.hom unitVector = (1 : ZMod 6) :=
    ConcreteCategory.congr_hom tensorUnitIso.inv_hom_id (1 : ZMod 6)
  rw [hi, map_zero] at hv
  exact (by decide : (1 : ZMod 6) ≠ 0) hv

/-- **The original source-six morphism is monic.** Its regular integer-module
component is multiplication by $6$, an injective original source map.

Source: derived here.
-/
theorem source_six_mono : Mono ((scalar 6).asHom.app regular) := by
  apply (ModuleCat.mono_iff_injective _).2
  intro x y h
  change (6 : ℤ) * x = (6 : ℤ) * y at h
  exact mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0) h

/-- **The actual mapped source-six morphism is zero.** The original underlying-group
tensor functor sends the regular multiplication-by-six map to zero.

Source: derived here.
-/
theorem mapped_source_six_zero : F.map ((scalar 6).asHom.app regular) = 0 := coefficients_six

/-- **The actual tensor image is not monic.** The original nonzero tensor source
element is killed by the zero image of the genuine multiplication-by-six monomorphism.

Source: derived here.
-/
theorem mapped_source_six_not_mono : ¬ Mono (F.map ((scalar 6).asHom.app regular)) := by
  intro h
  have hi := (AddCommGrpCat.mono_iff_injective (F.map ((scalar 6).asHom.app regular))).1 h
  apply unitVector_ne_zero
  apply hi
  rw [mapped_source_six_zero]

/-- **The original functor does not preserve monomorphisms.** Tensoring with
$\mathbb Z/6\mathbb Z$ and forgetting to abelian groups destroys the original regular
integer-six monomorphism; no exactness of this functor is imposed.

Source: derived here.
-/
theorem mapped_source_not_preservesMonomorphisms : ¬ F.PreservesMonomorphisms := by
  intro h
  letI := h
  letI := source_six_mono
  exact mapped_source_six_not_mono (inferInstance : Mono (F.map ((scalar 6).asHom.app regular)))

/-- **The original mapped source object.** Applying only the underlying-group
functor to the actual tensor unitor gives $F(\mathbb Z)\cong\mathbb Z/6\mathbb Z$.

Source: derived here.
-/
def sourceIso : F.obj regular ≅ target := (forget₂ C D).mapIso tensorUnitIso

/-- **The original positive cyclic class.** The existing cyclic Ext quotient chart
sends the original coefficient class of $1$ to a class in
$\operatorname{Ext}^1(\mathbb Z/6\mathbb Z,\mathbb Z/6\mathbb Z)$.

Source: derived here.
-/
def originalPositive : Ext.{1} target target 1 :=
  (AddCommGrpCat.extOneZModEquivQuotient 6 (by decide) target).symm
    (QuotientAddGroup.mk (1 : ZMod 6))

/-- **The actual cyclic class is nonzero.** Six-fold multiples are zero in the
original coefficient group, so the existing quotient chart's class of $1$ is nonzero.

Source: derived here.
-/
theorem originalPositive_ne_zero : originalPositive ≠ 0 := by
  intro h
  let e := AddCommGrpCat.extOneZModEquivQuotient 6 (by decide) target
  have he := congrArg e h
  change e (e.symm (QuotientAddGroup.mk (1 : ZMod 6))) = e 0 at he
  rw [AddEquiv.apply_symm_apply, map_zero] at he
  rw [QuotientAddGroup.eq_zero_iff] at he
  rcases he with ⟨x, hx⟩
  change (6 : ℕ) • (x : ZMod 6) = 1 at hx
  rw [nsmul_eq_mul, show (6 : ZMod 6) = 0 from by decide, zero_mul] at hx
  exact (by decide : (1 : ZMod 6) ≠ 0) hx.symm

/-- **The positive class of the original mapped source.** The actual tensor unitor
gives original source precomposition of the nonzero cyclic class into
$\operatorname{Ext}^1(F(\mathbb Z),\mathbb Z/6\mathbb Z)$.

Source: derived here.
-/
def mappedPositive : Ext.{1} (F.obj regular) target 1 :=
  (Ext.mk₀ sourceIso.hom).comp originalPositive (zero_add 1)

/-- **The mapped-source positive class is nonzero.** Precomposition by the actual
inverse tensor unitor returns the original nonzero cyclic class.

Source: derived here.
-/
theorem mappedPositive_ne_zero : mappedPositive ≠ 0 := by
  intro h
  have he := congrArg (fun ξ : Ext.{1} (F.obj regular) target 1 =>
    (Ext.mk₀ sourceIso.inv).comp ξ (zero_add 1)) h
  change (Ext.mk₀ sourceIso.inv).comp
    ((Ext.mk₀ sourceIso.hom).comp originalPositive (zero_add 1)) (zero_add 1) =
    (Ext.mk₀ sourceIso.inv).comp 0 (zero_add 1) at he
  rw [Ext.mk₀_comp_mk₀_assoc, sourceIso.inv_hom_id, Ext.mk₀_id_comp, Ext.comp_zero] at he
  exact originalPositive_ne_zero he

/-- **The nonzero source coefficient kills an actual positive class.** In the
coefficient module-valued Ext of the mapped source, original coefficient six acts by
zero on the genuine nonzero positive class, without an Ext map induced by tensoring.

Source: derived here.
-/
theorem coefficient_six_mappedPositive :
    (MulOpposite.op (scalar 6)) •
      (show (F.coefficientExtTargetFunctor coefficients regular 1).obj target
      from mappedPositive) = 0 := by
  rw [Functor.coefficientExtTargetFunctor_smul, coefficients_six, Ext.mk₀_zero, Ext.zero_comp]

/-- **The nonidentity source coefficient fixes the positive class.** Original
coefficient seven fixes the mapped-source positive class in the actual coefficient
module, while its original source natural transformation is nonidentity.

Source: derived here.
-/
theorem coefficient_seven_mappedPositive :
    (MulOpposite.op (scalar 7)) •
        (show (F.coefficientExtTargetFunctor coefficients regular 1).obj target
      from mappedPositive) =
      (show (F.coefficientExtTargetFunctor coefficients regular 1).obj target
      from mappedPositive) := by
  rw [Functor.coefficientExtTargetFunctor_smul, coefficients_seven, Ext.mk₀_id_comp]

example : originalPositive ≠ 0 := originalPositive_ne_zero
example : mappedPositive ≠ 0 := mappedPositive_ne_zero
example : scalar 6 ≠ 0 := scalar_six_ne_zero
example : scalar 7 ≠ 1 := scalar_seven_ne_one
example : Mono ((scalar 6).asHom.app regular) := source_six_mono
example : ¬ Mono (F.map ((scalar 6).asHom.app regular)) := mapped_source_six_not_mono
example : ¬ F.PreservesMonomorphisms := mapped_source_not_preservesMonomorphisms
example : (MulOpposite.op (scalar 6)) •
    (show (F.coefficientExtTargetFunctor coefficients regular 1).obj target
      from mappedPositive) = 0 :=
  coefficient_six_mappedPositive
example : (MulOpposite.op (scalar 7)) •
    (show (F.coefficientExtTargetFunctor coefficients regular 1).obj target
      from mappedPositive) =
    (show (F.coefficientExtTargetFunctor coefficients regular 1).obj target
      from mappedPositive) :=
  coefficient_seven_mappedPositive

end MathlibExtTest.TensorSixCoefficientExtObject
