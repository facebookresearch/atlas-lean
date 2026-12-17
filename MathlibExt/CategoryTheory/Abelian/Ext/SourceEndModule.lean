/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoyonedaSourceDerivedNaturality
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# **The intrinsic opposite source-endomorphism action on Ext**

Let $C$ be abelian with Ext groups, and let $X,Y\in C$. Native Ext composition
gives an action of $(\operatorname{End}_C X)^{\mathrm{op}}$ on
$\operatorname{Ext}^n_C(X,Y)$ by
$r\cdot\alpha=\operatorname{mk}_0(r^{\mathrm{unop}})\,;\alpha$. The opposite
endomorphism ring retains the order of precomposition. The module below is an
explicit structure, so it does not replace any existing scalar structure on
native Ext groups.

The action is natural in the target and commutes with native target
endomorphism actions. In degree zero the native additive equivalence
$\operatorname{Ext}^0_C(X,Y)\cong\operatorname{Hom}_C(X,Y)$ is linear for this
source-endomorphism action and the native action by precomposition on Hom.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.Abelian.Ext.SourceEnd

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable (X Y : C) (n : ℕ)

/-- **Intrinsic source action.**
Let $C$ be abelian with Ext groups in a chosen universe, $X,Y\in C$ and $n\in\mathbb N$. Put
$R_X=(\operatorname{End}_C X)^{\mathrm{op}}$. The intrinsic action is
$r\cdot\alpha=\operatorname{mk}_0(r^{\mathrm{unop}})\,;\alpha$.

 In an abelian category $C$ with Ext groups,
$r\in(\operatorname{End}_C X)^{\mathrm{op}}$ acts on
$\alpha\in\operatorname{Ext}^n_C(X,Y)$ by precomposition with
$\operatorname{mk}_0(r^{\mathrm{unop}})$.

Source: derived here. -/
def act (r : (End X)ᵐᵒᵖ) (α : Ext X Y n) : Ext X Y n :=
  (Ext.mk₀ r.unop.asHom).comp α (zero_add n)

/-- **Actual source-endomorphism module.**
Let $C$ be abelian with Ext groups in a chosen universe, $X,Y\in C$ and $n\in\mathbb N$. Put
$R_X=(\operatorname{End}_C X)^{\mathrm{op}}$. The intrinsic action is
$r\cdot\alpha=\operatorname{mk}_0(r^{\mathrm{unop}})\,;\alpha$.

 The intrinsic source action makes
$\operatorname{Ext}^n_C(X,Y)$ a module over $(\operatorname{End}_C X)^{\mathrm{op}}$.
Native Ext composition and its additive laws prove every module axiom.

Source: derived here. -/
def module : Module (End X)ᵐᵒᵖ (Ext X Y n) where
  smul := act X Y n
  one_smul α := by
    change (Ext.mk₀ (𝟙 X)).comp α (zero_add n) = α
    exact Ext.mk₀_id_comp α
  mul_smul r s α := by
    change (Ext.mk₀ (r.unop.asHom ≫ s.unop.asHom)).comp α (zero_add n) =
      (Ext.mk₀ r.unop.asHom).comp ((Ext.mk₀ s.unop.asHom).comp α (zero_add n)) (zero_add n)
    exact (Ext.mk₀_comp_mk₀_assoc r.unop.asHom s.unop.asHom α).symm
  smul_zero r := by
    change (Ext.mk₀ r.unop.asHom).comp (0 : Ext X Y n) (zero_add n) = 0
    exact Ext.comp_zero _ Y n n (zero_add n)
  zero_smul α := by
    change (Ext.mk₀ (0 : X ⟶ X)).comp α (zero_add n) = 0
    rw [Ext.mk₀_zero]
    exact Ext.zero_comp α n (zero_add n)
  smul_add r α β := by
    change (Ext.mk₀ r.unop.asHom).comp (α + β) (zero_add n) =
      (Ext.mk₀ r.unop.asHom).comp α (zero_add n) +
        (Ext.mk₀ r.unop.asHom).comp β (zero_add n)
    exact Ext.comp_add _ _ _ _
  add_smul r s α := by
    change (Ext.mk₀ (r.unop.asHom + s.unop.asHom)).comp α (zero_add n) =
      (Ext.mk₀ r.unop.asHom).comp α (zero_add n) +
        (Ext.mk₀ s.unop.asHom).comp α (zero_add n)
    rw [Ext.mk₀_add, Ext.add_comp]

/-- **Opposite source multiplication order.**
Let $C$ be abelian with Ext groups in a chosen universe, $X,Y\in C$ and $n\in\mathbb N$. Put
$R_X=(\operatorname{End}_C X)^{\mathrm{op}}$. The intrinsic action is
$r\cdot\alpha=\operatorname{mk}_0(r^{\mathrm{unop}})\,;\alpha$.

 For $r,s$ in the opposite
source-endomorphism ring and $\alpha\in\operatorname{Ext}^n(X,Y)$, the intrinsic
action satisfies $(rs)\cdot\alpha=r\cdot(s\cdot\alpha)$.

Source: derived here. -/
theorem act_mul (r s : (End X)ᵐᵒᵖ) (α : Ext X Y n) :
    act X Y n (r * s) α = act X Y n r (act X Y n s α) :=
  (module X Y n).mul_smul r s α

/-- **Identity source action.**
Let $C$ be abelian with Ext groups in a chosen universe, $X,Y\in C$ and $n\in\mathbb N$. Put
$R_X=(\operatorname{End}_C X)^{\mathrm{op}}$. The intrinsic action is
$r\cdot\alpha=\operatorname{mk}_0(r^{\mathrm{unop}})\,;\alpha$.

 The intrinsic opposite source-endomorphism
action has $1\cdot\alpha=\alpha$ for every actual Ext class.

Source: derived here. -/
@[simp]
theorem act_one (α : Ext X Y n) : act X Y n 1 α = α :=
  (module X Y n).one_smul α

variable {Y} {Y' : C}

/-- **Actual target map commutes with the source action.**
Let $C$ be abelian with Ext groups in a chosen universe, $X,Y\in C$ and $n\in\mathbb N$. Put
$R_X=(\operatorname{End}_C X)^{\mathrm{op}}$. The intrinsic action is
$r\cdot\alpha=\operatorname{mk}_0(r^{\mathrm{unop}})\,;\alpha$.

 For $f:Y\to Y'$,
$r\in(\operatorname{End}X)^{\mathrm{op}}$ and $\alpha\in\operatorname{Ext}^n(X,Y)$,
native target composition satisfies
$(r\cdot\alpha)\,;\operatorname{mk}_0(f)=r\cdot(\alpha\,;\operatorname{mk}_0(f))$.

Source: derived here. -/
theorem act_target (r : (End X)ᵐᵒᵖ) (α : Ext X Y n) (f : Y ⟶ Y') :
    (act X Y n r α).comp (Ext.mk₀ f) (add_zero n) =
      act X Y' n r (α.comp (Ext.mk₀ f) (add_zero n)) :=
  Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ r.unop.asHom) α (Ext.mk₀ f) (zero_add n)

/-- **Explicit source module object.**
Let $C$ be abelian with Ext groups in a chosen universe, $X,Y\in C$ and $n\in\mathbb N$. Put
$R_X=(\operatorname{End}_C X)^{\mathrm{op}}$. The intrinsic action is
$r\cdot\alpha=\operatorname{mk}_0(r^{\mathrm{unop}})\,;\alpha$.

 For the abelian category $C$ above,
$\operatorname{Ext}^n(X,Y)$ is bundled with the explicit intrinsic module
structure over the opposite source-endomorphism ring.

Source: derived here. -/
def object (Y : C) : ModuleCat.{w} (End X)ᵐᵒᵖ := by
  letI := module X Y n
  exact ModuleCat.of (End X)ᵐᵒᵖ (Ext X Y n)

/-- **Source-endomorphism module-valued Ext functor.**
Let $C$ be abelian with Ext groups in a chosen universe, $X,Y\in C$ and $n\in\mathbb N$. Put
$R_X=(\operatorname{End}_C X)^{\mathrm{op}}$. The intrinsic action is
$r\cdot\alpha=\operatorname{mk}_0(r^{\mathrm{unop}})\,;\alpha$.

 For fixed $X$ and $n$,
the actual target Ext maps are linear for the intrinsic source action. They
give $Y\mapsto\operatorname{Ext}^n(X,Y)$ as a module-valued functor without
changing the underlying native Ext groups or target maps.

Source: derived here. -/
def functor : C ⥤ ModuleCat.{w} (End X)ᵐᵒᵖ where
  obj Y := object X n Y
  map {Y Y'} f := ModuleCat.ofHom
    { toFun := fun α => α.comp (Ext.mk₀ f) (add_zero n)
      map_add' := fun α β => Ext.add_comp _ _ _ _
      map_smul' := fun r α => act_target X n r α f }
  map_id Y := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    exact Ext.comp_mk₀_id α
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    change α.comp (Ext.mk₀ (f ≫ g)) (add_zero n) =
      (α.comp (Ext.mk₀ f) (add_zero n)).comp (Ext.mk₀ g) (add_zero n)
    rw [← Ext.mk₀_comp_mk₀]
    exact (Ext.comp_assoc_of_second_deg_zero α (Ext.mk₀ f) (Ext.mk₀ g) (add_zero n)).symm

/-- **Underlying original Ext functor.**
Let $C$ be abelian with Ext groups in a chosen universe, $X,Y\in C$ and $n\in\mathbb N$. Put
$R_X=(\operatorname{End}_C X)^{\mathrm{op}}$. The intrinsic action is
$r\cdot\alpha=\operatorname{mk}_0(r^{\mathrm{unop}})\,;\alpha$.

 Forgetting the explicit source
module structure retains the native Ext functor with its original target maps.

Source: derived here. -/
def forgetIso : functor X n ⋙ forget₂ (ModuleCat.{w} (End X)ᵐᵒᵖ) AddCommGrpCat.{w} ≅
    extFunctorObj X n :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro Y Y' f; rfl)

/-- **Source action in degree zero.**
Let $C$ be abelian with Ext groups in a chosen universe, $X,Y\in C$ and $n\in\mathbb N$. Put
$R_X=(\operatorname{End}_C X)^{\mathrm{op}}$. The intrinsic action is
$r\cdot\alpha=\operatorname{mk}_0(r^{\mathrm{unop}})\,;\alpha$.

 For $r$ in the opposite source ring and
$f:X\to Y$, the intrinsic action on the native degree-zero class reads
$r\cdot\operatorname{mk}_0(f)=\operatorname{mk}_0(r^{\mathrm{unop}}\,;f)$.

Source: derived here. -/
theorem act_mk₀ (r : (End X)ᵐᵒᵖ) (f : X ⟶ Y) :
    act X Y 0 r (Ext.mk₀ f) = Ext.mk₀ (r.unop.asHom ≫ f) :=
  Ext.mk₀_comp_mk₀ r.unop.asHom f

/-- **Actual zero-degree linear Hom chart.**
Let $C$ be abelian with Ext groups in a chosen universe, $X,Y\in C$ and $n\in\mathbb N$. Put
$R_X=(\operatorname{End}_C X)^{\mathrm{op}}$. The intrinsic action is
$r\cdot\alpha=\operatorname{mk}_0(r^{\mathrm{unop}})\,;\alpha$.

 The native additive equivalence
$\operatorname{Ext}^0(X,Y)\cong\operatorname{Hom}(X,Y)$ is linear for the
explicit intrinsic source module and the native precomposition action on Hom.

Source: derived here. -/
def zeroLinearEquiv (Y : C) : (object X 0 Y) ≃ₗ[(End X)ᵐᵒᵖ] (X ⟶ Y) where
  __ := Ext.addEquiv₀
  map_smul' r α := by
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).surjective α
    change Ext.addEquiv₀ (act X Y 0 r (Ext.mk₀ f)) = r.unop.asHom ≫ Ext.addEquiv₀ (Ext.mk₀ f)
    rw [act_mk₀]
    have h₀ (t : X ⟶ Y) : Ext.addEquiv₀ (Ext.mk₀ t) = t := by
      simpa only [Ext.addEquiv₀_symm_apply] using (Ext.addEquiv₀.right_inv t)
    rw [h₀, h₀]

end CategoryTheory.Abelian.Ext.SourceEnd
