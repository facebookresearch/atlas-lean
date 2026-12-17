/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementTor

/-!
# Morphisms of principal right-quotient presentations

For an arbitrary ring, the equation `s * a = b * r` gives an actual morphism
of the presentations of `R/aR` and `R/bR`. Its degree-one map is left
multiplication by `r`, its degree-zero map is left multiplication by `s`,
and its quotient map is the native cokernel map. Successive morphisms
with parameters `(r,s)` and `(t,u)` compose with parameters `(t*r,u*s)`.

On a left coefficient module, `r` carries the additive `a`-annihilator to
the additive `b`-annihilator. This does not require the scalar action to be
linear, any centrality, or regularity of the two presentation scalars.
The ring and module carrier universes are independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat.RegularElement

universe uR v w

variable (R : Type uR) [Ring R]

/-- Composition on the regular right module multiplies the left scalars in reverse order. -/
@[simp]
theorem leftMultiplication_comp (r s : R) :
    leftMultiplication.{uR, v} R r ≫ leftMultiplication.{uR, v} R s =
      leftMultiplication.{uR, v} R (s * r) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  apply MulOpposite.unop_injective
  change s * (r * x.down.unop) = (s * r) * x.down.unop
  exact (mul_assoc _ _ _).symm

/-- The ring unit acts as the identity on the regular right module. -/
@[simp]
theorem leftMultiplication_one : leftMultiplication.{uR, v} R 1 = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  apply MulOpposite.unop_injective
  change 1 * x.down.unop = x.down.unop
  exact one_mul _

/-- The scalar relation is exactly the commuting square of the regular presentation arrows. -/
theorem principalPresentation_square (a b r s : R) (h : s * a = b * r) :
    leftMultiplication.{uR, v} R a ≫ leftMultiplication.{uR, v} R s =
      leftMultiplication.{uR, v} R r ≫ leftMultiplication.{uR, v} R b := by
  simp only [leftMultiplication_comp, h]

/-- The native cokernel map of a principal presentation square. -/
def principalQuotientMap (a b r s : R) (h : s * a = b * r) :
    quotient.{uR, v} R a ⟶ quotient.{uR, v} R b :=
  cokernel.map (leftMultiplication.{uR, v} R a) (leftMultiplication.{uR, v} R b)
    (leftMultiplication.{uR, v} R r) (leftMultiplication.{uR, v} R s)
    (principalPresentation_square.{uR, v} R a b r s h)

/-- The induced quotient map sends the original representative `x` to `s*x`. -/
@[reassoc (attr := simp)]
theorem principalQuotientMap_π (a b r s : R) (h : s * a = b * r) :
    cokernel.π (leftMultiplication.{uR, v} R a) ≫
        principalQuotientMap.{uR, v} R a b r s h =
      leftMultiplication.{uR, v} R s ≫ cokernel.π (leftMultiplication.{uR, v} R b) :=
  cokernel.π_desc _ _ _

/-- The actual morphism of the two native short-complex presentations. -/
def principalPresentationMorphism (a b r s : R) (h : s * a = b * r) :
    sequence.{uR, v} R a ⟶ sequence.{uR, v} R b where
  τ₁ := leftMultiplication.{uR, v} R r
  τ₂ := leftMultiplication.{uR, v} R s
  τ₃ := principalQuotientMap.{uR, v} R a b r s h
  comm₁₂ := (principalPresentation_square.{uR, v} R a b r s h).symm
  comm₂₃ := (principalQuotientMap_π.{uR, v} R a b r s h).symm

/-- The left presentation component is precisely left multiplication by `r`. -/
@[simp]
theorem principalPresentationMorphism_τ₁ (a b r s : R) (h : s * a = b * r) :
    (principalPresentationMorphism.{uR, v} R a b r s h).τ₁ =
      leftMultiplication.{uR, v} R r := rfl

/-- The middle presentation component is precisely left multiplication by `s`. -/
@[simp]
theorem principalPresentationMorphism_τ₂ (a b r s : R) (h : s * a = b * r) :
    (principalPresentationMorphism.{uR, v} R a b r s h).τ₂ =
      leftMultiplication.{uR, v} R s := rfl

/-- The right presentation component is the induced native cokernel map. -/
@[simp]
theorem principalPresentationMorphism_τ₃ (a b r s : R) (h : s * a = b * r) :
    (principalPresentationMorphism.{uR, v} R a b r s h).τ₃ =
      principalQuotientMap.{uR, v} R a b r s h := rfl

/-- The composite scalar relation retains the order of actual degree maps. -/
theorem principalPresentation_comp_condition (a b c r s t u : R)
    (h : s * a = b * r) (h' : u * b = c * t) : (u * s) * a = c * (t * r) := by
  calc
    (u * s) * a = u * (s * a) := mul_assoc _ _ _
    _ = u * (b * r) := by rw [h]
    _ = (u * b) * r := (mul_assoc _ _ _).symm
    _ = (c * t) * r := by rw [h']
    _ = c * (t * r) := mul_assoc _ _ _

/-- Unit degree maps induce the identity on the principal right quotient. -/
@[simp]
theorem principalQuotientMap_id (a : R) :
    principalQuotientMap.{uR, v} R a a 1 1 (by simp) = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (leftMultiplication.{uR, v} R a))).1
  calc
    _ = leftMultiplication.{uR, v} R 1 ≫
        cokernel.π (leftMultiplication.{uR, v} R a) :=
      principalQuotientMap_π.{uR, v} R a a 1 1 (by simp)
    _ = 𝟙 (rightRegular.{uR, v} R) ≫
        cokernel.π (leftMultiplication.{uR, v} R a) :=
      congrArg (fun k => k ≫ cokernel.π (leftMultiplication.{uR, v} R a))
        (leftMultiplication_one.{uR, v} R)
    _ = cokernel.π (leftMultiplication.{uR, v} R a) := Category.id_comp _
    _ = _ := (Category.comp_id _).symm

/-- Successive quotient maps act on representatives by `(u*s)*x`. -/
@[reassoc]
theorem principalQuotientMap_comp (a b c r s t u : R)
    (h : s * a = b * r) (h' : u * b = c * t) :
    principalQuotientMap.{uR, v} R a b r s h ≫
        principalQuotientMap.{uR, v} R b c t u h' =
      principalQuotientMap.{uR, v} R a c (t * r) (u * s)
        (principalPresentation_comp_condition R a b c r s t u h h') := by
  apply (cancel_epi (cokernel.π (leftMultiplication.{uR, v} R a))).1
  calc
    _ = (cokernel.π (leftMultiplication.{uR, v} R a) ≫
        principalQuotientMap.{uR, v} R a b r s h) ≫
          principalQuotientMap.{uR, v} R b c t u h' := (Category.assoc _ _ _).symm
    _ = (leftMultiplication.{uR, v} R s ≫
        cokernel.π (leftMultiplication.{uR, v} R b)) ≫
          principalQuotientMap.{uR, v} R b c t u h' :=
      congrArg (fun k => k ≫ principalQuotientMap.{uR, v} R b c t u h')
        (principalQuotientMap_π.{uR, v} R a b r s h)
    _ = leftMultiplication.{uR, v} R s ≫
        (cokernel.π (leftMultiplication.{uR, v} R b) ≫
          principalQuotientMap.{uR, v} R b c t u h') := Category.assoc _ _ _
    _ = leftMultiplication.{uR, v} R s ≫
        (leftMultiplication.{uR, v} R u ≫
          cokernel.π (leftMultiplication.{uR, v} R c)) :=
      congrArg (fun k => leftMultiplication.{uR, v} R s ≫ k)
        (principalQuotientMap_π.{uR, v} R b c t u h')
    _ = (leftMultiplication.{uR, v} R s ≫ leftMultiplication.{uR, v} R u) ≫
        cokernel.π (leftMultiplication.{uR, v} R c) := (Category.assoc _ _ _).symm
    _ = leftMultiplication.{uR, v} R (u * s) ≫
        cokernel.π (leftMultiplication.{uR, v} R c) :=
      congrArg (fun k => k ≫ cokernel.π (leftMultiplication.{uR, v} R c))
        (leftMultiplication_comp.{uR, v} R s u)
    _ = _ := (principalQuotientMap_π.{uR, v} R a c (t * r) (u * s)
      (principalPresentation_comp_condition R a b c r s t u h h')).symm

/-- Unit degree maps give the identity of the original short-complex presentation. -/
@[simp]
theorem principalPresentationMorphism_id (a : R) :
    principalPresentationMorphism.{uR, v} R a a 1 1 (by simp) = 𝟙 _ := by
  apply ShortComplex.hom_ext
  · change leftMultiplication.{uR, v} R 1 = 𝟙 (rightRegular.{uR, v} R)
    exact leftMultiplication_one.{uR, v} R
  · change leftMultiplication.{uR, v} R 1 = 𝟙 (rightRegular.{uR, v} R)
    exact leftMultiplication_one.{uR, v} R
  · change principalQuotientMap.{uR, v} R a a 1 1 (by simp) = 𝟙 (quotient.{uR, v} R a)
    exact principalQuotientMap_id.{uR, v} R a

/-- Native presentation morphisms compose with degree maps `(t*r,u*s)`. -/
@[reassoc]
theorem principalPresentationMorphism_comp (a b c r s t u : R)
    (h : s * a = b * r) (h' : u * b = c * t) :
    principalPresentationMorphism.{uR, v} R a b r s h ≫
        principalPresentationMorphism.{uR, v} R b c t u h' =
      principalPresentationMorphism.{uR, v} R a c (t * r) (u * s)
        (principalPresentation_comp_condition R a b c r s t u h h') := by
  apply ShortComplex.hom_ext
  · change leftMultiplication.{uR, v} R r ≫ leftMultiplication.{uR, v} R t =
      leftMultiplication.{uR, v} R (t * r)
    exact leftMultiplication_comp.{uR, v} R r t
  · change leftMultiplication.{uR, v} R s ≫ leftMultiplication.{uR, v} R u =
      leftMultiplication.{uR, v} R (u * s)
    exact leftMultiplication_comp.{uR, v} R s u
  · change principalQuotientMap.{uR, v} R a b r s h ≫
      principalQuotientMap.{uR, v} R b c t u h' =
        principalQuotientMap.{uR, v} R a c (t * r) (u * s)
          (principalPresentation_comp_condition R a b c r s t u h h')
    exact principalQuotientMap_comp.{uR, v} R a b c r s t u h h'

section Coefficient

variable (N : ModuleCat.{w} R)

/-- The degree-one scalar sends annihilated coefficients to annihilated coefficients. -/
theorem principalPresentation_smul_zero (a b r s : R) (h : s * a = b * r)
    (n : N) (hn : a • n = 0) : b • (r • n) = 0 := by
  rw [← mul_smul, ← h, mul_smul, hn, smul_zero]

/-- The additive annihilator map supplied by the actual degree-one scalar. -/
def principalAnnihilatorPresentationMap (a b r s : R) (h : s * a = b * r) :
    annihilatorGroup R a N ⟶ annihilatorGroup R b N :=
  AddCommGrpCat.ofHom
    { toFun := fun x => ⟨r • x.val, principalPresentation_smul_zero R N a b r s h
        x.val x.property⟩
      map_zero' := by apply Subtype.ext; exact smul_zero _
      map_add' := fun x y => by apply Subtype.ext; exact smul_add _ _ _ }

/-- The induced annihilator map has original coefficient value `r • x`. -/
@[simp]
theorem principalAnnihilatorPresentationMap_apply (a b r s : R) (h : s * a = b * r)
    (x : annihilatorGroup R a N) :
    (principalAnnihilatorPresentationMap R N a b r s h).hom x =
      ⟨r • x.val, principalPresentation_smul_zero R N a b r s h x.val x.property⟩ := rfl

/-- The unit degree-one scalar gives the identity annihilator map. -/
@[simp]
theorem principalAnnihilatorPresentationMap_id (a : R) :
    principalAnnihilatorPresentationMap R N a a 1 1 (by simp) = 𝟙 _ := by
  apply AddCommGrpCat.ext
  intro x
  apply Subtype.ext
  change 1 • x.val = x.val
  exact one_smul _ _

/-- Successive annihilator maps act by the correctly ordered scalar `t*r`. -/
@[reassoc]
theorem principalAnnihilatorPresentationMap_comp (a b c r s t u : R)
    (h : s * a = b * r) (h' : u * b = c * t) :
    principalAnnihilatorPresentationMap R N a b r s h ≫
        principalAnnihilatorPresentationMap R N b c t u h' =
      principalAnnihilatorPresentationMap R N a c (t * r) (u * s)
        (principalPresentation_comp_condition R a b c r s t u h h') := by
  apply AddCommGrpCat.ext
  intro x
  apply Subtype.ext
  change t • (r • x.val) = (t * r) • x.val
  exact (mul_smul _ _ _).symm

/-- An arbitrary linear coefficient map commutes with the degree-one annihilator map. -/
@[reassoc]
theorem principalAnnihilatorPresentationMap_coefficient (a b r s : R)
    (h : s * a = b * r) {N' : ModuleCat.{w} R} (g : N ⟶ N') :
    annihilatorMap R a g ≫ principalAnnihilatorPresentationMap R N' a b r s h =
      principalAnnihilatorPresentationMap R N a b r s h ≫ annihilatorMap R b g := by
  apply AddCommGrpCat.ext
  intro x
  apply Subtype.ext
  change r • g.hom x.val = g.hom (r • x.val)
  exact (g.hom.map_smul _ _).symm

end Coefficient

variable (N : ModuleCat.{max uR v} R)

/-- Inclusion into the original coefficient group reads precisely multiplication by `r`. -/
@[reassoc]
theorem principalAnnihilatorPresentationMap_inclusion (a b r s : R)
    (h : s * a = b * r) :
    principalAnnihilatorPresentationMap R N a b r s h ≫ annihilatorInclusion R N b =
      annihilatorInclusion R N a ≫ AddCommGrpCat.ofHom (coefficientAction R r N) := by
  ext x
  rfl

end ModuleCat.RegularElement
