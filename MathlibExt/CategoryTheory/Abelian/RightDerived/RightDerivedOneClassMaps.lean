/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.RightDerivedOneClassModule

/-!
# Source, coefficient and testing-object transport of obstruction classes

The first-derived annihilator is covariant in the original short complex and
in the coefficient natural transformation, and contravariant in its testing
object. Source and coefficient maps are linear for the testing object's
endomorphism ring. Testing-object maps are additive and retain the actual
precomposition; the endomorphism ring may change with the testing object.

All three transports have identity, composition and interchange laws. Their
kernel equations follow from the original short-complex square and actual
first-derived naturality. No short-exactness premise is required for these maps.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasInjectiveResolutions C] [EnoughInjectives C]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- **Testing-object precomposition.** For \(u:U\to T\), an annihilated morphism
\(v:T\to R^1F(S.X_1)\) gives \(v\circ u\) at \(U\). This is an additive map
between the actual annihilator groups. The testing-object endomorphism rings
may differ. The categories and additive left-exact functor have the displayed contexts.

Source: derived here. -/
def rightDerivedOneClassPrecompose (S : ShortComplex C) {T U : D} (u : U ⟶ T) :
    F.rightDerivedOneKernelClasses S T →+ F.rightDerivedOneKernelClasses S U where
  toFun v := ⟨u ≫ v.val, by
    change (u ≫ v.val) ≫ (F.rightDerived 1).map S.f = 0
    rw [Category.assoc, v.property, comp_zero]⟩
  map_zero' := by
    apply Subtype.ext
    exact comp_zero
  map_add' v w := by
    apply Subtype.ext
    exact Preadditive.comp_add _ _ _ _ _ _

/-- **Source transport of first-derived classes.** For an original short-complex
map \(\phi:S\to S'\), composition with \(R^1F(\phi_1)\) carries the annihilator
at \(S\) into that at \(S'\). It is linear over
\(\operatorname{End}(T)^{\mathrm{op}}\). The categories and functor have the
native contexts above; neither original short complex is required to be short exact.

Source: derived here. -/
def rightDerivedOneClassSource {S S' : ShortComplex C} (φ : S ⟶ S') (T : D) :
    F.rightDerivedOneKernelClasses S T →ₗ[(End T)ᵐᵒᵖ]
      F.rightDerivedOneKernelClasses S' T where
  toFun v := ⟨v.val ≫ (F.rightDerived 1).map φ.τ₁, by
    change (v.val ≫ (F.rightDerived 1).map φ.τ₁) ≫
      (F.rightDerived 1).map S'.f = 0
    rw [Category.assoc, ← (F.rightDerived 1).map_comp, φ.comm₁₂,
      (F.rightDerived 1).map_comp, ← Category.assoc, v.property, zero_comp]⟩
  map_add' v w := by
    apply Subtype.ext
    exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' a v := by
    apply Subtype.ext
    exact ((preadditiveCoyonedaObj T).map ((F.rightDerived 1).map φ.τ₁)).hom.map_smul a v.val

variable {F} {G H : C ⥤ D} [G.Additive] [H.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteLimits H]

/-- **Coefficient transport of first-derived classes.** For an actual natural
transformation \(\alpha:F\Rightarrow G\), composition with \(R^1\alpha_{S.X_1}\)
gives a linear map between the two annihilator modules at \(S,T\).
Both functors are additive and left exact in the displayed native contexts.
The original short complex \(S\) is arbitrary.

Source: derived here. -/
def rightDerivedOneClassCoefficient (α : F ⟶ G) (S : ShortComplex C) (T : D) :
    F.rightDerivedOneKernelClasses S T →ₗ[(End T)ᵐᵒᵖ]
      G.rightDerivedOneKernelClasses S T where
  toFun v := ⟨v.val ≫ (NatTrans.rightDerived α 1).app S.X₁, by
    change (v.val ≫ (NatTrans.rightDerived α 1).app S.X₁) ≫
      (G.rightDerived 1).map S.f = 0
    rw [Category.assoc, ← (NatTrans.rightDerived α 1).naturality S.f,
      ← Category.assoc, v.property, zero_comp]⟩
  map_add' v w := by
    apply Subtype.ext
    exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' a v := by
    apply Subtype.ext
    exact ((preadditiveCoyonedaObj T).map
      ((NatTrans.rightDerived α 1).app S.X₁)).hom.map_smul a v.val

/-- **Identity testing-object transport.** Precomposition by \(1_T\) fixes every
annihilator class for \(S,F\). The testing object and short complex are arbitrary,
and the functor has the displayed native and left-exact hypotheses.

Source: derived here. -/
theorem rightDerivedOneClassPrecompose_id (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (S : ShortComplex C) (T : D) :
    F.rightDerivedOneClassPrecompose S (𝟙 T) =
      AddMonoidHom.id (F.rightDerivedOneKernelClasses S T) := by
  apply AddMonoidHom.ext
  intro v
  apply Subtype.ext
  exact Category.id_comp v.val

/-- **Testing-object composition.** For \(w:V\to U\) and \(u:U\to T\), transport
along \(u\circ w\) is transport along \(u\), then along \(w\). These are additive
maps on the actual first-derived annihilators in the displayed contexts.

Source: derived here. -/
theorem rightDerivedOneClassPrecompose_comp (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (S : ShortComplex C) {T U V : D}
    (u : U ⟶ T) (w : V ⟶ U) :
    F.rightDerivedOneClassPrecompose S (w ≫ u) =
      (F.rightDerivedOneClassPrecompose S w).comp (F.rightDerivedOneClassPrecompose S u) := by
  apply AddMonoidHom.ext
  intro v
  apply Subtype.ext
  exact Category.assoc w u v.val

/-- **Identity source transport.** The actual identity map on \(S\) induces
identity on its annihilator module at every testing object \(T\).
The categories and coefficient functor have the displayed native contexts.

Source: derived here. -/
theorem rightDerivedOneClassSource_id (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (S : ShortComplex C) (T : D) :
    F.rightDerivedOneClassSource (𝟙 S) T =
      LinearMap.id (R := (End T)ᵐᵒᵖ) (M := F.rightDerivedOneKernelClasses S T) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change v.val ≫ (F.rightDerived 1).map (𝟙 S.X₁) = v.val
  rw [(F.rightDerived 1).map_id, Category.comp_id]

/-- **Source composition.** For original maps \(\phi:S\to S'\) and
\(\psi:S'\to S''\), the first-derived class map of \(\psi\circ\phi\) is the
composition of the two class maps. This holds at arbitrary \(T\) in the displayed contexts.

Source: derived here. -/
theorem rightDerivedOneClassSource_comp (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] {S S' S'' : ShortComplex C}
    (φ : S ⟶ S') (ψ : S' ⟶ S'') (T : D) :
    F.rightDerivedOneClassSource (φ ≫ ψ) T =
      (F.rightDerivedOneClassSource ψ T).comp (F.rightDerivedOneClassSource φ T) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change v.val ≫ (F.rightDerived 1).map (φ.τ₁ ≫ ψ.τ₁) =
    (v.val ≫ (F.rightDerived 1).map φ.τ₁) ≫ (F.rightDerived 1).map ψ.τ₁
  rw [(F.rightDerived 1).map_comp, Category.assoc]

/-- **Identity coefficient transport.** The identity natural transformation on
\(F\) induces identity on every first-derived annihilator module for \(S,T\).
The coefficient functor has the displayed additive and left-exact hypotheses.

Source: derived here. -/
theorem rightDerivedOneClassCoefficient_id (S : ShortComplex C) (T : D) :
    rightDerivedOneClassCoefficient (𝟙 F) S T =
      LinearMap.id (R := (End T)ᵐᵒᵖ) (M := F.rightDerivedOneKernelClasses S T) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change v.val ≫ (NatTrans.rightDerived (𝟙 F) 1).app S.X₁ = v.val
  rw [NatTrans.rightDerived_id]
  exact Category.comp_id v.val

/-- **Coefficient composition.** For actual natural transformations
\(\alpha:F\Rightarrow G\), \(\beta:G\Rightarrow H\), class transport of
\(\beta\circ\alpha\) is the composition of their class transports.
All three coefficient functors are additive and left exact in the displayed contexts.

Source: derived here. -/
theorem rightDerivedOneClassCoefficient_comp (α : F ⟶ G) (β : G ⟶ H)
    (S : ShortComplex C) (T : D) :
    rightDerivedOneClassCoefficient (α ≫ β) S T =
      (rightDerivedOneClassCoefficient β S T).comp
        (rightDerivedOneClassCoefficient α S T) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change v.val ≫ (NatTrans.rightDerived (α ≫ β) 1).app S.X₁ =
    (v.val ≫ (NatTrans.rightDerived α 1).app S.X₁) ≫
      (NatTrans.rightDerived β 1).app S.X₁
  rw [NatTrans.rightDerived_comp]
  exact (Category.assoc _ _ _).symm

/-- **Source transport commutes with testing-object transport.** For
\(\phi:S\to S'\) and \(u:U\to T\), the two orders give the same actual morphism
\(R^1F(\phi_1)\circ v\circ u\). The contexts are those displayed above.

Source: derived here. -/
theorem rightDerivedOneClassSource_precompose (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] {S S' : ShortComplex C} (φ : S ⟶ S')
    {T U : D} (u : U ⟶ T) :
    (F.rightDerivedOneClassPrecompose S' u).comp
        (F.rightDerivedOneClassSource φ T).toAddMonoidHom =
      (F.rightDerivedOneClassSource φ U).toAddMonoidHom.comp
        (F.rightDerivedOneClassPrecompose S u) := by
  apply AddMonoidHom.ext
  intro v
  apply Subtype.ext
  exact (Category.assoc u v.val ((F.rightDerived 1).map φ.τ₁)).symm

/-- **Coefficient transport commutes with testing-object transport.** For
\(\alpha:F\Rightarrow G\) and \(u:U\to T\), the actual class morphism is
\(R^1\alpha_{S.X_1}\circ v\circ u\) in either order. Both coefficient functors
have the displayed native additive and left-exact contexts.

Source: derived here. -/
theorem rightDerivedOneClassCoefficient_precompose (α : F ⟶ G)
    (S : ShortComplex C) {T U : D} (u : U ⟶ T) :
    (G.rightDerivedOneClassPrecompose S u).comp
        (rightDerivedOneClassCoefficient α S T).toAddMonoidHom =
      (rightDerivedOneClassCoefficient α S U).toAddMonoidHom.comp
        (F.rightDerivedOneClassPrecompose S u) := by
  apply AddMonoidHom.ext
  intro v
  apply Subtype.ext
  exact (Category.assoc u v.val ((NatTrans.rightDerived α 1).app S.X₁)).symm

/-- **Source and coefficient transport commute.** For an original map
\(\phi:S\to S'\) and actual coefficient transformation \(\alpha:F\Rightarrow G\),
the two class transports agree at every \(T\). Their equality is precisely the
first-derived naturality square of \(\alpha\), with all native contexts retained.

Source: derived here. -/
theorem rightDerivedOneClassCoefficient_source (α : F ⟶ G)
    {S S' : ShortComplex C} (φ : S ⟶ S') (T : D) :
    (rightDerivedOneClassCoefficient α S' T).comp (F.rightDerivedOneClassSource φ T) =
      (G.rightDerivedOneClassSource φ T).comp (rightDerivedOneClassCoefficient α S T) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change (v.val ≫ (F.rightDerived 1).map φ.τ₁) ≫
      (NatTrans.rightDerived α 1).app S'.X₁ =
    (v.val ≫ (NatTrans.rightDerived α 1).app S.X₁) ≫
      (G.rightDerived 1).map φ.τ₁
  rw [Category.assoc, (NatTrans.rightDerived α 1).naturality, ← Category.assoc]

end CategoryTheory.Functor
