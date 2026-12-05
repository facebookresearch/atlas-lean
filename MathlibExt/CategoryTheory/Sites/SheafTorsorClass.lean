/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import MathlibExt.CategoryTheory.Sites.SheafTorsorExtension

/-!
# The class of a torsor under a sheaf of modules

For an `M`-torsor `P` on a site (`CategoryTheory.SheafTorsor`), the class
`CategoryTheory.SheafTorsor.torsorClass P ∈ Ext¹(R, M)`, with `R` the constant sheaf, is the
extension class (`CategoryTheory.ShortComplex.ShortExact.extClass`) of the short exact sequence
`0 → M → E_P → R → 0` of `CategoryTheory.SheafTorsor.extensionSequence`.

* `CategoryTheory.SheafTorsor.torsorClass_comp_mk₀`: for a map of torsors `P → P'` equivariant
  along a map `α : M ⟶ M'` of coefficient sheaves, `[P] ∘ α = [P']`, that is `α_* [P] = [P']`;
* `CategoryTheory.SheafTorsor.torsorClass_eq_of_hom`: isomorphic (indeed, any two related by a
  morphism) torsors have the same class;
* `CategoryTheory.SheafTorsor.torsorClass_twist`: for an automorphism `s` of `M`, the twisted
  torsor `P^s`, on which `m` acts as `p ↦ p · s(m)`, has class `(s⁻¹)_* [P]`.

The sign convention is that of Mathlib's `extClass`, the one `kummerClass` uses for the Kummer
sequence. No comparison is made with the Čech description of the class, in which
the class of `P` is given by the cocycle `m_ij` with `s_i · m_ij = s_j`.
-/

@[expose] public section

universe t v u

namespace CategoryTheory

open Opposite Limits

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type (max u v)} [Ring R]
  {M : Sheaf J (ModuleCat.{max u v} R)}

namespace SheafTorsor

section Map

variable {M' : Sheaf J (ModuleCat.{max u v} R)} {T : SheafTorsor M} {T' : SheafTorsor M'}
  (α : M ⟶ M') (φ : T.P ⟶ T'.P)
  (hφ : ∀ (U : Cᵒᵖ) (p : T.P.obj.obj U) (m : M.obj.obj U),
    φ.hom.app U (T.act U p m) = T'.act U (φ.hom.app U p) ((α.hom.app U).hom m))

/-- On `M(U) × R[P(U)]`, the map `(m, g) ↦ (α m, φ_* g)` attached to a map of torsors `φ`
equivariant along a map `α : M ⟶ M'` of coefficient sheaves. -/
noncomputable def extensionMapAux (U : Cᵒᵖ) :
    (M.obj.obj U × (T.P.obj.obj U →₀ R)) →ₗ[R] (M'.obj.obj U × (T'.P.obj.obj U →₀ R)) :=
  (α.hom.app U).hom.prodMap (Finsupp.lmapDomain R R (φ.hom.app U))

include hφ in
-- The map `(m, g) ↦ (α m, φ_* g)` preserves the relations.
lemma relations_le_comap_extensionMapAux (U : Cᵒᵖ) :
    T.relations U ≤ (T'.relations U).comap (extensionMapAux α φ U) := by
  rw [relations, Submodule.span_le]
  rintro _ ⟨⟨p, m⟩, rfl⟩
  rw [relations, SetLike.mem_coe, Submodule.mem_comap]
  apply Submodule.subset_span
  refine ⟨⟨φ.hom.app U p, (α.hom.app U).hom m⟩, ?_⟩
  simp [extensionMapAux, Finsupp.mapDomain_sub, Finsupp.mapDomain_single, hφ]

/-- The map of presheaf extensions attached to a map of torsors `φ : P ⟶ P'` equivariant along a
map `α : M ⟶ M'` of coefficient sheaves, that is `φ(p · m) = φ(p) · α(m)`: over `U`, it sends the
class of `(m, Σ r_p [p])` to the class of `(α(m), Σ r_p [φ(p)])`. -/
noncomputable def extensionPresheafMap : T.extensionPresheaf ⟶ T'.extensionPresheaf where
  app U := ModuleCat.ofHom ((T.relations U).mapQ (T'.relations U) (extensionMapAux α φ U)
    (relations_le_comap_extensionMapAux α φ hφ U))
  naturality U V f := by
    apply ModuleCat.hom_ext
    apply Submodule.linearMap_qext
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨m, g⟩ := x
    change (Submodule.Quotient.mk (extensionMapAux α φ V (T.restrict f (m, g))) :
        T'.Sections V) = Submodule.Quotient.mk (T'.restrict f (extensionMapAux α φ U (m, g)))
    congr 1
    simp only [extensionMapAux, restrict, LinearMap.prodMap_apply,
      Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    congr 1
    · exact congrArg (fun ψ ↦ ModuleCat.Hom.hom ψ m) (α.hom.naturality f)
    · congr 1
      exact funext fun y ↦ by simp

-- The map of presheaf extensions commutes with `m ↦ (m, 0)`, along `α`.
lemma extensionPresheafι_map :
    T.extensionPresheafι ≫ extensionPresheafMap α φ hφ = α.hom ≫ T'.extensionPresheafι := by
  ext U m
  change (Submodule.Quotient.mk (extensionMapAux α φ U (m, 0)) : T'.Sections U) =
    Submodule.Quotient.mk ((α.hom.app U).hom m, 0)
  simp [extensionMapAux]

-- The map of presheaf extensions commutes with the augmentations.
lemma extensionPresheafMap_π :
    extensionPresheafMap α φ hφ ≫ T'.extensionPresheafπ = T.extensionPresheafπ := by
  ext U x
  obtain ⟨⟨m, g⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change T'.augmentation U (extensionMapAux α φ U (m, g)) = T.augmentation U (m, g)
  simp [extensionMapAux, Finsupp.linearCombination_mapDomain, Function.comp_def]

variable [HasSheafify J (ModuleCat.{max u v} R)]

/-- Given a map of sheaves of sets `φ : P ⟶ P'` with `φ(p · m) = φ(p) · α(m)` for a map
`α : M ⟶ M'` of coefficient sheaves, the map of short complexes
`extensionSequence P ⟶ extensionSequence P'` whose components are `α`, the sheafification of
`extensionPresheafMap α φ hφ`, and the identity of the constant sheaf `R`. -/
noncomputable def extensionSequenceMap : T.extensionSequence ⟶ T'.extensionSequence where
  τ₁ := α
  τ₂ := (presheafToSheaf J _).map (extensionPresheafMap α φ hφ)
  τ₃ := 𝟙 _
  comm₁₂ := by
    have hnat : (sheafificationIso M).hom ≫ (presheafToSheaf J _).map α.hom =
        α ≫ (sheafificationIso M').hom := by
      ext1
      simp [isoSheafify_hom]
    change α ≫ (sheafificationIso M').hom ≫ (presheafToSheaf J _).map T'.extensionPresheafι =
      ((sheafificationIso M).hom ≫ (presheafToSheaf J _).map T.extensionPresheafι) ≫
        (presheafToSheaf J _).map (extensionPresheafMap α φ hφ)
    rw [Category.assoc, ← Functor.map_comp, extensionPresheafι_map, Functor.map_comp,
      reassoc_of% hnat]
  comm₂₃ := by
    change (presheafToSheaf J _).map (extensionPresheafMap α φ hφ) ≫
        (presheafToSheaf J _).map T'.extensionPresheafπ = (presheafToSheaf J _).map _ ≫ 𝟙 _
    rw [← Functor.map_comp, extensionPresheafMap_π, Category.comp_id]

end Map

variable [HasSheafify J (ModuleCat.{max u v} R)]
  [J.HasSheafCompose (forget (ModuleCat.{max u v} R))]
  [J.PreservesSheafification (forget (ModuleCat.{max u v} R))]
  [HasExt.{t} (Sheaf J (ModuleCat.{max u v} R))]

/-- The **class of a torsor**: for an `M`-torsor `P`, the extension class in
`Ext¹(R, M)`, with `R` the constant sheaf, of the short exact sequence `0 → M → E_P → R → 0`
(`extensionSequence`). The sign convention is that of `ShortComplex.ShortExact.extClass`, as for
the Kummer class `kummerClass`; no comparison with the Čech cocycle of the Stacks Project,
Lemma 21.4.3 (Tag 03AJ), is made here. -/
noncomputable def torsorClass (T : SheafTorsor M) :
    Abelian.Ext.{t} ((constantSheaf J (ModuleCat.{max u v} R)).obj (ModuleCat.of R R)) M 1 :=
  T.extensionSequence_shortExact.extClass

/-- For a map of torsors `φ : P ⟶ P'` equivariant along a map `α : M ⟶ M'` of coefficient
sheaves, the class of `P'` is `α_*` of the class of `P`. -/
theorem torsorClass_comp_mk₀ {M' : Sheaf J (ModuleCat.{max u v} R)} {T : SheafTorsor M}
    {T' : SheafTorsor M'} (α : M ⟶ M') (φ : T.P ⟶ T'.P)
    (hφ : ∀ (U : Cᵒᵖ) (p : T.P.obj.obj U) (m : M.obj.obj U),
      φ.hom.app U (T.act U p m) = T'.act U (φ.hom.app U p) ((α.hom.app U).hom m)) :
    T.torsorClass.comp (Abelian.Ext.mk₀ α) (zero_add 1) = T'.torsorClass := by
  have h := ShortComplex.ShortExact.extClass_naturality T.extensionSequence_shortExact
    T'.extensionSequence_shortExact (extensionSequenceMap α φ hφ)
  change T.torsorClass.comp (Abelian.Ext.mk₀ α) (zero_add 1) =
    (Abelian.Ext.mk₀ (𝟙 _)).comp T'.torsorClass (zero_add 1) at h
  rw [h, Abelian.Ext.mk₀_id_comp]

/-- Torsors related by a morphism, in particular isomorphic torsors, have the same class. -/
theorem torsorClass_eq_of_hom {T T' : SheafTorsor M} (f : T ⟶ T') :
    T.torsorClass = T'.torsorClass := by
  rw [← torsorClass_comp_mk₀ (𝟙 M) f.hom (fun U p m ↦ f.comm U p m), Abelian.Ext.comp_mk₀_id]

/-- **The class of a twisted torsor.** For an automorphism `s` of `M`, the torsor `P^s`
(`twist`), on which `m` acts as `p ↦ p · s(m)`, has class `(s⁻¹)_* [P]`. -/
theorem torsorClass_twist (T : SheafTorsor M) (s : M ≅ M) :
    (T.twist s).torsorClass = T.torsorClass.comp (Abelian.Ext.mk₀ s.inv) (zero_add 1) := by
  refine (torsorClass_comp_mk₀ (T' := T.twist s) s.inv (𝟙 T.P) fun U p m ↦ ?_).symm
  change T.act U p m = T.act U p ((s.hom.hom.app U).hom ((s.inv.hom.app U).hom m))
  congr 1
  exact (congrArg (fun ψ : M ⟶ M ↦ (ψ.hom.app U).hom m) s.inv_hom_id).symm

end SheafTorsor

end CategoryTheory
