/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.SheafTorsorOfExtension

/-!
# The class of the torsor of an extension

Let `0 → S.X₁ → S.X₂ → S.X₃ → 0` be a short exact sequence of sheaves of `R`-modules on a site, with
an isomorphism `e` from `S.X₃` to the constant sheaf `R`, and let `P` be the `S.X₁`-torsor of the
sections of `S.X₂` over the global section `1`
(`CategoryTheory.SheafTorsor.ofShortExact`).

* `CategoryTheory.SheafTorsor.torsorClass_ofShortExact`: the class of `P` is `e⁻¹^* [S]`, the
  extension class of the sequence pulled back along `e⁻¹`. So every extension class with quotient
  `R` is a torsor class. The map `(m, Σ r_p [p]) ↦ S.f m + Σ r_p p` gives a morphism from the
  extension `0 → S.X₁ → E_P → R → 0` of `P` to the sequence, with first component the identity and
  last component `e⁻¹`, and the naturality of extension classes gives the result.
* `CategoryTheory.SheafTorsor.isoOfShortExactExtension`: every torsor `P` is isomorphic to the
  torsor of the sections of its extension `E_P` over `1`, by `p ↦ [p]`.

The classes use the sign convention of `CategoryTheory.SheafTorsor.torsorClass`, that of
`ShortComplex.ShortExact.extClass`. Whether the class map is a bijection is not addressed here.

## References

* The Stacks Project, Lemma 21.4.3 (Tag 03AJ), its proof: the converse construction of a torsor from
  a short exact sequence, and one of the two verifications it omits,
  <https://stacks.math.columbia.edu/tag/03AJ>.
-/

@[expose] public section

universe t v u

namespace CategoryTheory

open Opposite Limits

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type (max u v)} [Ring R]
  [HasSheafify J (ModuleCat.{max u v} R)] [J.HasSheafCompose (forget (ModuleCat.{max u v} R))]
  [J.PreservesSheafification (forget (ModuleCat.{max u v} R))]

namespace SheafTorsor

section Class

variable {S : ShortComplex (Sheaf J (ModuleCat.{max u v} R))}

-- On representatives, the map `(m, Σ r_p [p]) ↦ S.f m + Σ r_p p` from the sections of the presheaf
-- of `E_P`, for the torsor `P = ofShortExact hS q`, to `S.X₂`.
noncomputable def toX₂Aux (hS : S.ShortExact)
    (q : (S.X₃.obj ⋙ forget (ModuleCat.{max u v} R)).sections) (U : Cᵒᵖ) :
    (S.X₁.obj.obj U × ((ofShortExact hS q).P.obj.obj U →₀ R)) →ₗ[R] S.X₂.obj.obj U :=
  (S.f.hom.app U).hom ∘ₗ
      LinearMap.fst R (S.X₁.obj.obj U) ((ofShortExact hS q).P.obj.obj U →₀ R) +
    Finsupp.linearCombination R
        (fun p : (ofShortExact hS q).P.obj.obj U ↦ @Subtype.val (S.X₂.obj.obj U) _ p) ∘ₗ
      LinearMap.snd R (S.X₁.obj.obj U) ((ofShortExact hS q).P.obj.obj U →₀ R)

-- `toX₂Aux` on a pair.
lemma toX₂Aux_apply (hS : S.ShortExact)
    (q : (S.X₃.obj ⋙ forget (ModuleCat.{max u v} R)).sections) (U : Cᵒᵖ) (m : S.X₁.obj.obj U)
    (c : (ofShortExact hS q).P.obj.obj U →₀ R) :
    toX₂Aux hS q U (m, c) = (S.f.hom.app U).hom m + Finsupp.linearCombination R
      (fun p : (ofShortExact hS q).P.obj.obj U ↦ @Subtype.val (S.X₂.obj.obj U) _ p) c :=
  rfl

-- `toX₂Aux` kills the relations.
lemma relations_le_ker_toX₂Aux (hS : S.ShortExact)
    (q : (S.X₃.obj ⋙ forget (ModuleCat.{max u v} R)).sections) (U : Cᵒᵖ) :
    (ofShortExact hS q).relations U ≤ LinearMap.ker (toX₂Aux hS q U) := by
  rw [relations, Submodule.span_le]
  rintro _ ⟨⟨p, m⟩, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, toX₂Aux_apply, map_sub,
    Finsupp.linearCombination_single, one_smul, ofShortExact_act_val]
  abel

-- The map of presheaves from the presheaf of `E_P` to `S.X₂` induced by `toX₂Aux`.
noncomputable def toX₂ (hS : S.ShortExact)
    (q : (S.X₃.obj ⋙ forget (ModuleCat.{max u v} R)).sections) :
    (ofShortExact hS q).extensionPresheaf ⟶ S.X₂.obj where
  app U := ModuleCat.ofHom (((ofShortExact hS q).relations U).liftQ (toX₂Aux hS q U)
    (relations_le_ker_toX₂Aux hS q U))
  naturality U V g := by
    apply ModuleCat.hom_ext
    apply Submodule.linearMap_qext
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨m, c⟩ := x
    change toX₂Aux hS q V ((ofShortExact hS q).restrict g (m, c)) =
      (S.X₂.obj.map g).hom (toX₂Aux hS q U (m, c))
    rw [restrict_apply, toX₂Aux_apply, toX₂Aux_apply, map_add,
      Finsupp.linearCombination_mapDomain, Finsupp.apply_linearCombination]
    refine congrArg₂ (· + ·) ?_ rfl
    exact congrArg (fun φ ↦ ModuleCat.Hom.hom φ m) (S.f.hom.naturality g)

-- The map of sheaves `E_P ⟶ S.X₂`, sheafifying `toX₂`.
noncomputable def toX₂Sheaf (hS : S.ShortExact)
    (q : (S.X₃.obj ⋙ forget (ModuleCat.{max u v} R)).sections) :
    (ofShortExact hS q).extension ⟶ S.X₂ :=
  ((sheafificationAdjunction J (ModuleCat.{max u v} R)).homEquiv _ _).symm (toX₂ hS q)

-- `m ↦ (m, 0)` followed by `toX₂` is `S.f`.
lemma extensionPresheafι_toX₂ (hS : S.ShortExact)
    (q : (S.X₃.obj ⋙ forget (ModuleCat.{max u v} R)).sections) :
    (ofShortExact hS q).extensionPresheafι ≫ toX₂ hS q = (sheafToPresheaf J _).map S.f := by
  ext U m
  change toX₂Aux hS q U (m, 0) = (S.f.hom.app U).hom m
  rw [toX₂Aux_apply, map_zero, add_zero]

-- `toX₂` followed by `S.g` is the augmentation followed by `R ⟶ sheafify R ⟶ S.X₃`, through `e⁻¹`.
lemma toX₂_g (hS : S.ShortExact)
    (e : S.X₃ ≅ (constantSheaf J (ModuleCat.{max u v} R)).obj (ModuleCat.of R R)) :
    toX₂ hS (oneSection e) ≫ (sheafToPresheaf J _).map S.g =
      (ofShortExact hS (oneSection e)).extensionPresheafπ ≫ toSheafify J _ ≫
        (sheafToPresheaf J _).map e.inv := by
  ext U x
  obtain ⟨⟨m, c⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change (S.g.hom.app U).hom (toX₂Aux hS (oneSection e) U (m, c)) =
    (e.inv.hom.app U).hom (((toSheafify J ((Functor.const Cᵒᵖ).obj (ModuleCat.of R R))).app U).hom
      ((ofShortExact hS (oneSection e)).augmentation U (m, c)))
  rw [toX₂Aux_apply, map_add, g_app_f_app, zero_add, augmentation_apply]
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add c₁ c₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single p r =>
    have hp : (S.g.hom.app U).hom (@Subtype.val (S.X₂.obj.obj U) _ p) = (oneSection e).1 U := p.2
    simp only [Finsupp.linearCombination_single, map_smul, hp]
    rfl

/-- **The class of the torsor of an extension is the extension class.** Let
`0 → S.X₁ → S.X₂ → S.X₃ → 0` be a short exact sequence of sheaves of `R`-modules on a site and `e`
an isomorphism from `S.X₃` to the constant sheaf `R`. The torsor of the sections of `S.X₂` over the
global section `1` (`ofShortExact hS (oneSection e)`) has class `(e⁻¹)^* [S]`: the extension class
of the sequence composed with `e⁻¹`. In particular every extension class with quotient `R` is a
torsor class.

Source: the Stacks Project, Lemma 21.4.3 (Tag 03AJ). -/
theorem torsorClass_ofShortExact [HasExt.{t} (Sheaf J (ModuleCat.{max u v} R))]
    (hS : S.ShortExact)
    (e : S.X₃ ≅ (constantSheaf J (ModuleCat.{max u v} R)).obj (ModuleCat.of R R)) :
    (ofShortExact hS (oneSection e)).torsorClass =
      (Abelian.Ext.mk₀ e.inv).comp hS.extClass (zero_add 1) := by
  have h₁ : 𝟙 S.X₁ ≫ S.f =
      (ofShortExact hS (oneSection e)).extensionSequence.f ≫ toX₂Sheaf hS (oneSection e) := by
    rw [Category.id_comp]
    change S.f = (sheafifyIso.inv ≫ (presheafToSheaf J _).map
      (ofShortExact hS (oneSection e)).extensionPresheafι) ≫ toX₂Sheaf hS (oneSection e)
    rw [Category.assoc, toX₂Sheaf, ← Adjunction.homEquiv_naturality_left_symm,
      extensionPresheafι_toX₂, ← Category.id_comp ((sheafToPresheaf J _).map S.f),
      Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_counit]
    erw [Functor.map_id, Category.id_comp]
    exact (Iso.inv_hom_id_assoc sheafifyIso S.f).symm
  have h₂ : toX₂Sheaf hS (oneSection e) ≫ S.g =
      (ofShortExact hS (oneSection e)).extensionSequence.g ≫ e.inv := by
    change _ = (presheafToSheaf J _).map (ofShortExact hS (oneSection e)).extensionPresheafπ ≫ e.inv
    apply ((sheafificationAdjunction J (ModuleCat.{max u v} R)).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left,
      Adjunction.homEquiv_unit (sheafificationAdjunction J (ModuleCat.{max u v} R)) _ _ e.inv,
      sheafificationAdjunction_unit_app, toX₂Sheaf, Adjunction.homEquiv_naturality_right,
      Equiv.apply_symm_apply]
    exact toX₂_g hS e
  have h := (ofShortExact hS (oneSection e)).extensionSequence_shortExact.extClass_naturality hS
    (ShortComplex.homMk (𝟙 _) (toX₂Sheaf hS (oneSection e)) e.inv h₁ h₂)
  change (ofShortExact hS (oneSection e)).torsorClass.comp (Abelian.Ext.mk₀ (𝟙 _)) (zero_add 1) =
    (Abelian.Ext.mk₀ e.inv).comp hS.extClass (zero_add 1) at h
  rwa [Abelian.Ext.comp_mk₀_id] at h

end Class

section Iso

variable {M : Sheaf J (ModuleCat.{max u v} R)}

-- `toSheafify` of a sheaf `M`, on sections, is the inverse of the counit `sheafify M ≅ M`.
omit [J.HasSheafCompose (forget (ModuleCat.{max u v} R))]
  [J.PreservesSheafification (forget (ModuleCat.{max u v} R))] in
lemma toSheafify_app_eq_sheafifyIso_inv (U : Cᵒᵖ) (m : M.obj.obj U) :
    ((toSheafify J M.obj).app U).hom m = ((sheafifyIso (J := J) (M := M)).inv.hom.app U).hom m := by
  have h₁ := (sheafificationAdjunction J (ModuleCat.{max u v} R)).right_triangle_components M
  rw [sheafificationAdjunction_unit_app] at h₁
  have h₂ := congrArg (fun η ↦ ModuleCat.Hom.hom (NatTrans.app η U) m) h₁
  have h₃ := congrArg (fun φ ↦ ModuleCat.Hom.hom (φ.hom.app U) (((toSheafify J M.obj).app U).hom m))
    (sheafifyIso (J := J) (M := M)).hom_inv_id
  exact h₃.symm.trans (congrArg ((sheafifyIso (J := J) (M := M)).inv.hom.app U).hom h₂)

-- The morphism `p ↦ [p]` from a torsor to the torsor of the sections of its extension over `1`.
noncomputable def toOfShortExactExtension (T : SheafTorsor M) :
    T ⟶ ofShortExact T.extensionSequence_shortExact (oneSection (Iso.refl _)) where
  hom := ⟨{
    app U := TypeCat.ofHom fun p ↦ ⟨((toSheafify J T.extensionPresheaf).app U).hom
        (Submodule.Quotient.mk ((0 : M.obj.obj U), Finsupp.single p (1 : R))), by
      have h₁ : (T.extensionPresheafπ.app U).hom (Submodule.Quotient.mk
          ((0 : M.obj.obj U), Finsupp.single p (1 : R)) : T.Sections U) = (1 : R) := by
        rw [extensionPresheafπ_app_mk, augmentation_apply, Finsupp.linearCombination_single,
          smul_eq_mul, mul_one]
      have h := congrArg (fun η ↦ ModuleCat.Hom.hom (NatTrans.app η U)
          (Submodule.Quotient.mk ((0 : M.obj.obj U), Finsupp.single p (1 : R)) : T.Sections U))
        (toSheafify_naturality J T.extensionPresheafπ)
      exact h.symm.trans (congrArg
        ((toSheafify J ((Functor.const Cᵒᵖ).obj (ModuleCat.of R R))).app U).hom h₁)⟩
    naturality U V g := by
      ext p
      apply Subtype.ext
      have h := congrArg (fun φ ↦ ModuleCat.Hom.hom φ
          (Submodule.Quotient.mk ((0 : M.obj.obj U), Finsupp.single p (1 : R)) : T.Sections U))
        ((toSheafify J T.extensionPresheaf).naturality g)
      have h' : ((toSheafify J T.extensionPresheaf).app V).hom (Submodule.Quotient.mk
          ((0 : M.obj.obj V), Finsupp.single (T.P.obj.map g p) (1 : R))) =
          ((sheafify J T.extensionPresheaf).map g).hom
            (((toSheafify J T.extensionPresheaf).app U).hom
              (Submodule.Quotient.mk ((0 : M.obj.obj U), Finsupp.single p (1 : R)))) := by
        refine Eq.trans ?_ h
        change _ = ((toSheafify J T.extensionPresheaf).app V).hom (Submodule.Quotient.mk
          (T.restrict g ((0 : M.obj.obj U), Finsupp.single p (1 : R))))
        rw [restrict_apply, map_zero, Finsupp.mapDomain_single]
      exact h' }⟩
  comm U p m := by
    apply Subtype.ext
    change ((toSheafify J T.extensionPresheaf).app U).hom (Submodule.Quotient.mk
        ((0 : M.obj.obj U), Finsupp.single (T.act U p m) (1 : R))) =
      ((toSheafify J T.extensionPresheaf).app U).hom (Submodule.Quotient.mk
        ((0 : M.obj.obj U), Finsupp.single p (1 : R))) + (T.extensionι.hom.app U).hom m
    have hrel : (Submodule.Quotient.mk ((0 : M.obj.obj U), Finsupp.single (T.act U p m) (1 : R)) :
        T.Sections U) = Submodule.Quotient.mk ((0 : M.obj.obj U), Finsupp.single p (1 : R)) +
          Submodule.Quotient.mk (m, (0 : T.P.obj.obj U →₀ R)) := by
      rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
      have hr : ((m, Finsupp.single p 1 - Finsupp.single (T.act U p m) 1) :
          M.obj.obj U × (T.P.obj.obj U →₀ R)) ∈ T.relations U :=
        Submodule.subset_span ⟨⟨p, m⟩, rfl⟩
      convert Submodule.neg_mem _ hr using 1
      ext <;> simp
    refine (congrArg ((toSheafify J T.extensionPresheaf).app U).hom hrel).trans
      ((map_add ((toSheafify J T.extensionPresheaf).app U).hom _ _).trans
        (congrArg₂ (· + ·) rfl ?_))
    have h := congrArg (fun η ↦ ModuleCat.Hom.hom (NatTrans.app η U) m)
      (toSheafify_naturality J T.extensionPresheafι)
    refine h.trans ?_
    change ((sheafifyMap J T.extensionPresheafι).app U).hom (((toSheafify J M.obj).app U).hom m) =
      ((sheafifyMap J T.extensionPresheafι).app U).hom ((sheafifyIso.inv.hom.app U).hom m)
    rw [toSheafify_app_eq_sheafifyIso_inv]

/-- **A torsor is the torsor of its extension.** Let `M` be a sheaf of `R`-modules on a site and
`P` an `M`-torsor, with extension `0 → M → E_P → R → 0` (`extensionSequence`). The map `p ↦ [p]` is
an isomorphism from `P` to the torsor of the sections of `E_P` over the global section `1`
(`ofShortExact`).

Source: the Stacks Project, Lemma 21.4.3 (Tag 03AJ), one of the two verifications its proof
omits. -/
noncomputable def isoOfShortExactExtension (T : SheafTorsor M) :
    T ≅ ofShortExact T.extensionSequence_shortExact (oneSection (Iso.refl _)) :=
  have := isIso_of_hom (toOfShortExactExtension T)
  asIso (toOfShortExactExtension T)

end Iso

end SheafTorsor

end CategoryTheory
