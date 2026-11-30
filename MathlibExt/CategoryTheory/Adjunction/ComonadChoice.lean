/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Adjunction.RightIsoComparison
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Comonad comparison for independently supplied adjunctions

The published right-adjoint comparison identifies the left adjoints through native
uniqueness. Its unit and counit laws give an isomorphism of the actual induced comonads,
including when the two adjunction structures were supplied independently. The underlying
map is the right comparison followed by the existing canonical left comparison.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe uC vC uD vD

namespace CategoryTheory.Adjunction.ComonadChoice

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {L₀ L₁ : D ⥤ C} {R₀ R₁ : C ⥤ D}
  (a : L₀ ⊣ R₀) (b : L₁ ⊣ R₁)

/-- The underlying iso uses the given right iso and the canonical left-adjoint comparison. -/
def functorIso (r : R₀ ≅ R₁) :
    (a.toComonad : C ⥤ C) ≅ (b.toComonad : C ⥤ C) :=
  Functor.isoWhiskerRight r L₀ ≪≫
    Functor.isoWhiskerLeft R₁ (RightIsoComparison.comparison a b r)

/-- The forward component is the mapped right comparison followed by the canonical left one. -/
@[simp]
theorem functorIso_hom_app (r : R₀ ≅ R₁) (M : C) :
    (functorIso a b r).hom.app M = L₀.map (r.hom.app M) ≫
      (RightIsoComparison.comparison a b r).hom.app (R₁.obj M) := rfl

/-- The inverse reverses the canonical left and right comparisons. -/
@[simp]
theorem functorIso_inv_app (r : R₀ ≅ R₁) (M : C) :
    (functorIso a b r).inv.app M =
      (RightIsoComparison.comparison a b r).inv.app (R₁.obj M) ≫ L₀.map (r.inv.app M) := rfl

/-- The actual counits commute with the given and canonical comparisons. -/
@[reassoc]
theorem counit (r : R₀ ≅ R₁) (M : C) :
    (functorIso a b r).hom.app M ≫ b.counit.app M = a.counit.app M := by
  let c := RightIsoComparison.comparison a b r
  change (L₀.map (r.hom.app M) ≫ c.hom.app (R₁.obj M)) ≫ b.counit.app M = _
  calc
    _ = L₀.map (r.hom.app M) ≫ (c.hom.app (R₁.obj M) ≫ b.counit.app M) :=
      Category.assoc _ _ _
    _ = L₀.map (r.hom.app M) ≫ (L₀.map (r.inv.app M) ≫ a.counit.app M) :=
      congrArg (fun f => L₀.map (r.hom.app M) ≫ f) (RightIsoComparison.counit a b r M)
    _ = L₀.map (r.hom.app M ≫ r.inv.app M) ≫ a.counit.app M := by
      rw [← Category.assoc, ← L₀.map_comp]
    _ = a.counit.app M := by
      rw [r.hom_inv_id_app M, L₀.map_id, Category.id_comp]

/-- At a right-adjoint object, the actual unit square retains the whole comonad component. -/
@[reassoc]
theorem unit_at_right (r : R₀ ≅ R₁) (M : C) :
    r.hom.app M ≫ b.unit.app (R₁.obj M) =
      a.unit.app (R₀.obj M) ≫ r.hom.app (a.toComonad.obj M) ≫
        R₁.map ((functorIso a b r).hom.app M) := by
  let c := RightIsoComparison.comparison a b r
  change r.hom.app M ≫ b.unit.app (R₁.obj M) =
    a.unit.app (R₀.obj M) ≫ r.hom.app (L₀.obj (R₀.obj M)) ≫
      R₁.map (L₀.map (r.hom.app M) ≫ c.hom.app (R₁.obj M))
  calc
    _ = r.hom.app M ≫ (a.unit.app (R₁.obj M) ≫
        r.hom.app (L₀.obj (R₁.obj M)) ≫ R₁.map (c.hom.app (R₁.obj M))) :=
      congrArg (fun f => r.hom.app M ≫ f)
        (RightIsoComparison.unit a b r (R₁.obj M)).symm
    _ = ((r.hom.app M ≫ a.unit.app (R₁.obj M)) ≫
        r.hom.app (L₀.obj (R₁.obj M))) ≫ R₁.map (c.hom.app (R₁.obj M)) := by
      simp only [Category.assoc]
    _ = ((a.unit.app (R₀.obj M) ≫ R₀.map (L₀.map (r.hom.app M))) ≫
        r.hom.app (L₀.obj (R₁.obj M))) ≫ R₁.map (c.hom.app (R₁.obj M)) :=
      congrArg (fun f => (f ≫ r.hom.app (L₀.obj (R₁.obj M))) ≫
        R₁.map (c.hom.app (R₁.obj M))) (a.unit_naturality (r.hom.app M)).symm
    _ = (a.unit.app (R₀.obj M) ≫ (r.hom.app (L₀.obj (R₀.obj M)) ≫
        R₁.map (L₀.map (r.hom.app M)))) ≫ R₁.map (c.hom.app (R₁.obj M)) := by
      exact congrArg (fun f => f ≫ R₁.map (c.hom.app (R₁.obj M)))
        ((Category.assoc _ _ _).trans
          (congrArg (fun f => a.unit.app (R₀.obj M) ≫ f)
            (r.hom.naturality (L₀.map (r.hom.app M)))))
    _ = _ := by simp only [R₁.map_comp, Category.assoc]

/-- Native unit comparison and naturality give the actual comultiplication square. -/
@[reassoc]
theorem comultiplication (r : R₀ ≅ R₁) (M : C) :
    (functorIso a b r).hom.app M ≫ b.toComonad.δ.app M =
      a.toComonad.δ.app M ≫ (functorIso a b r).hom.app (a.toComonad.obj M) ≫
        b.toComonad.map ((functorIso a b r).hom.app M) := by
  let c := RightIsoComparison.comparison a b r
  let θ : L₀.obj (R₀.obj M) ⟶ L₁.obj (R₁.obj M) :=
    L₀.map (r.hom.app M) ≫ c.hom.app (R₁.obj M)
  have hu : r.hom.app M ≫ b.unit.app (R₁.obj M) =
      a.unit.app (R₀.obj M) ≫ r.hom.app (L₀.obj (R₀.obj M)) ≫ R₁.map θ :=
    unit_at_right a b r M
  have hn : L₀.map (b.unit.app (R₁.obj M)) ≫
      c.hom.app (R₁.obj (L₁.obj (R₁.obj M))) =
        c.hom.app (R₁.obj M) ≫ L₁.map (b.unit.app (R₁.obj M)) :=
    c.hom.naturality (b.unit.app (R₁.obj M))
  have hnθ : L₀.map (R₁.map θ) ≫ c.hom.app (R₁.obj (L₁.obj (R₁.obj M))) =
      c.hom.app (R₁.obj (L₀.obj (R₀.obj M))) ≫ L₁.map (R₁.map θ) :=
    c.hom.naturality (R₁.map θ)
  change (L₀.map (r.hom.app M) ≫ c.hom.app (R₁.obj M)) ≫
      L₁.map (b.unit.app (R₁.obj M)) =
    L₀.map (a.unit.app (R₀.obj M)) ≫
      (L₀.map (r.hom.app (L₀.obj (R₀.obj M))) ≫
        c.hom.app (R₁.obj (L₀.obj (R₀.obj M)))) ≫ L₁.map (R₁.map θ)
  calc
    _ = L₀.map (r.hom.app M) ≫
        (c.hom.app (R₁.obj M) ≫ L₁.map (b.unit.app (R₁.obj M))) :=
      Category.assoc _ _ _
    _ = L₀.map (r.hom.app M) ≫
        (L₀.map (b.unit.app (R₁.obj M)) ≫ c.hom.app (R₁.obj (L₁.obj (R₁.obj M)))) :=
      congrArg (fun f => L₀.map (r.hom.app M) ≫ f) hn.symm
    _ = L₀.map (r.hom.app M ≫ b.unit.app (R₁.obj M)) ≫
        c.hom.app (R₁.obj (L₁.obj (R₁.obj M))) :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun f => f ≫ c.hom.app (R₁.obj (L₁.obj (R₁.obj M))))
          (L₀.map_comp (r.hom.app M) (b.unit.app (R₁.obj M))).symm)
    _ = L₀.map (a.unit.app (R₀.obj M) ≫ r.hom.app (L₀.obj (R₀.obj M)) ≫ R₁.map θ) ≫
        c.hom.app (R₁.obj (L₁.obj (R₁.obj M))) :=
      congrArg (fun f => L₀.map f ≫ c.hom.app (R₁.obj (L₁.obj (R₁.obj M)))) hu
    _ = L₀.map (a.unit.app (R₀.obj M)) ≫
        (L₀.map (r.hom.app (L₀.obj (R₀.obj M))) ≫
          (L₀.map (R₁.map θ) ≫ c.hom.app (R₁.obj (L₁.obj (R₁.obj M))))) := by
      simp only [L₀.map_comp, Category.assoc]
    _ = L₀.map (a.unit.app (R₀.obj M)) ≫
        (L₀.map (r.hom.app (L₀.obj (R₀.obj M))) ≫
          (c.hom.app (R₁.obj (L₀.obj (R₀.obj M))) ≫ L₁.map (R₁.map θ))) :=
      congrArg (fun f => L₀.map (a.unit.app (R₀.obj M)) ≫
        (L₀.map (r.hom.app (L₀.obj (R₀.obj M))) ≫ f)) hnθ
    _ = _ := by simp only [Category.assoc]

/-- An actual right-adjoint iso compares the two independently supplied induced comonads. -/
def iso (r : R₀ ≅ R₁) : a.toComonad ≅ b.toComonad :=
  ComonadIso.mk (functorIso a b r) (counit a b r) (comultiplication a b r)

/-- The forward comonad component keeps the given right iso and native left comparison. -/
@[simp]
theorem iso_hom_app (r : R₀ ≅ R₁) (M : C) :
    (iso a b r).hom.app M = L₀.map (r.hom.app M) ≫
      (RightIsoComparison.comparison a b r).hom.app (R₁.obj M) := rfl

/-- Its inverse is the actual reverse component of the same comparison. -/
@[simp]
theorem iso_inv_app (r : R₀ ≅ R₁) (M : C) :
    (iso a b r).inv.app M =
      (RightIsoComparison.comparison a b r).inv.app (R₁.obj M) ≫ L₀.map (r.inv.app M) := rfl

/-- An actual left-adjoint iso has the native conjugate iso of the right adjoints. -/
def rightIsoOfLeft (e : L₀ ≅ L₁) : R₀ ≅ R₁ := conjugateIsoEquiv a b e.symm

/-- The right mate's forward map is the native conjugate of the inverse left map. -/
@[simp]
theorem rightIsoOfLeft_hom (e : L₀ ≅ L₁) :
    (rightIsoOfLeft a b e).hom = conjugateEquiv a b e.inv := rfl

/-- The inverse right mate uses the forward left map with the adjunctions reversed. -/
@[simp]
theorem rightIsoOfLeft_inv (e : L₀ ≅ L₁) :
    (rightIsoOfLeft a b e).inv = conjugateEquiv b a e.hom := rfl

/-- The supplied left iso and its native right mate preserve the actual unit. -/
@[reassoc]
theorem leftIso_unit (e : L₀ ≅ L₁) (X : D) :
    a.unit.app X ≫ (rightIsoOfLeft a b e).hom.app (L₀.obj X) ≫ R₁.map (e.hom.app X) =
      b.unit.app X := by
  have h := unit_conjugateEquiv a b e.inv X
  have hc := congrArg (fun f => f ≫ R₁.map (e.hom.app X)) h
  exact (Category.assoc _ _ _).symm.trans (hc.trans (by
    rw [Category.assoc, ← R₁.map_comp, e.inv_hom_id_app X, R₁.map_id, Category.comp_id]))

/-- Native uniqueness recovers the supplied left iso from its actual right mate. -/
theorem comparison_of_leftIso (e : L₀ ≅ L₁) :
    RightIsoComparison.comparison a b (rightIsoOfLeft a b e) = e := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  let r := rightIsoOfLeft a b e
  let c := RightIsoComparison.comparison a b r
  change c.hom.app X = e.hom.app X
  apply (a.homEquiv X (L₁.obj X)).injective
  apply (cancel_mono (r.hom.app (L₁.obj X))).1
  have hc : a.homEquiv X (L₁.obj X) (c.hom.app X) ≫ r.hom.app (L₁.obj X) = b.unit.app X := by
    simpa only [Category.comp_id, Adjunction.homEquiv_id] using
      RightIsoComparison.forward a b r X (L₁.obj X) (𝟙 (L₁.obj X))
  calc
    _ = b.unit.app X := hc
    _ = a.unit.app X ≫ r.hom.app (L₀.obj X) ≫ R₁.map (e.hom.app X) :=
      (leftIso_unit a b e X).symm
    _ = a.unit.app X ≫ (R₀.map (e.hom.app X) ≫ r.hom.app (L₁.obj X)) := by
      rw [← r.hom.naturality (e.hom.app X)]
    _ = _ := by rw [a.homEquiv_unit]; simp only [Category.assoc]

/-- A supplied left-adjoint iso compares the actual independently supplied induced comonads. -/
def isoOfLeft (e : L₀ ≅ L₁) : a.toComonad ≅ b.toComonad := iso a b (rightIsoOfLeft a b e)

/-- Its forward map keeps the given left component and the natively computed right mate. -/
@[simp]
theorem isoOfLeft_hom_app (e : L₀ ≅ L₁) (M : C) :
    (isoOfLeft a b e).hom.app M = L₀.map ((rightIsoOfLeft a b e).hom.app M) ≫
      e.hom.app (R₁.obj M) := by
  rw [isoOfLeft, iso_hom_app, comparison_of_leftIso]

/-- Its inverse keeps the actual inverse left component and reverse right mate. -/
@[simp]
theorem isoOfLeft_inv_app (e : L₀ ≅ L₁) (M : C) :
    (isoOfLeft a b e).inv.app M = e.inv.app (R₁.obj M) ≫
      L₀.map ((rightIsoOfLeft a b e).inv.app M) := by
  rw [isoOfLeft, iso_inv_app, comparison_of_leftIso]

/-- The actual left-iso comparison still preserves the actual independent counits. -/
@[reassoc]
theorem isoOfLeft_counit (e : L₀ ≅ L₁) (M : C) :
    (isoOfLeft a b e).hom.app M ≫ b.counit.app M = a.counit.app M :=
  (isoOfLeft a b e).hom.app_ε M

section CommonLeft

variable {L : D ⥤ C} (a : L ⊣ R₀) (b : L ⊣ R₁)

/-- Native right-adjoint uniqueness is exactly the mate of the common left identity. -/
theorem rightIsoOfLeft_common : rightIsoOfLeft a b (Iso.refl L) = a.rightAdjointUniq b := rfl

/-- Two independently supplied adjunctions with the same left adjoint have the actual
comonad iso. -/
def isoOfCommonLeft : a.toComonad ≅ b.toComonad := isoOfLeft a b (Iso.refl L)

/-- Its forward map is the given left adjoint applied to native right-adjoint uniqueness. -/
@[simp]
theorem isoOfCommonLeft_hom_app (M : C) :
    (isoOfCommonLeft a b).hom.app M = L.map ((a.rightAdjointUniq b).hom.app M) := by
  have h := isoOfLeft_hom_app a b (Iso.refl L) M
  exact h.trans (Category.comp_id _)

/-- The inverse is the mapped native inverse right-adjoint comparison. -/
@[simp]
theorem isoOfCommonLeft_inv_app (M : C) :
    (isoOfCommonLeft a b).inv.app M = L.map ((a.rightAdjointUniq b).inv.app M) := by
  have h := isoOfLeft_inv_app a b (Iso.refl L) M
  exact h.trans (Category.id_comp _)

/-- The actual common-left comparison retains the independent counits. -/
@[reassoc]
theorem isoOfCommonLeft_counit (M : C) :
    (isoOfCommonLeft a b).hom.app M ≫ b.counit.app M = a.counit.app M :=
  (isoOfCommonLeft a b).hom.app_ε M

end CommonLeft

section CommonRight

variable {R : C ⥤ D} (a : L₀ ⊣ R) (b : L₁ ⊣ R)

/-- The common-right canonical comparison is native left-adjoint uniqueness. -/
theorem comparison_commonRight :
    RightIsoComparison.comparison a b (Iso.refl R) = a.leftAdjointUniq b := by
  have h : a.ofNatIsoRight (Iso.refl R) = a := by
    apply Adjunction.ext
    apply NatTrans.ext
    funext X
    change a.unit.app X ≫ 𝟙 _ = a.unit.app X
    exact Category.comp_id _
  exact congrArg (fun adj => adj.leftAdjointUniq b) h

/-- Native common-right uniqueness gives the actual induced comonad comparison. -/
def isoOfCommonRight : a.toComonad ≅ b.toComonad := iso a b (Iso.refl R)

/-- Its forward map is the native left comparison at the common right object. -/
@[simp]
theorem isoOfCommonRight_hom_app (M : C) :
    (isoOfCommonRight a b).hom.app M = (a.leftAdjointUniq b).hom.app (R.obj M) := by
  rw [isoOfCommonRight, iso_hom_app, comparison_commonRight]
  change L₀.map (𝟙 (R.obj M)) ≫ (a.leftAdjointUniq b).hom.app (R.obj M) = _
  rw [L₀.map_id, Category.id_comp]

/-- Its inverse is the actual reverse left comparison at the common right object. -/
@[simp]
theorem isoOfCommonRight_inv_app (M : C) :
    (isoOfCommonRight a b).inv.app M = (a.leftAdjointUniq b).inv.app (R.obj M) := by
  rw [isoOfCommonRight, iso_inv_app, comparison_commonRight]
  change (a.leftAdjointUniq b).inv.app (R.obj M) ≫ L₀.map (𝟙 (R.obj M)) = _
  rw [L₀.map_id, Category.comp_id]

end CommonRight

/-- Identity right-adjoint comparison retains the actual identity left comparison. -/
theorem comparison_refl : RightIsoComparison.comparison a a (Iso.refl R₀) = Iso.refl L₀ := by
  have h : a.ofNatIsoRight (Iso.refl R₀) = a := by
    apply Adjunction.ext
    apply NatTrans.ext
    funext X
    change a.unit.app X ≫ 𝟙 _ = a.unit.app X
    exact Category.comp_id _
  change (a.ofNatIsoRight (Iso.refl R₀)).leftAdjointUniq a = Iso.refl L₀
  rw [h]
  apply Iso.ext
  exact Adjunction.leftAdjointUniq_refl a

/-- Identity comparison of an adjunction retains the identity induced comonad iso. -/
@[simp]
theorem iso_refl : iso a a (Iso.refl R₀) = Iso.refl a.toComonad := by
  apply Iso.ext
  apply ComonadHom.ext
  funext M
  change L₀.map (𝟙 (R₀.obj M)) ≫
    (RightIsoComparison.comparison a a (Iso.refl R₀)).hom.app (R₀.obj M) = 𝟙 _
  rw [comparison_refl, L₀.map_id]
  exact Category.id_comp _

section Composition

variable {L₂ : D ⥤ C} {R₂ : C ⥤ D} (d : L₂ ⊣ R₂)

/-- Canonical left comparisons compose for independently supplied adjunctions and right isos. -/
theorem comparison_comp (r : R₀ ≅ R₁) (s : R₁ ≅ R₂) :
    RightIsoComparison.comparison a b r ≪≫ RightIsoComparison.comparison b d s =
      RightIsoComparison.comparison a d (r ≪≫ s) := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  let c := RightIsoComparison.comparison a b r
  let c' := RightIsoComparison.comparison b d s
  let c'' := RightIsoComparison.comparison a d (r ≪≫ s)
  change c.hom.app X ≫ c'.hom.app X = c''.hom.app X
  apply (a.homEquiv X (L₂.obj X)).injective
  apply (cancel_mono ((r ≪≫ s).hom.app (L₂.obj X))).1
  have h₁ := RightIsoComparison.forward a b r X (L₂.obj X) (c'.hom.app X)
  have h₂ : b.homEquiv X (L₂.obj X) (c'.hom.app X) ≫ s.hom.app (L₂.obj X) = d.unit.app X := by
    simpa only [Category.comp_id, Adjunction.homEquiv_id] using
      RightIsoComparison.forward b d s X (L₂.obj X) (𝟙 (L₂.obj X))
  have h₃ : a.homEquiv X (L₂.obj X) (c''.hom.app X) ≫
      (r ≪≫ s).hom.app (L₂.obj X) = d.unit.app X := by
    simpa only [Category.comp_id, Adjunction.homEquiv_id] using
      RightIsoComparison.forward a d (r ≪≫ s) X (L₂.obj X) (𝟙 (L₂.obj X))
  calc
    _ = (a.homEquiv X (L₂.obj X) (c.hom.app X ≫ c'.hom.app X) ≫
        r.hom.app (L₂.obj X)) ≫ s.hom.app (L₂.obj X) := (Category.assoc _ _ _).symm
    _ = b.homEquiv X (L₂.obj X) (c'.hom.app X) ≫ s.hom.app (L₂.obj X) :=
      congrArg (fun f => f ≫ s.hom.app (L₂.obj X)) h₁
    _ = d.unit.app X := h₂
    _ = _ := h₃.symm

/-- The actual induced comonad isos compose with the canonical right-isomorphism comparison. -/
theorem iso_comp (r : R₀ ≅ R₁) (s : R₁ ≅ R₂) :
    iso a b r ≪≫ iso b d s = iso a d (r ≪≫ s) := by
  apply Iso.ext
  apply ComonadHom.ext
  funext M
  let c := RightIsoComparison.comparison a b r
  let c' := RightIsoComparison.comparison b d s
  change (L₀.map (r.hom.app M) ≫ c.hom.app (R₁.obj M)) ≫
      (L₁.map (s.hom.app M) ≫ c'.hom.app (R₂.obj M)) =
    L₀.map ((r ≪≫ s).hom.app M) ≫
      (RightIsoComparison.comparison a d (r ≪≫ s)).hom.app (R₂.obj M)
  have hc := congrArg (fun e => e.hom.app (R₂.obj M)) (comparison_comp a b d r s)
  calc
    _ = L₀.map (r.hom.app M) ≫
        (c.hom.app (R₁.obj M) ≫ L₁.map (s.hom.app M)) ≫ c'.hom.app (R₂.obj M) := by
      simp only [Category.assoc]
    _ = L₀.map (r.hom.app M) ≫
        (L₀.map (s.hom.app M) ≫ c.hom.app (R₂.obj M)) ≫ c'.hom.app (R₂.obj M) :=
      congrArg (fun f => L₀.map (r.hom.app M) ≫ f ≫ c'.hom.app (R₂.obj M))
        (c.hom.naturality (s.hom.app M)).symm
    _ = L₀.map (r.hom.app M ≫ s.hom.app M) ≫
        (c.hom.app (R₂.obj M) ≫ c'.hom.app (R₂.obj M)) := by
      rw [L₀.map_comp]
      simp only [Category.assoc]
    _ = _ := congrArg (fun f => L₀.map (r.hom.app M ≫ s.hom.app M) ≫ f) hc

/-- Native right mates compose in the same order as the supplied left isos. -/
theorem rightIsoOfLeft_comp (e : L₀ ≅ L₁) (e' : L₁ ≅ L₂) :
    rightIsoOfLeft a b e ≪≫ rightIsoOfLeft b d e' = rightIsoOfLeft a d (e ≪≫ e') := by
  apply Iso.ext
  change conjugateEquiv a b e.inv ≫ conjugateEquiv b d e'.inv =
    conjugateEquiv a d (e'.inv ≫ e.inv)
  exact conjugateEquiv_comp a b d e.inv e'.inv

/-- Independent left-adjoint comparisons retain actual comonad composition. -/
theorem isoOfLeft_comp (e : L₀ ≅ L₁) (e' : L₁ ≅ L₂) :
    isoOfLeft a b e ≪≫ isoOfLeft b d e' = isoOfLeft a d (e ≪≫ e') := by
  exact (iso_comp a b d (rightIsoOfLeft a b e) (rightIsoOfLeft b d e')).trans
    (congrArg (iso a d) (rightIsoOfLeft_comp a b d e e'))

end Composition

section CommonLeftComposition

variable {L : D ⥤ C} {R₂ : C ⥤ D} (a : L ⊣ R₀) (b : L ⊣ R₁) (d : L ⊣ R₂)

/-- Common-left native comparisons retain composition without a supplied right iso. -/
theorem isoOfCommonLeft_comp :
    isoOfCommonLeft a b ≪≫ isoOfCommonLeft b d = isoOfCommonLeft a d := by
  have h := isoOfLeft_comp a b d (Iso.refl L) (Iso.refl L)
  simpa only [isoOfCommonLeft, Iso.refl_trans] using h

end CommonLeftComposition

end CategoryTheory.Adjunction.ComonadChoice

end
