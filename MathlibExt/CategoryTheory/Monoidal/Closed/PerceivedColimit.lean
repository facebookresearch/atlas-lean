/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Closed.InternalHomInterchange
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Perceived colimits

A target perceives a chosen cocone when internal Hom into that target sends the cocone to a
limit cone on the opposite diagram. The original cocone need not be a colimit. Perception is
also the universal property of extension of maps with an arbitrary tensor parameter.

The orientation here is Mathlib's: `[D, X]` is right adjoint in `X` to left tensoring by `D`.
Thus a generalized element from `S` of `[D, X]` is a map `D ⊗ S ⟶ X`.

## References

* A. Kock, *Synthetic Differential Geometry*, 2nd ed., Appendix D (cartesian closed case).
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.MonoidalClosed

open Category Limits MonoidalCategory Opposite

universe vJ vK v uJ uK u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]
  {J : Type uJ} [Category.{vJ} J] {F : J ⥤ C}

/-- Internal Hom into a fixed target, contravariant in its source: the map induced by
`f : D ⟶ E` is precomposition by `f` from `[E, X]` to `[D, X]`. -/
abbrev exponentInto (X : C) : Cᵒᵖ ⥤ C := internalHom ⋙ (evaluation C C).obj X

/-- Postcomposition by a target map `X ⟶ Y` gives the natural transformation with components
`[D, X] ⟶ [D, Y]`. -/
abbrev exponentIntoMap {X Y : C} (f : X ⟶ Y) : exponentInto X ⟶ exponentInto Y :=
  Functor.whiskerLeft internalHom ((evaluation C C).map f)

/-- The internal restriction cone of a chosen cocone: the leg at `op j` is precomposition
by `c.ι.app j`, from `[c.pt, X]` to `[F.obj j, X]`. -/
abbrev perceivedCone (X : C) (c : Cocone F) : Cone (F.op ⋙ exponentInto X) :=
  (exponentInto X).mapCone c.op

/-- A witness that `X` perceives `c` is a limit witness for the internal restriction cone.
There is no assumption that `c` is a colimit, or that the ambient category has limits. -/
abbrev PerceivesColimit (X : C) (c : Cocone F) := IsLimit (perceivedCone X c)

namespace PerceivesColimit

variable {c : Cocone F} {X : C}

/-- The internal comparison `[c.pt, X] ⟶ l.pt` is induced by restrictions along the legs of
`c`, where `l` is any supplied limit cone of the opposite internal Hom diagram. -/
def comparison {l : Cone (F.op ⋙ exponentInto X)} (hl : IsLimit l) :
    (ihom c.pt).obj X ⟶ l.pt := hl.lift (perceivedCone X c)

/-- The comparison followed by the `op j` projection is precomposition with `c.ι.app j`. -/
@[reassoc (attr := simp)]
theorem comparison_π {l : Cone (F.op ⋙ exponentInto X)} (hl : IsLimit l) (j : Jᵒᵖ) :
    comparison (c := c) hl ≫ l.π.app j = (pre (c.ι.app j.unop)).app X :=
  hl.fac _ j

/-- A perception witness identifies `[c.pt, X]` with the apex of any supplied limit cone;
the forward arrow is the internal comparison and the inverse preserves all projections. -/
def comparisonIso (h : PerceivesColimit X c)
    {l : Cone (F.op ⋙ exponentInto X)} (hl : IsLimit l) : (ihom c.pt).obj X ≅ l.pt :=
  h.conePointUniqueUpToIso hl

/-- The forward arrow of the comparison isomorphism is the canonical internal comparison. -/
@[simp]
theorem comparisonIso_hom (h : PerceivesColimit X c)
    {l : Cone (F.op ⋙ exponentInto X)} (hl : IsLimit l) :
    (h.comparisonIso hl).hom = comparison (c := c) hl := rfl

/-- The inverse of the comparison isomorphism sends restrictions to the supplied projections. -/
@[reassoc (attr := simp)]
theorem comparisonIso_inv_π (h : PerceivesColimit X c)
    {l : Cone (F.op ⋙ exponentInto X)} (hl : IsLimit l) (j : Jᵒᵖ) :
    (h.comparisonIso hl).inv ≫ (pre (c.ι.app j.unop)).app X = l.π.app j :=
  h.fac l j

/-- The internal comparison to a supplied limiting cone is invertible exactly when `X`
perceives `c`. -/
theorem iff_isIso_comparison {l : Cone (F.op ⋙ exponentInto X)} (hl : IsLimit l) :
    Nonempty (PerceivesColimit X c) ↔ IsIso (comparison (c := c) hl) := by
  constructor
  · rintro ⟨h⟩
    rw [← comparisonIso_hom h hl]
    infer_instance
  · intro h
    exact ⟨@IsLimit.ofPointIso _ _ _ _ _ _ _ hl h⟩

end PerceivesColimit

/-- A compatible family at parameter `S` consists of maps `F.obj j ⊗ S ⟶ X` satisfying
`(F.map f ▷ S) ≫ family k = family j` for every arrow `f : j ⟶ k`. -/
abbrev ParameterFamily (F : J ⥤ C) (S X : C) :=
  { family : ∀ j, F.obj j ⊗ S ⟶ X //
    ∀ ⦃j k⦄ (f : j ⟶ k), F.map f ▷ S ≫ family k = family j }

namespace ParameterFamily

variable {S T X Y : C} {c : Cocone F}

/-- Restrict a map `c.pt ⊗ S ⟶ X` along the tensor of each cocone leg with `S`. -/
def restrict (c : Cocone F) (g : c.pt ⊗ S ⟶ X) : ParameterFamily F S X :=
  ⟨fun j ↦ c.ι.app j ▷ S ≫ g, by
    intro j k f
    dsimp
    rw [← comp_whiskerRight_assoc, c.w]⟩

/-- Pull back a compatible family along a parameter map `T ⟶ S`, by precomposing each
component with `F.obj j ⊗ T ⟶ F.obj j ⊗ S`. -/
def reparam (b : ParameterFamily F S X) (p : T ⟶ S) : ParameterFamily F T X :=
  ⟨fun j ↦ F.obj j ◁ p ≫ b.1 j, by
    intro j k f
    dsimp
    rw [← whisker_exchange_assoc, b.2 f]⟩

/-- Postcompose every component of a compatible family by `X ⟶ Y`. -/
def postcomp (b : ParameterFamily F S X) (q : X ⟶ Y) : ParameterFamily F S Y :=
  ⟨fun j ↦ b.1 j ≫ q, by
    intro j k f
    dsimp
    rw [← Category.assoc, b.2 f]⟩

omit [MonoidalClosed C] in
/-- Restriction to the chosen cocone commutes with precomposition in the tensor parameter. -/
@[simp]
theorem restrict_reparam (c : Cocone F) (g : c.pt ⊗ S ⟶ X) (p : T ⟶ S) :
    (restrict c g).reparam p = restrict c (c.pt ◁ p ≫ g) := by
  apply Subtype.ext
  funext j
  exact whisker_exchange_assoc (c.ι.app j) p g

omit [MonoidalClosed C] in
/-- Restriction to the chosen cocone commutes with postcomposition in the target. -/
@[simp]
theorem restrict_postcomp (c : Cocone F) (g : c.pt ⊗ S ⟶ X) (q : X ⟶ Y) :
    (restrict c g).postcomp q = restrict c (g ≫ q) := by
  apply Subtype.ext
  funext j
  exact Category.assoc _ _ _

/-- Curry every compatible map into a leg of a cone over the opposite internal Hom diagram. -/
def toCone (b : ParameterFamily F S X) : Cone (F.op ⋙ exponentInto X) where
  pt := S
  π :=
    { app j := curry (b.1 j.unop)
      naturality {j k} f := by
        change 𝟙 S ≫ curry (b.1 k.unop) =
          curry (b.1 j.unop) ≫ (pre (F.map f.unop)).app X
        rw [Category.id_comp, curry_pre_app, b.2 f.unop] }

/-- Uncurry every leg of a cone over the opposite internal Hom diagram to obtain a compatible
family at its cone point. -/
def ofCone (s : Cone (F.op ⋙ exponentInto X)) : ParameterFamily F s.pt X :=
  ⟨fun j ↦ uncurry (s.π.app (op j)), by
    intro j k f
    let leg : s.pt ⟶ (ihom (F.obj k)).obj X := s.π.app (op k)
    exact (uncurry_pre_app (C := C) (A := F.obj k) (X := X) leg (F.map f)).symm.trans
      (congrArg (fun m : s.pt ⟶ (ihom (F.obj j)).obj X ↦ uncurry m) (s.w f.op))⟩

end ParameterFamily

namespace PerceivesColimit

variable {c : Cocone F} {S T X Y : C}

/-- Extend compatible maps at an arbitrary parameter `S` by currying the components, taking
 the limit lift, and uncurrying to a map `c.pt ⊗ S ⟶ X`. -/
def extend (h : PerceivesColimit X c) (b : ParameterFamily F S X) : c.pt ⊗ S ⟶ X :=
  uncurry (h.lift (ParameterFamily.toCone b))

/-- Restricting the extension along `c.ι.app j ▷ S` recovers the `j`th given map. -/
@[reassoc (attr := simp)]
theorem extend_fac (h : PerceivesColimit X c) (b : ParameterFamily F S X) (j : J) :
    c.ι.app j ▷ S ≫ h.extend b = b.1 j := by
  let s := ParameterFamily.toCone b
  change c.ι.app j ▷ S ≫ uncurry (h.lift s) = b.1 j
  let lift : S ⟶ (ihom c.pt).obj X := h.lift s
  exact (uncurry_pre_app (C := C) (A := c.pt) (X := X) lift (c.ι.app j)).symm.trans
    ((congrArg (fun m : S ⟶ (ihom (F.obj j)).obj X ↦ uncurry m) (h.fac s (op j))).trans
      (uncurry_curry _))

/-- Two maps out of `c.pt ⊗ S` into a perceiving target agree if their restrictions to every
leg of the cocone agree. -/
theorem extend_hom_ext (h : PerceivesColimit X c) {g g' : c.pt ⊗ S ⟶ X}
    (w : ∀ j, c.ι.app j ▷ S ≫ g = c.ι.app j ▷ S ≫ g') : g = g' := by
  apply curry_injective
  apply h.hom_ext
  intro j
  change curry g ≫ (pre (c.ι.app j.unop)).app X =
    curry g' ≫ (pre (c.ι.app j.unop)).app X
  rw [curry_pre_app, curry_pre_app, w]

/-- The extension is the unique map whose restrictions are the prescribed components. -/
theorem extend_unique (h : PerceivesColimit X c) (b : ParameterFamily F S X)
    (g : c.pt ⊗ S ⟶ X) (w : ∀ j, c.ι.app j ▷ S ≫ g = b.1 j) : g = h.extend b :=
  h.extend_hom_ext (fun j ↦ (w j).trans (h.extend_fac b j).symm)

/-- Restriction along the cocone legs is a bijection at every parameter, with inverse
`extend`. Neither the parameter nor the tensor unit is required to detect isomorphisms. -/
@[simps]
def parameterEquiv (h : PerceivesColimit X c) (S : C) :
    (c.pt ⊗ S ⟶ X) ≃ ParameterFamily F S X where
  toFun := ParameterFamily.restrict c
  invFun := h.extend
  left_inv g := (h.extend_unique _ g (fun _ ↦ rfl)).symm
  right_inv b := Subtype.ext (funext (h.extend_fac b))

/-- The inverse to restriction is natural in the parameter: precomposition by `c.pt ◁ p`
commutes with extension. -/
@[simp]
theorem extend_reparam (h : PerceivesColimit X c) (b : ParameterFamily F S X) (p : T ⟶ S) :
    h.extend (b.reparam p) = c.pt ◁ p ≫ h.extend b := by
  symm
  apply h.extend_unique
  intro j
  let leg : F.obj j ⟶ c.pt := c.ι.app j
  change leg ▷ T ≫ c.pt ◁ p ≫ h.extend b = F.obj j ◁ p ≫ b.1 j
  rw [← whisker_exchange_assoc leg p]
  exact congrArg (fun f : F.obj j ⊗ S ⟶ X ↦ (F.obj j ◁ p) ≫ f) (h.extend_fac b j)

/-- The inverse to restriction is natural in maps between perceiving targets:
postcomposition commutes with extension. -/
@[simp]
theorem extend_postcomp (hX : PerceivesColimit X c) (hY : PerceivesColimit Y c)
    (b : ParameterFamily F S X) (q : X ⟶ Y) :
    hY.extend (b.postcomp q) = hX.extend b ≫ q := by
  symm
  apply hY.extend_unique
  intro j
  exact hX.extend_fac_assoc b j q

/-- Conversely, bijectivity of actual restriction at every parameter gives perception of
 the chosen cocone. -/
def ofRestrictionBijective
    (h : ∀ S : C, Function.Bijective (ParameterFamily.restrict (X := X) (S := S) c)) :
    PerceivesColimit X c := by
  let e (S : C) := Equiv.ofBijective _ (h S)
  refine ⟨fun s ↦ curry ((e s.pt).symm (ParameterFamily.ofCone s)), ?_, ?_⟩
  · intro s j
    change curry ((e s.pt).symm (ParameterFamily.ofCone s)) ≫
      (pre (c.ι.app j.unop)).app X = s.π.app j
    rw [curry_pre_app]
    have he := congrArg (fun b : ParameterFamily F s.pt X ↦ b.1 j.unop)
      ((e s.pt).apply_symm_apply (ParameterFamily.ofCone s))
    change c.ι.app j.unop ▷ s.pt ≫ (e s.pt).symm (ParameterFamily.ofCone s) =
      uncurry (s.π.app j) at he
    rw [he]
    let leg : s.pt ⟶ (ihom (F.obj j.unop)).obj X := s.π.app j
    exact curry_uncurry (C := C) (A := F.obj j.unop) leg
  · intro s m hm
    change m = curry ((e s.pt).symm (ParameterFamily.ofCone s))
    apply uncurry_injective
    rw [uncurry_curry]
    apply (e s.pt).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    funext j
    change c.ι.app j ▷ s.pt ≫ uncurry m = uncurry (s.π.app (op j))
    exact (uncurry_pre_app (C := C) (A := c.pt) (X := X) m (c.ι.app j)).symm.trans
      (congrArg (fun a : s.pt ⟶ (ihom (F.obj j)).obj X ↦ uncurry a) (hm (op j)))

/-- Being perceived as a colimit is equivalent to bijectivity of restriction for every parameter. -/
theorem iff_bijective_restrict : Nonempty (PerceivesColimit X c) ↔
    ∀ S : C, Function.Bijective (ParameterFamily.restrict (X := X) (S := S) c) :=
  ⟨fun ⟨h⟩ S ↦ (h.parameterEquiv S).bijective, fun h ↦ ⟨ofRestrictionBijective h⟩⟩

/-- If each right tensor functor `- ⊗ S` preserves the colimit of the given diagram,
every target perceives its colimit cocone. Only preservation for this diagram is used. -/
def ofIsColimit (hc : IsColimit c) (h : ∀ S : C, PreservesColimit F (tensorRight S)) :
    PerceivesColimit X c := by
  apply ofRestrictionBijective
  intro S
  let ht := (letI := h S; isColimitOfPreserves (tensorRight S) hc)
  refine ⟨fun f g w ↦ ht.hom_ext (fun j ↦ congrArg (fun b : ParameterFamily F S X ↦ b.1 j) w),
    fun b ↦ ?_⟩
  let s : Cocone (F ⋙ tensorRight S) :=
    { pt := X
      ι := { app := b.1, naturality := fun j k f ↦ (b.2 f).trans (Category.comp_id _).symm } }
  exact ⟨ht.desc s, Subtype.ext (funext (ht.fac s))⟩

/-- In a braided monoidal closed category, every target perceives every actual colimit
cocone: braiding identifies right tensoring with the left adjoint given by left tensoring. -/
def ofIsColimitBraided [BraidedCategory C] (hc : IsColimit c) : PerceivesColimit X c :=
  ofIsColimit hc (fun _ ↦ inferInstance)

/-- A target isomorphism transports perception of the same chosen cocone, by postcomposition
on the opposite internal Hom diagram. -/
def ofIso (h : PerceivesColimit X c) (e : X ≅ Y) : PerceivesColimit Y c :=
  let iso : exponentInto X ≅ exponentInto Y :=
    Functor.isoWhiskerLeft internalHom ((evaluation C C).mapIso e)
  (IsLimit.equivOfNatIsoOfIso (Functor.isoWhiskerLeft F.op iso)
    (perceivedCone X c) (perceivedCone Y c) (Functor.postcomposeWhiskerLeftMapCone iso c.op)) h

/-- Perception does not depend on the choice of cocone apex up to an isomorphism that commutes
with every leg. The isomorphism of internal Hom apexes is contravariant in that choice. -/
def ofCoconeIso {c' : Cocone F} (h : PerceivesColimit X c) (e : c ≅ c') :
    PerceivesColimit X c' := by
  let apex : c.pt ≅ c'.pt := (Cocone.forget F).mapIso e
  apply h.ofIsoLimit
  refine Cone.ext ((exponentInto X).mapIso apex.op).symm (fun j ↦ ?_)
  symm
  change (exponentInto X).map apex.inv.op ≫ (exponentInto X).map (c'.ι.app j.unop).op =
    (exponentInto X).map (c.ι.app j.unop).op
  rw [← Functor.map_comp, ← op_comp]
  exact congrArg (fun f : F.obj j.unop ⟶ c.pt ↦ (exponentInto X).map f.op) (e.inv.w j.unop)

/-- Any supplied limit of perceiving targets perceives the same cocone. Existence of other
limits, or even finiteness of either diagram, is not required. Extend into each target
separately and assemble the resulting compatible maps using the supplied limit cone. -/
def ofIsLimit {K : Type uK} [Category.{vK} K] {G : K ⥤ C} {l : Cone G}
    (hl : IsLimit l) (h : ∀ k, PerceivesColimit (G.obj k) c) : PerceivesColimit l.pt c := by
  apply ofRestrictionBijective
  intro S
  refine ⟨?_, ?_⟩
  · intro g g' w
    apply hl.hom_ext
    intro k
    apply (h k).extend_hom_ext
    intro j
    simp only [← Category.assoc]
    exact congrArg (fun b : ParameterFamily F S l.pt ↦ b.1 j ≫ l.π.app k) w
  · intro b
    let extensions : Cone G :=
      { pt := c.pt ⊗ S
        π :=
          { app k := (h k).extend (b.postcomp (l.π.app k))
            naturality {k k'} f := by
              change 𝟙 _ ≫ (h k').extend (b.postcomp (l.π.app k')) =
                (h k).extend (b.postcomp (l.π.app k)) ≫ G.map f
              rw [Category.id_comp]
              apply (h k').extend_hom_ext
              intro j
              rw [(h k').extend_fac, (h k).extend_fac_assoc]
              change b.1 j ≫ l.π.app k' = (b.1 j ≫ l.π.app k) ≫ G.map f
              rw [Category.assoc, l.w] } }
    refine ⟨hl.lift extensions, Subtype.ext (funext (fun j ↦ ?_))⟩
    apply hl.hom_ext
    intro k
    change (c.ι.app j ▷ S ≫ hl.lift extensions) ≫ l.π.app k = b.1 j ≫ l.π.app k
    rw [Category.assoc, hl.fac]
    exact (h k).extend_fac (b.postcomp (l.π.app k)) j

/-- If the diagram `G` has a limit, its chosen limit perceives every cocone perceived by
all its objects. This applies to finite diagrams without assuming all finite limits exist. -/
def ofLimit {K : Type uK} [Category.{vK} K] (G : K ⥤ C) [HasLimit G]
    (h : ∀ k, PerceivesColimit (G.obj k) c) : PerceivesColimit (limit G) c :=
  ofIsLimit (limit.isLimit G) h

/-- Projection from the supplied limit of perceiving targets sends its parameterized extension
to the extension of the projected family. -/
@[reassoc]
theorem ofIsLimit_extend_π {K : Type uK} [Category.{vK} K] {G : K ⥤ C} {l : Cone G}
    (hl : IsLimit l) (h : ∀ k, PerceivesColimit (G.obj k) c)
    (b : ParameterFamily F S l.pt) (k : K) :
    (ofIsLimit hl h).extend b ≫ l.π.app k = (h k).extend (b.postcomp (l.π.app k)) :=
  (extend_postcomp (ofIsLimit hl h) (h k) b (l.π.app k)).symm

/-- Perception transfers from `X` to `Y` if the restriction diagram and cone for `Y` are
identified with those for `X` postcomposed by `G`, and `G` preserves this limit. The natural
isomorphism on the source gives the cone comparison including its apex. -/
def ofWhiskerRightIso (h : PerceivesColimit X c) (G : C ⥤ C)
    (e : exponentInto Y ≅ exponentInto X ⋙ G)
    [PreservesLimit (F.op ⋙ exponentInto X) G] : PerceivesColimit Y c :=
  (IsLimit.equivOfNatIsoOfIso (Functor.isoWhiskerLeft F.op e) (perceivedCone Y c)
    ((exponentInto X ⋙ G).mapCone c.op) (Functor.postcomposeWhiskerLeftMapCone e c.op)).symm
      ((isLimitOfPreserves G h).ofIsoLimit (Functor.mapConeMapCone c.op))

variable [BraidedCategory C]

/-- The comparison `[D, [A, X]] ≅ [A, [D, X]]`, natural under restriction in `D`,
is the mate of the associator-dressed braiding. -/
def exponentIntoMappingObjectIso (A X : C) :
    exponentInto ((ihom A).obj X) ≅ exponentInto X ⋙ ihom A :=
  NatIso.ofComponents (fun D ↦ (ihomInterchange A D.unop).app X)
    (fun f ↦ ihomInterchange_hom_pre A f.unop X)

/-- Mapping objects into a perceiving target perceive the same cocone in a braided monoidal
closed category. This uses the natural interchange and the right adjoint `[A, -]`. -/
def mappingObject (h : PerceivesColimit X c) (A : C) :
    PerceivesColimit ((ihom A).obj X) c :=
  h.ofWhiskerRightIso (ihom A) (exponentIntoMappingObjectIso A X)

end PerceivesColimit

section ClosedChoice

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {J : Type uJ} [Category.{vJ} J] {F : J ⥤ C}

/-- Perception of the chosen cocone is independent of the selected right adjoints. The transport
keeps the bijection of maps with compatible families at every tensor parameter. -/
def PerceivesColimit.equivOfMonoidalClosed (first second : MonoidalClosed C)
    (X : C) (c : Cocone F) :
    @PerceivesColimit C _ _ first J _ F X c ≃ @PerceivesColimit C _ _ second J _ F X c where
  toFun h := @PerceivesColimit.ofRestrictionBijective C _ _ second J _ F c X
    (fun S ↦ (@PerceivesColimit.parameterEquiv C _ _ first J _ F c X h S).bijective)
  invFun h := @PerceivesColimit.ofRestrictionBijective C _ _ first J _ F c X
    (fun S ↦ (@PerceivesColimit.parameterEquiv C _ _ second J _ F c X h S).bijective)
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

end ClosedChoice

end CategoryTheory.MonoidalClosed
