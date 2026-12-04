/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Sites.JointlySurjective
public import Mathlib.CategoryTheory.Sites.MorphismProperty
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Descent for locally regular maps

An arbitrary category of spaces is presented by a faithful functor to `TopCat` and a predicate
selecting its point maps. A basis of regular open parametrizations refines every open
neighborhood, and regularity is local along that basis. Distinguished open embeddings whose
inverses preserve regular point maps then generate a subcanonical coverage. Refinements, not
site pullbacks, supply its base-change axiom. The same pointwise gluing argument applies to any
presheaf of functions with a local regularity predicate, including targets not represented by an
object of the site.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory

open Set Opposite

universe u v t w a

variable {C : Type u} [Category.{v} C] (F : C ⥤ TopCat.{t})

/-- For `f : X ⟶ Y`, the point map `F.map f` is an open embedding, and for every morphism
`g : Z ⟶ Y` whose point map lands in `range (F.map f)`, the composite of `F.map g` with the
native inverse homeomorphism `range (F.map f) ≃ₜ F.obj X` satisfies `IsRegular`. The inverse
and both inverse laws are those of Mathlib's homeomorphism onto the range. -/
structure RegularOpenEmbedding
    (IsRegular : {X Y : C} → (F.obj X → F.obj Y) → Prop)
    {X Y : C} (f : X ⟶ Y) where
  /-- The point map is an open embedding. -/
  isOpenEmbedding : Topology.IsOpenEmbedding (F.map f)
  /-- Composition of a regular map into the image with the inverse remains regular. -/
  inverse_comp_regular : ∀ {Z : C} (g : Z ⟶ Y)
    (hRange : ∀ x, F.map g x ∈ Set.range (F.map f)),
    IsRegular (fun x ↦ isOpenEmbedding.toHomeomorph.symm ⟨F.map g x, hRange x⟩)

/-- A presentation of morphisms as regular point maps, together with a neighborhood basis.
`ofRegular` realizes a selected function with exactly that point map. `OpenEmbeddings` is a
chosen class of topological open embeddings whose native inverse preserves regular maps into
its range. `Basis` is contained in this class and its ranges refine every open neighborhood.
A function is regular if around each point its composite with a basis arrow is regular. -/
structure LocalMapStructure where
  /-- Predicate on point maps, with arbitrary source and target objects. -/
  IsRegular : {X Y : C} → (F.obj X → F.obj Y) → Prop
  /-- Every morphism has a regular point map. -/
  map_regular : ∀ {X Y : C} (f : X ⟶ Y), IsRegular (F.map f)
  /-- Realize a regular point map as a morphism. -/
  ofRegular : ∀ {X Y : C} (f : F.obj X → F.obj Y), IsRegular f → (X ⟶ Y)
  /-- Realization retains the literal point map. -/
  map_ofRegular : ∀ {X Y : C} (f : F.obj X → F.obj Y) (hf : IsRegular f) (x : F.obj X),
    F.map (ofRegular f hf) x = f x
  /-- The distinguished open embeddings, chosen by the regularity theory. -/
  OpenEmbeddings : MorphismProperty C
  /-- Distinguished embeddings have topological openness and regular inverse composition. -/
  open_embedding : ∀ {X Y : C} (f : X ⟶ Y),
    OpenEmbeddings f → RegularOpenEmbedding F IsRegular f
  /-- The chosen local parametrizations, expressed as a native morphism property. -/
  Basis : MorphismProperty C
  /-- Every basis arrow belongs to the distinguished open class. -/
  basis_open : ∀ {X Y : C} (f : X ⟶ Y), Basis f → OpenEmbeddings f
  /-- Basis ranges refine arbitrary open neighborhoods of any point. -/
  basis_neighborhood : ∀ (X : C) (s : Set (F.obj X)), IsOpen s →
    ∀ x ∈ s, ∃ (U : C) (k : U ⟶ X), Basis k ∧
      x ∈ Set.range (F.map k) ∧ Set.range (F.map k) ⊆ s
  /-- Regularity is local along basis arrows containing each point in their range. -/
  local_regular : ∀ {X Y : C} (f : F.obj X → F.obj Y),
    (∀ x, ∃ (U : C) (k : U ⟶ X), Basis k ∧ x ∈ Set.range (F.map k) ∧
      IsRegular (f ∘ F.map k)) → IsRegular f

namespace LocalMapStructure

variable {F} (D : LocalMapStructure F)

/-- The intersection of the native jointly-surjective precoverage (via `F`) with the native
precoverage of the distinguished regular open embeddings of `D`. -/
def openPrecoverage : Precoverage C :=
  Types.jointlySurjectivePrecoverage.comap (F ⋙ forget TopCat) ⊓ D.OpenEmbeddings.precoverage

/-- A basic covering family of `X`: every member lies in `D.OpenEmbeddings`, and the point
maps `F.map f` of the members are jointly surjective onto `F.obj X`. -/
abbrev IsOpenCovering {X : C} (R : Presieve X) : Prop := R ∈ D.openPrecoverage X

/-- Every point `x` of `F.obj X` lies in the range of `F.map f` for some member `f` of a
basic open covering family `R`. -/
lemma cover_surjective {X : C} {R : Presieve X} (hR : D.IsOpenCovering R) (x : F.obj X) :
    ∃ (U : C) (f : U ⟶ X), R f ∧ x ∈ Set.range (F.map f) :=
  (Presieve.mem_comap_jointlySurjectivePrecoverage_iff (F ⋙ forget TopCat)).mp hR.1 x

/-- Factor `g : Z → Y` through a regular open embedding `f : X → Y` when its point map
lands in the image of `f`, by applying the native inverse homeomorphism on that image. -/
def factor {X Y Z : C} (f : X ⟶ Y) (d : RegularOpenEmbedding F D.IsRegular f)
    (g : Z ⟶ Y) (hRange : ∀ x, F.map g x ∈ Set.range (F.map f)) : Z ⟶ X :=
  D.ofRegular (fun x ↦ d.isOpenEmbedding.toHomeomorph.symm ⟨F.map g x, hRange x⟩)
    (d.inverse_comp_regular g hRange)

variable [F.Faithful]

/-- For faithful `F`, composing the factorization with the embedding recovers the map:
`D.factor f d g hRange ≫ f = g`. -/
@[reassoc (attr := simp)]
lemma factor_fac {X Y Z : C} (f : X ⟶ Y) (d : RegularOpenEmbedding F D.IsRegular f)
    (g : Z ⟶ Y) (hRange : ∀ x, F.map g x ∈ Set.range (F.map f)) :
    D.factor f d g hRange ≫ f = g := by
  apply F.map_injective
  apply ConcreteCategory.hom_ext
  intro x
  rw [F.map_comp]
  change F.map f (F.map (D.factor f d g hRange) x) = F.map g x
  dsimp only [factor]
  rw [D.map_ofRegular]
  exact congrArg Subtype.val (d.isOpenEmbedding.toHomeomorph.apply_symm_apply
    ⟨F.map g x, hRange x⟩)

/-- For faithful `F`, every morphism `l` with `l ≫ f = g` equals `D.factor f d g hRange`. -/
lemma factor_unique {X Y Z : C} (f : X ⟶ Y) (d : RegularOpenEmbedding F D.IsRegular f)
    (g : Z ⟶ Y) (hRange : ∀ x, F.map g x ∈ Set.range (F.map f))
    (l : Z ⟶ X) (hl : l ≫ f = g) : l = D.factor f d g hRange := by
  apply F.map_injective
  apply ConcreteCategory.hom_ext
  intro x
  apply d.isOpenEmbedding.injective
  have h := hl.trans (D.factor_fac f d g hRange).symm
  have hAt := congrArg (fun k : Z ⟶ Y ↦ F.map k x) h
  simpa only [F.map_comp, TopCat.comp_app] using hAt

omit [F.Faithful] in
/-- Function-valued presheaf data with a local regularity predicate. Evaluation is injective
and takes restriction along `f` to precomposition with `F.map f`. Every section is regular,
`ofRegular` realizes every regular function, and regularity is local along `D.Basis`. These
are point-map and locality laws, not an assumed sheaf or amalgamation condition. -/
structure FunctionData (S : Cᵒᵖ ⥤ Type w) (A : Type a) where
  /-- Interpret a section as an `A`-valued function. -/
  eval : ∀ X, S.obj (op X) → F.obj X → A
  /-- Sections are determined by their values. -/
  eval_injective : ∀ X, Function.Injective (eval X)
  /-- Restricting a section precomposes its point map with the arrow's point map. -/
  eval_map : ∀ {X Y : C} (f : X ⟶ Y) (s : S.obj (op Y)) (x : F.obj X),
    eval X (S.map f.op s) x = eval Y s (F.map f x)
  /-- Regularity predicate for `A`-valued functions on each object. -/
  IsRegular : ∀ X, (F.obj X → A) → Prop
  /-- Evaluations of all sections are regular. -/
  eval_regular : ∀ X (s : S.obj (op X)), IsRegular X (eval X s)
  /-- A section realizing a regular function. -/
  ofRegular : ∀ X (f : F.obj X → A), IsRegular X f → S.obj (op X)
  /-- The realizing section has exactly the prescribed values. -/
  eval_ofRegular : ∀ X (f : F.obj X → A) (hf : IsRegular X f) (x : F.obj X),
    eval X (ofRegular X f hf) x = f x
  /-- Regularity can be checked after basis parametrizations around every point. -/
  local_regular : ∀ X (f : F.obj X → A),
    (∀ x, ∃ (U : C) (k : U ⟶ X), D.Basis k ∧ x ∈ Set.range (F.map k) ∧
      IsRegular U (f ∘ F.map k)) → IsRegular X f

variable {S : Cᵒᵖ ⥤ Type w} {A : Type a} (G : D.FunctionData S A)

/-- For faithful `F`, members `s f₁` and `s f₂` of a compatible family on a basic open cover
take the same value at points `u₁`, `u₂` with `F.map f₁ u₁ = F.map f₂ u₂`. No pullback of
`f₁` and `f₂` is assumed to exist in `C`. -/
lemma compatible_value_eq {X : C} {R : Presieve X} (hR : D.IsOpenCovering R)
    (s : R.FamilyOfElements S) (hs : s.Compatible)
    {U₁ U₂ : C} (f₁ : U₁ ⟶ X) (f₂ : U₂ ⟶ X) (hf₁ : R f₁) (hf₂ : R f₂)
    (u₁ : F.obj U₁) (u₂ : F.obj U₂) (hmap : F.map f₁ u₁ = F.map f₂ u₂) :
    G.eval U₁ (s f₁ hf₁) u₁ = G.eval U₂ (s f₂ hf₂) u₂ := by
  let d₁ := D.open_embedding f₁ (hR.2 hf₁)
  let d₂ := D.open_embedding f₂ (hR.2 hf₂)
  let x : F.obj X := F.map f₁ u₁
  have hx₁ : x ∈ Set.range (F.map f₁) := ⟨u₁, rfl⟩
  have hx₂ : x ∈ Set.range (F.map f₂) := ⟨u₂, hmap.symm⟩
  obtain ⟨V, k, hk, ⟨z, hz⟩, hsub⟩ := D.basis_neighborhood X
    (Set.range (F.map f₁) ∩ Set.range (F.map f₂))
    (d₁.isOpenEmbedding.isOpen_range.inter d₂.isOpenEmbedding.isOpen_range) x ⟨hx₁, hx₂⟩
  have hRange₁ : ∀ w, F.map k w ∈ Set.range (F.map f₁) := fun w ↦ (hsub ⟨w, rfl⟩).1
  have hRange₂ : ∀ w, F.map k w ∈ Set.range (F.map f₂) := fun w ↦ (hsub ⟨w, rfl⟩).2
  let l₁ := D.factor f₁ d₁ k hRange₁
  let l₂ := D.factor f₂ d₂ k hRange₂
  have hcomp₁ : l₁ ≫ f₁ = k := D.factor_fac _ _ _ _
  have hcomp₂ : l₂ ≫ f₂ = k := D.factor_fac _ _ _ _
  have hl₁ : F.map l₁ z = u₁ := by
    apply d₁.isOpenEmbedding.injective
    have hAt := congrArg (fun m : V ⟶ X ↦ F.map m z) hcomp₁
    rw [F.map_comp, TopCat.comp_app] at hAt
    exact hAt.trans hz
  have hl₂ : F.map l₂ z = u₂ := by
    apply d₂.isOpenEmbedding.injective
    have hAt := congrArg (fun m : V ⟶ X ↦ F.map m z) hcomp₂
    rw [F.map_comp, TopCat.comp_app] at hAt
    exact hAt.trans (hz.trans hmap)
  have hSections := hs l₁ l₂ hf₁ hf₂ (hcomp₁.trans hcomp₂.symm)
  have hAt := congrArg (fun q : S.obj (op V) ↦ G.eval V q z) hSections
  simpa only [G.eval_map, hl₁, hl₂] using hAt

omit [F.Faithful] in
/-- A selected cover arrow and a point above `x`, represented by native dependent sums:
`(U,f,u)` with `R f` and `F.map f u = x`. Joint surjectivity is the only hypothesis. -/
def chosenCoverPoint {X : C} {R : Presieve X} (hR : D.IsOpenCovering R)
    (x : F.obj X) : Σ (U : C) (f : U ⟶ X), {u : F.obj U // R f ∧ F.map f u = x} :=
  Classical.choice (by
    obtain ⟨U, f, hf, u, hu⟩ := D.cover_surjective hR x
    exact ⟨⟨U, f, u, hf, hu⟩⟩)

omit [F.Faithful] in
/-- The value at `x` of the function glued from a family `s` on a basic open cover is
`G.eval U (s f hf) u`, for the point `(U, f, u)` above `x` given by `chosenCoverPoint`. The
definition accepts any family; compatibility is a hypothesis of the lemmas about it. -/
def gluedFunction {X : C} {R : Presieve X} (hR : D.IsOpenCovering R)
    (s : R.FamilyOfElements S) : F.obj X → A := fun x ↦
  let c := D.chosenCoverPoint hR x
  G.eval c.1 (s c.2.1 c.2.2.property.1) c.2.2.val

/-- For faithful `F` and a compatible family on a basic open cover, the glued function
satisfies `D.gluedFunction G hR s (F.map f u) = G.eval U (s f hf) u` on each member `f`. -/
lemma gluedFunction_cover {X : C} {R : Presieve X} (hR : D.IsOpenCovering R)
    (s : R.FamilyOfElements S) (hs : s.Compatible) {U : C} (f : U ⟶ X) (hf : R f)
    (u : F.obj U) : D.gluedFunction G hR s (F.map f u) = G.eval U (s f hf) u := by
  let c := D.chosenCoverPoint hR (F.map f u)
  exact D.compatible_value_eq G hR s hs c.2.1 f c.2.2.property.1 hf c.2.2.val u
    c.2.2.property.2

/-- For faithful `F` and a compatible family on a basic open cover, the glued function
satisfies the regularity predicate `G.IsRegular` on the covered object. -/
lemma gluedFunction_regular {X : C} {R : Presieve X} (hR : D.IsOpenCovering R)
    (s : R.FamilyOfElements S) (hs : s.Compatible) :
    G.IsRegular X (D.gluedFunction G hR s) := by
  apply G.local_regular
  intro x
  let c := D.chosenCoverPoint hR x
  let d := D.open_embedding c.2.1 (hR.2 c.2.2.property.1)
  obtain ⟨V, k, hk, hx, hsub⟩ := D.basis_neighborhood X (Set.range (F.map c.2.1))
    d.isOpenEmbedding.isOpen_range x ⟨c.2.2.val, c.2.2.property.2⟩
  have hRange : ∀ z, F.map k z ∈ Set.range (F.map c.2.1) := fun z ↦ hsub ⟨z, rfl⟩
  let l := D.factor c.2.1 d k hRange
  have hcomp : l ≫ c.2.1 = k := D.factor_fac _ _ _ _
  refine ⟨V, k, hk, hx, ?_⟩
  have heq : D.gluedFunction G hR s ∘ F.map k =
      G.eval V (S.map l.op (s c.2.1 c.2.2.property.1)) := by
    funext z
    have hAt := congrArg (fun m : V ⟶ X ↦ F.map m z) hcomp
    rw [F.map_comp, TopCat.comp_app] at hAt
    change D.gluedFunction G hR s (F.map k z) = _
    rw [← hAt, D.gluedFunction_cover G hR s hs c.2.1 c.2.2.property.1, G.eval_map]
  rw [heq]
  exact G.eval_regular _ _

include G in
/-- For faithful `F` and function data `G` on `S`, every compatible family of sections of `S`
on a basic open covering family `R` has a unique amalgamation: `S` is a sheaf for `R`. -/
lemma isSheafFor {X : C} {R : Presieve X} (hR : D.IsOpenCovering R) : R.IsSheafFor S := by
  intro s hs
  let g := G.ofRegular X (D.gluedFunction G hR s) (D.gluedFunction_regular G hR s hs)
  have hg : s.IsAmalgamation g := by
    intro U f hf
    apply G.eval_injective U
    funext u
    rw [G.eval_map, G.eval_ofRegular, D.gluedFunction_cover G hR s hs f hf]
  refine ⟨g, hg, ?_⟩
  intro q hq
  apply G.eval_injective X
  funext x
  obtain ⟨U, f, hf, u, rfl⟩ := D.cover_surjective hR x
  have hAt := congrArg (fun b : S.obj (op U) ↦ G.eval U b u) ((hq f hf).trans (hg f hf).symm)
  simpa only [G.eval_map] using hAt

/-- For faithful `F`, morphisms into `T` as function data: evaluation is `F.map`, restriction
is composition, and regularity, realization and locality are those of `D`. -/
def yonedaFunctionData (T : C) : D.FunctionData (yoneda.obj T) (F.obj T) where
  eval _ s := F.map s
  eval_injective _ := fun f g h ↦ F.map_injective (ConcreteCategory.hom_ext _ _ (congrFun h))
  eval_map f s x := by
    change F.map (f ≫ s) x = F.map s (F.map f x)
    rw [F.map_comp]
    rfl
  IsRegular _ f := D.IsRegular f
  eval_regular _ s := D.map_regular s
  ofRegular _ f hf := D.ofRegular f hf
  eval_ofRegular _ f hf x := D.map_ofRegular f hf x
  local_regular _ f hf := D.local_regular f hf

omit [F.Faithful] in
/-- Distinguished open embeddings into `Y` whose composites with `g : Y → X` factor
through an arrow of `R`, without choosing or assuming pullback objects in `C`. -/
def pullbackRefinement {X Y : C} (R : Presieve X) (g : Y ⟶ X) : Presieve Y :=
  fun V k ↦ D.OpenEmbeddings k ∧ ∃ (U : C) (l : V ⟶ U) (f : U ⟶ X),
    R f ∧ l ≫ f = k ≫ g

omit [F.Faithful] in
/-- Every refinement arrow factors through the original family along `g`. -/
lemma pullbackRefinement_factorsThruAlong {X Y : C} (R : Presieve X) (g : Y ⟶ X) :
    (D.pullbackRefinement R g).FactorsThruAlong R g := by
  intro V k hk
  obtain ⟨U, l, f, hf, hcomm⟩ := hk.2
  exact ⟨U, l, f, hf, hcomm⟩

/-- For faithful `F`, if `R` is a basic open covering family of `X`, then for every
`g : Y ⟶ X` the family `D.pullbackRefinement R g` is a basic open covering family of `Y`. -/
lemma pullbackRefinement_covering {X Y : C} {R : Presieve X} (hR : D.IsOpenCovering R)
    (g : Y ⟶ X) : D.IsOpenCovering (D.pullbackRefinement R g) := by
  constructor
  · apply (Presieve.mem_comap_jointlySurjectivePrecoverage_iff (F ⋙ forget TopCat)).mpr
    intro y
    obtain ⟨U, f, hf, hgf⟩ := D.cover_surjective hR (F.map g y)
    let d := D.open_embedding f (hR.2 hf)
    have hs : IsOpen (F.map g ⁻¹' Set.range (F.map f)) :=
      d.isOpenEmbedding.isOpen_range.preimage (F.map g).hom.continuous
    obtain ⟨V, k, hk, hy, hsub⟩ := D.basis_neighborhood Y _ hs y hgf
    have hRange : ∀ z, F.map (k ≫ g) z ∈ Set.range (F.map f) := by
      intro z
      rw [F.map_comp]
      exact hsub ⟨z, rfl⟩
    let l := D.factor f d (k ≫ g) hRange
    exact ⟨V, k, ⟨D.basis_open k hk, U, l, f, hf, D.factor_fac _ _ _ _⟩, hy⟩
  · intro V k hk
    exact hk.1

/-- For faithful `F`, the coverage whose covering families are the basic open covering
families, with base change along `g` given by `pullbackRefinement`. No `HasPullbacks C`
hypothesis is imposed. -/
def openCoverage : Coverage C where
  toPrecoverage := D.openPrecoverage
  pullback := fun _ _ g _ hR ↦ ⟨D.pullbackRefinement _ g,
    D.pullbackRefinement_covering hR g, D.pullbackRefinement_factorsThruAlong _ g⟩

/-- For faithful `F`, the Grothendieck topology generated by the coverage `D.openCoverage`. -/
def openTopology : GrothendieckTopology C := D.openCoverage.toGrothendieck

/-- For faithful `F`, the sieve generated by a basic open covering family covers in
`D.openTopology`. -/
lemma generate_mem_openTopology {X : C} (R : Presieve X) (hR : D.IsOpenCovering R) :
    Sieve.generate R ∈ D.openTopology X :=
  Coverage.Saturate.of X R hR

/-- For faithful `F`, the topology `D.openTopology` is subcanonical: every represented
presheaf `yoneda.obj T` is a sheaf. -/
instance openTopology_subcanonical : D.openTopology.Subcanonical := by
  refine .of_isSheaf_yoneda_obj _ fun T ↦ ?_
  change Presieve.IsSheaf D.openCoverage.toGrothendieck (yoneda.obj T)
  rw [Presieve.isSheaf_coverage]
  intro X R hR
  exact D.isSheafFor (D.yonedaFunctionData T) hR

end LocalMapStructure
end CategoryTheory
