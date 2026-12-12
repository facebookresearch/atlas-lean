/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.StarLifting
public import MathlibExt.Topology.Covering.DeckTransformations
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.IsoCat

/-!
# Reconstructing a covering's fundamental groupoid from monodromy

## References

* J. P. May, *A Concise Course in Algebraic Topology*,
  [author's revised online edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
  Chapter 3, §§2–6, pp. 22–28.
-/

public noncomputable section

open CategoryTheory Function

namespace CategoryTheory.GroupoidCover

variable {B : Type*} [Groupoid B]

/-- **The category of elements of a groupoid action is star-covering.**
For a set-valued functor on a groupoid, the element projection gives unique outgoing
and incoming lifts. It need not be surjective on objects: empty fibers are allowed.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised online edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 3, §3, p. 23 (star lifting and fiber translation) and §6, p. 27 (constructing
connected covers from transitive orbits). The formulation using elements of an arbitrary
set-valued functor is derived here. -/
theorem elements_covering (T : B ⥤ Type*) : (Functor.Elements.π T).toPrefunctor.IsCovering := by
  apply Prefunctor.isCovering_of_bijective_star; intro e
  let lift (s : Quiver.Star e.obj) : Quiver.Star e :=
    ⟨T.elementsMk s.1 (T.map s.2 e.val), Functor.Elements.homMk s.2 rfl⟩
  apply Function.bijective_iff_has_inverse.mpr; refine ⟨lift, ?_, ?_⟩
  · rintro ⟨v, k⟩; cases v with
    | @mk b t =>
      obtain ⟨f, hf⟩ := k; change e.obj ⟶ b at f
      change T.map f e.val = t at hf; subst t; rfl
  · rintro ⟨_, _⟩; rfl

/-- **A lift to the groupoid of elements exists exactly at a fixed fiber element.**
For a functor from a groupoid reachable from one marked object, a prescribed element of
its image fiber determines a unique strict lift if and only if every loop at that object
acts trivially on that element. Other elements of the same fiber need not be fixed.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised online edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 3, §5, p. 25, for the isotropy description and lifting theorem. This form uses
the category of elements and does not require its action to be transitive. -/
theorem lift_to_elements_iff {C : Type*} [Groupoid C] (T : B ⥤ Type*) (F : C ⥤ B)
    (x : C) (t : T.obj (F.obj x)) (reach : ∀ z : C, Nonempty (x ⟶ z)) :
    (∃! L : C ⥤ T.Elements, L.obj x = T.elementsMk _ t ∧ L ⋙ Functor.Elements.π T = F) ↔
      ∀ l : x ⟶ x, T.map (F.map l) t = t := by
  let P := Functor.Elements.π T
  let e := T.elementsMk (F.obj x) t
  rw [existsUnique_lift_iff P (elements_covering T) F x e rfl reach]
  constructor
  · intro inc l
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := inc (show F.mapEnd x (.of l) ∈ (F.mapEnd x).range from ⟨_, rfl⟩)
    have eq := congrArg End.asHom hv
    change (𝟙 _) ≫ v.asHom.hom ≫ (𝟙 _) = F.map l at eq
    simp only [Category.id_comp, Category.comp_id] at eq
    rw [← eq]; exact v.asHom.map_val
  · rintro fixed _ ⟨v, rfl⟩
    let u : e ⟶ e := Functor.Elements.homMk (F.map v.asHom) (fixed v.asHom)
    refine ⟨P.mapEnd e (.of u), ⟨.of u, rfl⟩, End.ext ?_⟩
    change (𝟙 _) ≫ F.map v.asHom ≫ 𝟙 _ = F.map v.asHom; simp

private lemma isoStar {E : Type*} [Groupoid E] (F : E ⥤ B) [F.IsIso] :
    F.toPrefunctor.IsCovering := by
  apply Prefunctor.isCovering_of_bijective_star; intro e; constructor
  · rintro ⟨a, f⟩ ⟨b, g⟩ h
    obtain rfl := F.bijective_obj.injective (congrArg Sigma.fst h : F.obj a = F.obj b)
    have eq : F.map f = F.map g := by simpa using h
    rw [F.map_injective eq]
  · rintro ⟨b, f⟩; obtain ⟨a, rfl⟩ := F.bijective_obj.surjective b
    obtain ⟨g, rfl⟩ := F.map_surjective f; exact ⟨⟨a, g⟩, rfl⟩

end CategoryTheory.GroupoidCover

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} (hp : IsCoveringMap p)

/-- **Path classes upstairs are the arrows of monodromy with the specified endpoints.**
For two points of a covering space, projecting path classes gives a bijection onto the
base path classes whose forward monodromy sends the first point to the second. No
connectivity or local connectivity of either space is needed.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised online edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 3, §§2–3, pp. 22–23, unique path lifting and the proposition on fundamental
groupoids of covering spaces. The endpoint-specific bijection for possibly disconnected
spaces is derived here from the existing path-class lift and monodromy. -/
def pathClassEquivMonodromy (a b : E) : Path.Homotopic.Quotient a b ≃
    {q : Path.Homotopic.Quotient (p a) (p b) // hp.monodromy q ⟨a, rfl⟩ = ⟨b, rfl⟩} := by
  refine Equiv.ofBijective (fun g => ⟨g.map ⟨p, hp.continuous⟩, hp.monodromy_map g⟩) ⟨?_, ?_⟩
  · intro g h eq; exact hp.injective_path_homotopic_map a b (congrArg Subtype.val eq)
  · rintro ⟨q, h⟩; let e : p ⁻¹' {p a} := ⟨a, rfl⟩
    have dst : b = (hp.monodromy q e).val := (congrArg Subtype.val h).symm
    refine ⟨(hp.liftPathQuotient q e).cast rfl dst, Subtype.ext ?_⟩
    change ((hp.liftPathQuotient q e).cast rfl dst).map ⟨p, hp.continuous⟩ = q
    rw [Path.Homotopic.Quotient.map_cast, hp.map_liftPathQuotient]
    exact eq_of_heq (((q.cast _ _).cast_heq _ _).trans (q.cast_heq _ _))

@[simp] lemma pathClassEquivMonodromy_apply (a b : E) (g : Path.Homotopic.Quotient a b) :
    (hp.pathClassEquivMonodromy a b g).val = g.map ⟨p, hp.continuous⟩ := by rfl

/-- **The total fundamental groupoid maps to the category of elements of monodromy.**
Each point is recorded in its actual fiber; each path class is sent to its projection
with the equality asserting its transported endpoint. Forgetting the fiber element is
exactly the functor induced by the covering map.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised online edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 3, §3, p. 23, for the covering functor and its fiber translations. The comparison
to the existing category of elements is derived here. -/
@[expose] def toMonodromyElements : FundamentalGroupoid E ⥤ hp.monodromyFunctor.Elements where
  obj a := hp.monodromyFunctor.elementsMk (.mk (p a.as)) ⟨a.as, rfl⟩
  map g := Functor.Elements.homMk (g.map ⟨p, hp.continuous⟩) (hp.monodromy_map g)
  map_id _ := Functor.Elements.hom_ext rfl
  map_comp f g :=
    Functor.Elements.hom_ext ((FundamentalGroupoid.map ⟨p, hp.continuous⟩).map_comp f g)

@[simp] theorem toMonodromyElements_comp : hp.toMonodromyElements ⋙
    Functor.Elements.π hp.monodromyFunctor = FundamentalGroupoid.map ⟨p, hp.continuous⟩ := by rfl

/-- **Monodromy reconstructs the total fundamental groupoid up to strict isomorphism.**
The comparison functor is bijective on objects and fully faithful. Thus it is an
isomorphism of categories with a strict inverse, not merely an equivalence after taking
isomorphism classes. It also applies to a disconnected covering or to empty fibers.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised online edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 3, §3, p. 23, for path lifting and translation, and §6, p. 27, for the orbit
construction of connected groupoid covers. The strict comparison for the monodromy of a
covering space is derived here. -/
theorem isIso_toMonodromyElements : hp.toMonodromyElements.IsIso where
  faithful := ⟨fun h => hp.injective_path_homotopic_map _ _ (congrArg Functor.Elements.Hom.hom h)⟩
  full := ⟨fun {a b} g => by
    let y : {q : Path.Homotopic.Quotient (p a.as) (p b.as) //
        hp.monodromy q ⟨a.as, rfl⟩ = ⟨b.as, rfl⟩} := ⟨g.hom, g.map_val⟩
    let e := hp.pathClassEquivMonodromy a.as b.as
    exact ⟨e.symm y, Functor.Elements.hom_ext (congrArg Subtype.val (e.apply_symm_apply y))⟩⟩
  bijective_obj := by
    constructor
    · intro a b h; exact FundamentalGroupoid.ext (congrArg (fun z => z.val.val) h)
    · intro v; cases v with
      | @mk b t =>
        obtain ⟨x⟩ := b; obtain ⟨e, he⟩ := t; change p e = x at he
        subst x; exact ⟨.mk e, rfl⟩

/-- **A covering space induces a covering on fundamental groupoids.**
At every point upstairs, projection induces bijections on the stars of outgoing and
incoming path classes. With a surjective covering map it is also surjective on objects.
Here a covering map may have empty fibers, so object-surjectivity is stated separately.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised online edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 3, §3, first proposition, p. 23, with connected groupoids and a surjective cover.
The separation of the star condition from surjectivity, for arbitrary covering spaces,
is derived here. -/
theorem fundamentalGroupoid_covering :
    (FundamentalGroupoid.map ⟨p, hp.continuous⟩).toPrefunctor.IsCovering ∧
    (Surjective (FundamentalGroupoid.map ⟨p, hp.continuous⟩).obj ↔ Surjective p) := by
  have := hp.isIso_toMonodromyElements
  constructor
  · rw [← hp.toMonodromyElements_comp, ← Functor.toPrefunctor_comp]
    exact Prefunctor.IsCovering.comp _ _ (CategoryTheory.GroupoidCover.isoStar _)
      (CategoryTheory.GroupoidCover.elements_covering _)
  · constructor
    · intro h x; obtain ⟨a, eq⟩ := h (.mk x); exact ⟨a.as, congrArg FundamentalGroupoid.as eq⟩
    · intro h x; obtain ⟨a, eq⟩ := h x.as; exact ⟨.mk a, FundamentalGroupoid.ext eq⟩

/-- **Monodromy detects liftability of diagrams of path classes.**
A functor from a groupoid reachable from its base object into the fundamental groupoid
of the base space lifts uniquely through a covering's fundamental groupoid at a chosen
sheet exactly when every projected vertex loop fixes that sheet by forward monodromy.
This is a lifting statement for functors, not an assertion of continuity for an arbitrary
function between the underlying spaces.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised online edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 3, §3, p. 23, and §5, p. 25, for fundamental groupoids of covers, translation
and the lifting theorem. The fixed-sheet form for arbitrary covering spaces is derived here. -/
theorem existsUnique_groupoidLift_iff {C : Type*} [Groupoid C] (F : C ⥤ FundamentalGroupoid X)
    (x : C) (a : p ⁻¹' {(F.obj x).as}) (reach : ∀ z : C, Nonempty (x ⟶ z)) :
    (∃! L : C ⥤ FundamentalGroupoid E, L.obj x = .mk a.val ∧
      L ⋙ FundamentalGroupoid.map ⟨p, hp.continuous⟩ = F) ↔
      ∀ l : x ⟶ x, hp.monodromy (F.map l) a = a := by
  let P := FundamentalGroupoid.map ⟨p, hp.continuous⟩
  let e := FundamentalGroupoid.mk a.val
  have h : P.obj e = F.obj x := FundamentalGroupoid.ext a.property
  rw [GroupoidCover.existsUnique_lift_iff P hp.fundamentalGroupoid_covering.1 F x e h reach]
  have rangeEq : (P.mapEnd e).range.map (eqToIso h).conj.toMonoidHom =
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ a.property).range :=
    (MonoidHom.range_comp ..).symm
  rw [rangeEq]; constructor
  · intro inc l
    exact (hp.mem_range_mapOfEq_iff_monodromy_eq a (F.mapEnd _ (.of l))).mp (inc ⟨_, rfl⟩)
  · rintro fixed _ ⟨v, rfl⟩; exact (hp.mem_range_mapOfEq_iff_monodromy_eq a _).mpr (fixed v.asHom)

end IsCoveringMap
