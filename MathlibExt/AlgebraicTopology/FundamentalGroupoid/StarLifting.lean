/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Quiver.Covering
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Groupoid.VertexGroup

/-!
# The pointed lifting theorem for covering groupoids

## References

* J. P. May, *A Concise Course in Algebraic Topology*,
  [author's revised online edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
  Chapter 3, §§3 and 5, pp. 23 and 25–26.
-/

public noncomputable section

open CategoryTheory Function

namespace CategoryTheory.GroupoidCover

variable {C E B : Type*} [Groupoid C] [Groupoid E] [Groupoid B]

private lemma faithful {P : E ⥤ B} (hP : P.toPrefunctor.IsCovering) {e d : E} :
    Injective (P.map (X := e) (Y := d)) := Prefunctor.IsCovering.map_injective P.toPrefunctor hP

-- Equality of tagged arrows with a fixed source, including the changing target.
private lemma star_eq {a b d : B} {f : a ⟶ b} {g : a ⟶ d} (e : b = d)
    (h : f ≫ eqToHom e = g) : Quiver.Star.mk f = Quiver.Star.mk g := by
  subst d; simp_all

private lemma star_read {a b d : B} {f : a ⟶ b} {g : a ⟶ d}
    (h : Quiver.Star.mk f = Quiver.Star.mk g) (e : b = d) : f ≫ eqToHom e = g := by
  subst d; simpa using h

private lemma buildLift (P : E ⥤ B) (hP : P.toPrefunctor.IsCovering) (F : C ⥤ B)
    (obj : C → E) (h : ∀ x, P.obj (obj x) = F.obj x)
    (ex : ∀ {x y} (f : x ⟶ y), ∃ u : obj x ⟶ obj y,
      P.map u = eqToHom (h x) ≫ F.map f ≫ eqToHom (h y).symm) :
    ∃ L : C ⥤ E, (∀ x, L.obj x = obj x) ∧ L ⋙ P = F := by
  let L : C ⥤ E :=
    { obj := obj
      map f := (ex f).choose
      map_id x := faithful hP (by simpa using (ex (𝟙 x)).choose_spec)
      map_comp f g := faithful hP (by
        rw [P.map_comp, (ex (f ≫ g)).choose_spec, (ex f).choose_spec, (ex g).choose_spec]; simp) }
  exact ⟨L, fun _ => rfl, Functor.ext h (fun _ _ f => (ex f).choose_spec)⟩

private lemma exists_lift (P : E ⥤ B) (hP : P.toPrefunctor.IsCovering) (F : C ⥤ B)
    (x : C) (e : E) (h : P.obj e = F.obj x) (reach : ∀ z : C, Nonempty (x ⟶ z))
    (loops : ∀ l : x ⟶ x, ∃ k : e ⟶ e, P.map k ≫ eqToHom h = eqToHom h ≫ F.map l) :
    ∃ L : C ⥤ E, L.obj x = e ∧ L ⋙ P = F := by
  let s (z) := (reach z).some
  let target (z) : Quiver.Star (P.obj e) := ⟨F.obj z, eqToHom h ≫ F.map (s z)⟩
  let W (z) := ((hP.star_bijective e).surjective (target z)).choose
  have spec (z) : P.toPrefunctor.star e (W z) = target z :=
    ((hP.star_bijective e).surjective (target z)).choose_spec
  have obj (z) : P.obj (W z).1 = F.obj z := congrArg Sigma.fst (spec z)
  have readback (z) : P.map (W z).2 ≫ eqToHom (obj z) = eqToHom h ≫ F.map (s z) :=
    star_read (spec z) (obj z)
  have project (z) : P.map (W z).2 = eqToHom h ≫ F.map (s z) ≫ eqToHom (obj z).symm := by
    rw [← Category.assoc, ← readback]; simp
  obtain ⟨L, o, comm⟩ := buildLift P hP F (fun z => (W z).1) obj (fun {i j} f => by
    obtain ⟨k, hk⟩ := loops ((s i ≫ f) ≫ inv (s j))
    have kmap : P.map k = eqToHom h ≫ F.map ((s i ≫ f) ≫ inv (s j)) ≫ eqToHom h.symm := by
      rw [← Category.assoc, ← hk]; simp
    refine ⟨inv (W i).2 ≫ k ≫ (W j).2, ?_⟩
    simp [project, kmap])
  obtain ⟨k, hk⟩ := loops (s x)
  have eq : Quiver.Star.mk k = W x := (hP.star_bijective e).injective
    ((star_eq h hk).trans (spec x).symm)
  exact ⟨L, (o x).trans (congrArg Sigma.fst eq).symm, comm⟩

/-- **Functors over a groupoid covering are determined by one object.**
Two functors from a groupoid reachable from one marked object into a covering groupoid
are equal if they agree at the mark and have equal composites with the projection.
Equality here includes the arrow maps, not just the objects.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised online edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 3, §5, pp. 25–26, uniqueness of lifts and of maps between connected covers.
The version needing only reachability in the source is derived here. -/
theorem eq_of_agree (P : E ⥤ B) (hP : P.toPrefunctor.IsCovering)
    {L M : C ⥤ E} (comm : L ⋙ P = M ⋙ P) (x : C) (hx : L.obj x = M.obj x)
    (reach : ∀ z : C, Nonempty (x ⟶ z)) : L = M := by
  have obj (z) : L.obj z = M.obj z := by
    let f := (reach z).some
    have e : Quiver.Star.mk (L.map f) = Quiver.Star.mk (eqToHom hx ≫ M.map f) := by
      apply (hP.star_bijective _).injective
      apply star_eq (Functor.congr_obj comm z)
      change P.map (L.map f) ≫ _ = P.map (eqToHom hx ≫ M.map f)
      rw [P.map_comp, eqToHom_map]
      have w := Functor.congr_hom comm f
      change P.map (L.map f) = _ at w
      rw [w]; simp
    exact congrArg Sigma.fst e
  refine Functor.ext obj ?_; intro i j f; apply faithful hP
  simpa [eqToHom_map] using Functor.congr_hom comm f

/-- **Pointed lifting of a functor through a covering of groupoids.**
Choose an object in the source and an object upstairs over its image. If every source
object is reachable from the chosen one, there is a unique functor lifting the given
functor with that value precisely when every vertex loop at the marked object maps to
the image of the upstairs vertex group. The triangle is an equality of functors.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised online edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 3, §5, fundamental lifting theorem, p. 25, for small connected groupoids.
The version with a source reachable from the mark, possibly disconnected total and base
groupoids and no object-surjectivity, is derived here. -/
theorem existsUnique_lift_iff (P : E ⥤ B) (hP : P.toPrefunctor.IsCovering) (F : C ⥤ B)
    (x : C) (e : E) (h : P.obj e = F.obj x) (reach : ∀ z : C, Nonempty (x ⟶ z)) :
    (∃! L : C ⥤ E, L.obj x = e ∧ L ⋙ P = F) ↔
      (F.mapEnd x).range ≤ (P.mapEnd e).range.map (eqToIso h).conj.toMonoidHom := by
  constructor
  · rintro ⟨L, ⟨o, comm⟩, _⟩ _ ⟨u, rfl⟩
    let k : e ⟶ e := eqToHom o.symm ≫ L.map u.asHom ≫ eqToHom o
    refine ⟨P.mapEnd e (.of k), ⟨.of k, rfl⟩, End.ext ?_⟩
    have w := Functor.congr_hom comm u.asHom
    change P.map (L.map u.asHom) = _ at w
    change eqToHom h.symm ≫ P.map k ≫ eqToHom h = F.map u.asHom
    simp [k, w, eqToHom_map]
  · intro inc
    obtain ⟨L, o, comm⟩ := exists_lift P hP F x e h reach (fun l => by
      obtain ⟨_, ⟨v, rfl⟩, hv⟩ := inc (show F.mapEnd x (.of l) ∈ (F.mapEnd x).range from ⟨_, rfl⟩)
      refine ⟨v.asHom, ?_⟩; have a := congrArg End.asHom hv
      change eqToHom h.symm ≫ P.map v.asHom ≫ eqToHom h = F.map l at a
      rw [← a]; simp)
    exact ⟨L, ⟨o, comm⟩, fun M hm => eq_of_agree P hP (hm.2.trans comm.symm) x
      (hm.1.trans o.symm) reach⟩

/-- **Evaluation at one object parametrizes all strict lifts of a groupoid functor.**
For a source reachable from its base object, strict lifts over the base correspond to
precisely the objects in the starting fiber whose vertex-group image contains the image
of the source vertex group. The bijection sends a functor to its actual value there.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised online edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 3, §5, fundamental lifting theorem, p. 25. The bijection collecting the possible
starting values and allowing disconnected total or base groupoids is derived here. -/
def liftEquiv (P : E ⥤ B) (hP : P.toPrefunctor.IsCovering) (F : C ⥤ B)
    (x : C) (reach : ∀ z : C, Nonempty (x ⟶ z)) :
    {L : C ⥤ E // L ⋙ P = F} ≃
      {e : {a : E // P.obj a = F.obj x} //
        (F.mapEnd x).range ≤ (P.mapEnd e.val).range.map (eqToIso e.property).conj.toMonoidHom} := by
  let atBase (L : {L : C ⥤ E // L ⋙ P = F}) : {a : E // P.obj a = F.obj x} :=
    ⟨L.val.obj x, Functor.congr_obj L.property x⟩
  have ok (L) := (existsUnique_lift_iff P hP F x (atBase L).val (atBase L).property reach).mp
    ⟨L.val, ⟨rfl, L.property⟩, fun M hm =>
      eq_of_agree P hP (hm.2.trans L.property.symm) x hm.1 reach⟩
  refine Equiv.ofBijective (fun L => ⟨atBase L, ok L⟩) ⟨?_, ?_⟩
  · intro L M eq; apply Subtype.ext
    apply eq_of_agree P hP (L.property.trans M.property.symm) x _ reach
    exact congrArg (fun e => e.val.val) eq
  · rintro ⟨⟨a, eq⟩, inc⟩
    obtain ⟨L, ⟨o, comm⟩, _⟩ := (existsUnique_lift_iff P hP F x a eq reach).mpr inc
    exact ⟨⟨L, comm⟩, Subtype.ext (Subtype.ext o)⟩

@[simp] lemma liftEquiv_apply (P : E ⥤ B) (hP) (F : C ⥤ B) (x : C) (reach)
    (L : {L : C ⥤ E // L ⋙ P = F}) : (liftEquiv P hP F x reach L).val.val = L.val.obj x := by
  rfl

end CategoryTheory.GroupoidCover
