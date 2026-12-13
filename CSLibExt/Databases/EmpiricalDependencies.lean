/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FunctionalDependencies
public import CSLibExt.Databases.RelationalAlgebra
public import Mathlib.Data.Finset.Prod

/-!
# Dependencies of a finite relation and its uniform counts

The conditional product condition is represented by counts within each conditioning fiber.
For a nonempty fiber, dividing by the square of its size gives the conditional product
identity under the uniform law. For an empty fiber all four counts vanish. No distribution
object is constructed. The full exchange property allows overlapping attribute sets.
-/

@[expose] public section

namespace Cslib.Databases.EmpiricalDependencies

/-- In each joint cell of a finite fiber, the fiber size times the joint count equals the
product of the two marginal counts. This also holds vacuously on an empty fiber. -/
def ProductCounts {R B C : Type*} [DecidableEq B] [DecidableEq C]
    (s : Finset R) (y : R → B) (z : R → C) : Prop :=
  ∀ b c, s.card * (s.filter fun t => y t = b ∧ z t = c).card =
    (s.filter fun t => y t = b).card * (s.filter fun t => z t = c).card

private theorem card_filter_image {R P : Type*} [DecidableEq P] (s : Finset R)
    (f : R → P) (hf : Set.InjOn f (s : Set R)) (p : P → Prop) [DecidablePred p] :
    ((s.image f).filter p).card = (s.filter fun t => p (f t)).card := by
  rw [Finset.filter_image]
  apply Finset.card_image_of_injOn
  intro t ht u hu he
  exact hf (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp hu).1 he

private theorem counts_of_exchange {R B C : Type*} [DecidableEq B] [DecidableEq C]
    (s : Finset R) (y : R → B) (z : R → C)
    (hi : Set.InjOn (fun t => (y t, z t)) (s : Set R))
    (hex : ∀ t ∈ s, ∀ u ∈ s, ∃ w ∈ s, y w = y t ∧ z w = z u) :
    ProductCounts s y z := by
  let f : R → B × C := fun t => (y t, z t)
  have him : s.image f = s.image y ×ˢ s.image z := by
    ext a
    constructor
    · intro ha
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem y ht, Finset.mem_image_of_mem z ht⟩
    · intro ha
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp ha
      obtain ⟨t, ht, ht'⟩ := Finset.mem_image.mp h1
      obtain ⟨u, hu, hu'⟩ := Finset.mem_image.mp h2
      obtain ⟨w, hw, hw1, hw2⟩ := hex t ht u hu
      exact Finset.mem_image.mpr ⟨w, hw, Prod.ext (hw1.trans ht') (hw2.trans hu')⟩
  intro b c
  have hs : s.card = (s.image y).card * (s.image z).card := by
    calc
      s.card = (s.image f).card := (Finset.card_image_of_injOn hi).symm
      _ = _ := by rw [him, Finset.card_product]
  have hj : (s.filter fun t => y t = b ∧ z t = c).card =
      ((s.image y).filter (· = b)).card * ((s.image z).filter (· = c)).card := by
    calc
      _ = ((s.image f).filter fun a => a.1 = b ∧ a.2 = c).card :=
        (card_filter_image s f hi (fun a => a.1 = b ∧ a.2 = c)).symm
      _ = _ := by rw [him, Finset.filter_product (· = b) (· = c), Finset.card_product]
  have hy : (s.filter fun t => y t = b).card =
      ((s.image y).filter (· = b)).card * (s.image z).card := by
    calc
      _ = ((s.image f).filter fun a => a.1 = b).card :=
        (card_filter_image s f hi (fun a => a.1 = b)).symm
      _ = _ := by rw [him, Finset.filter_product_left (· = b), Finset.card_product]
  have hz : (s.filter fun t => z t = c).card =
      (s.image y).card * ((s.image z).filter (· = c)).card := by
    calc
      _ = ((s.image f).filter fun a => a.2 = c).card :=
        (card_filter_image s f hi (fun a => a.2 = c)).symm
      _ = _ := by rw [him, Finset.filter_product_right (· = c), Finset.card_product]
  rw [hs, hj, hy, hz]
  ac_rfl

private theorem exchange_of_counts {R B C : Type*} [DecidableEq B] [DecidableEq C]
    (s : Finset R) (y : R → B) (z : R → C) (h : ProductCounts s y z)
    {t u : R} (ht : t ∈ s) (hu : u ∈ s) : ∃ w ∈ s, y w = y t ∧ z w = z u := by
  have hl : 0 < (s.filter fun w => y w = y t).card :=
    Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
  have hr : 0 < (s.filter fun w => z w = z u).card :=
    Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
  have hp : 0 < (s.filter fun w => y w = y t ∧ z w = z u).card := by
    by_contra hn
    have he := h (y t) (z u)
    rw [Nat.eq_zero_of_not_pos hn, Nat.mul_zero] at he
    exact (ne_of_gt (Nat.mul_pos hl hr)) he.symm
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hp
  exact ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩

variable {A D : Type*} [DecidableEq A]

private theorem restrict_eq_iff (X : Finset A) (t u : Tuple A D) :
    t.restrict X = u.restrict X ↔ ∀ a ∈ X, t a = u a := by
  constructor
  · intro h a ha
    simpa only [Tuple.restrict_apply, ha, ↓reduceIte] using congrFun h a
  · intro h
    funext a
    by_cases ha : a ∈ X
    · simp only [Tuple.restrict_apply, ha, ↓reduceIte, h a ha]
    · simp only [Tuple.restrict_apply, ha, ↓reduceIte]

/-- The exchange property for the projections on `X ∪ Y` and `X ∪ Z`: rows agreeing on `X`
admit a row combining the two projections. The sets may overlap. This uses the same
row-exchange pattern as `MVD.holdsIn_iff_exchange`, but no equivalence with that library
predicate is proved here. -/
def FullExchange (r : Finset (Tuple A D)) (X Y Z : Finset A) : Prop :=
  ∀ t ∈ r, ∀ u ∈ r, (∀ a ∈ X, t a = u a) →
    ∃ w ∈ r, (∀ a ∈ X ∪ Y, w a = t a) ∧ ∀ a ∈ X ∪ Z, w a = u a

variable [Fintype A] [DecidableEq D]

/-- For every value on `X`, all `Y` projections of rows in its `X` fiber are equal. -/
def UniformFD (r : Finset (Tuple A D)) (X Y : Finset A) : Prop :=
  ∀ x y z : Tuple A D,
    y ∈ (r.filter fun t => t.restrict X = x).image (Tuple.restrict Y) →
    z ∈ (r.filter fun t => t.restrict X = x).image (Tuple.restrict Y) → y = z

/-- A functional dependency on a nonempty finite relation holds exactly when each left-side
fiber has at most one observed right-side value.
Compare Kenig and Suciu, *Integrity Constraints Revisited: From Exact to Approximate
Implication*, LMCS 18(1) (2022), Lemma 2.2, p. 5:5 (attributed there to Lee).
The statement in terms of projected fiber membership is derived here. -/
theorem fd_iff_uniformFD (r : Finset (Tuple A D)) (_hr : r.Nonempty) (X Y : Finset A) :
    (⟨X, Y⟩ : FD A).HoldsIn (r : Set (Tuple A D)) ↔ UniformFD r X Y := by
  constructor
  · intro h x y z hy hz
    obtain ⟨t, ht, hty⟩ := Finset.mem_image.mp hy
    obtain ⟨u, hu, huz⟩ := Finset.mem_image.mp hz
    obtain ⟨ht, htx⟩ := Finset.mem_filter.mp ht
    obtain ⟨hu, hux⟩ := Finset.mem_filter.mp hu
    have hX := (restrict_eq_iff X t u).mp (htx.trans hux.symm)
    have hY := (restrict_eq_iff Y t u).mpr (h t ht u hu hX)
    exact hty.symm.trans (hY.trans huz)
  · intro h t ht u hu hX
    have hXu := ((restrict_eq_iff X t u).mpr hX).symm
    apply (restrict_eq_iff Y t u).mp
    exact h (Tuple.restrict X t) (Tuple.restrict Y t) (Tuple.restrict Y u)
      (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, rfl⟩, rfl⟩)
      (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hXu⟩, rfl⟩)

/-- For a nonempty finite relation over `U` with `X ∪ Y ∪ Z = U`, full multivalued exchange
holds exactly when the following count identity holds for every choice of values on `X`,
`Y` and `Z`: the number of rows matching the `X` value times the number matching all three
values equals the number matching the `X` and `Y` values times the number matching the `X`
and `Z` values. The sets may overlap.
Compare Kenig and Suciu, *Integrity Constraints Revisited: From Exact to Approximate
Implication*, LMCS 18(1) (2022), Lemma 2.2, p. 5:5 (attributed there to Lee).
The uniform-distribution condition is stated as an equivalent count identity; this counting
form is derived here. Empty conditioning fibers satisfy the identity with zero counts. -/
theorem fullExchange_iff_uniformCounts (r : Finset (Tuple A D)) (_hne : r.Nonempty)
    (U X Y Z : Finset A) (hr : IsOver U r) (hcover : X ∪ Y ∪ Z = U) :
    FullExchange r X Y Z ↔ ∀ x : Tuple A D,
      ProductCounts (r.filter fun t => t.restrict X = x) (Tuple.restrict Y) (Tuple.restrict Z) := by
  constructor
  · intro hex x
    let s := r.filter fun t => t.restrict X = x
    apply counts_of_exchange s (Tuple.restrict Y) (Tuple.restrict Z)
    · intro t ht u hu he
      obtain ⟨ht, htx⟩ := Finset.mem_filter.mp ht
      obtain ⟨hu, hux⟩ := Finset.mem_filter.mp hu
      have hx := (restrict_eq_iff X t u).mp (htx.trans hux.symm)
      have hy := (restrict_eq_iff Y t u).mp (congrArg Prod.fst he)
      have hz := (restrict_eq_iff Z t u).mp (congrArg Prod.snd he)
      funext a
      by_cases ha : a ∈ U
      · rw [← hcover] at ha
        rcases Finset.mem_union.mp ha with hxy | haZ
        · rcases Finset.mem_union.mp hxy with haX | haY
          · exact hx a haX
          · exact hy a haY
        · exact hz a haZ
      · exact ((hr t ht).eq_none ha).trans ((hr u hu).eq_none ha).symm
    · intro t ht u hu
      obtain ⟨ht, htx⟩ := Finset.mem_filter.mp ht
      obtain ⟨hu, hux⟩ := Finset.mem_filter.mp hu
      have hx := (restrict_eq_iff X t u).mp (htx.trans hux.symm)
      obtain ⟨w, hw, hwy, hwz⟩ := hex t ht u hu hx
      have hwx := (restrict_eq_iff X w t).mpr (fun a ha => hwy a (Finset.mem_union_left Y ha))
      exact ⟨w, Finset.mem_filter.mpr ⟨hw, hwx.trans htx⟩,
        (restrict_eq_iff Y w t).mpr (fun a ha => hwy a (Finset.mem_union_right X ha)),
        (restrict_eq_iff Z w u).mpr (fun a ha => hwz a (Finset.mem_union_right X ha))⟩
  · intro hp t ht u hu hx
    let s := r.filter fun w => w.restrict X = t.restrict X
    have hts : t ∈ s := Finset.mem_filter.mpr ⟨ht, rfl⟩
    have hus : u ∈ s := Finset.mem_filter.mpr ⟨hu, ((restrict_eq_iff X t u).mpr hx).symm⟩
    obtain ⟨w, hw, hwy, hwz⟩ := exchange_of_counts s (Tuple.restrict Y) (Tuple.restrict Z)
      (hp (t.restrict X)) hts hus
    obtain ⟨hwr, hwx⟩ := Finset.mem_filter.mp hw
    have hx' := (restrict_eq_iff X w t).mp hwx
    refine ⟨w, hwr, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with haX | haY
      · exact hx' a haX
      · exact (restrict_eq_iff Y w t).mp hwy a haY
    · intro a ha
      rcases Finset.mem_union.mp ha with haX | haZ
      · exact (hx' a haX).trans (hx a haX)
      · exact (restrict_eq_iff Z w u).mp hwz a haZ

end Cslib.Databases.EmpiricalDependencies
