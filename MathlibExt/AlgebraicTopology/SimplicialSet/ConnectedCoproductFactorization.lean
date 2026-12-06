/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.PiZeroCoproducts
public import Mathlib.CategoryTheory.Extensive
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.Data.Set.Disjoint

/-!
# Maps out of a connected simplicial set into a binary coproduct

If `K` is a connected simplicial set and `c : BinaryCofan A B` is a colimit cofan, every map
`f : K ⟶ c.pt` factors uniquely through `c.inl` or through `c.inr`. Nothing is assumed about the
connectedness of `A` or `B`.

Simplicial sets form a finitary extensive category, so the pullback of `c` along `f` is again a
binary coproduct, with legs `pullback.fst f c.inl` and `pullback.fst f c.inr` into `K`. The
connected-components functor preserves this coproduct, so the single connected component of `K`
lies in the range of exactly one leg; the other pulled-back summand then has no vertex, hence no
simplex in any degree, and the remaining leg is bijective in every degree, hence an isomorphism.
The factorization is `inv (pullback.fst f c.inl) ≫ pullback.snd f c.inl` (or its `c.inr`
analogue), and it is unique because coproduct legs in an extensive category are monomorphisms.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite Simplicial

namespace SSet

instance finitaryExtensive : FinitaryExtensive SSet.{u} :=
  inferInstanceAs (FinitaryExtensive (SimplexCategoryᵒᵖ ⥤ Type u))

/-- A simplicial set with no vertex has no simplex in any degree. -/
lemma isEmpty_obj_of_isEmpty_zero (X : SSet.{u}) [IsEmpty (X _⦋0⦌)] (m : SimplexCategoryᵒᵖ) :
    IsEmpty (X.obj m) :=
  ⟨fun s ↦ IsEmpty.false (X.map (⦋0⦌.const m.unop 0).op s)⟩

variable {K A B : SSet.{u}} {c : BinaryCofan A B} (hc : IsColimit c) (f : K ⟶ c.pt)

/-- The pullback of `c` along `f`, with its two legs into `K`. -/
noncomputable abbrev pullbackCofan : BinaryCofan (pullback f c.inl) (pullback f c.inr) :=
  BinaryCofan.mk (pullback.fst f c.inl) (pullback.fst f c.inr)

/-- By extensivity, the pullback of a coproduct cofan is a coproduct cofan. -/
noncomputable def pullbackCofanIsColimit : IsColimit (pullbackCofan f) :=
  (((BinaryCofan.isVanKampen_iff c).1 (FinitaryExtensive.vanKampen c hc)
    (pullbackCofan f) (pullback.snd f c.inl) (pullback.snd f c.inr) f
    pullback.condition.symm pullback.condition.symm).2
    ⟨IsPullback.of_hasPullback f c.inl, IsPullback.of_hasPullback f c.inr⟩).some

include hc in
/-- On connected components, the two pulled-back legs have complementary ranges. -/
lemma isCompl_range_mapπ₀_pullbackCofan :
    IsCompl (Set.range (mapπ₀ (pullback.fst f c.inl)))
      (Set.range (mapπ₀ (pullback.fst f c.inr))) :=
  ((Types.binaryCofan_isColimit_iff _).1
    ⟨(isColimitMapCoconeBinaryCofanEquiv π₀Functor.{u} _ _)
      (isColimitOfPreserves π₀Functor.{u} (pullbackCofanIsColimit hc f))⟩).2.2

include hc in
/-- In each degree, the two pulled-back legs are injective with complementary ranges. -/
lemma pullbackCofan_app_isColimit (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((pullback.fst f c.inl).app m) ∧
      Function.Injective ((pullback.fst f c.inr).app m) ∧
        IsCompl (Set.range ((pullback.fst f c.inl).app m))
          (Set.range ((pullback.fst f c.inr).app m)) :=
  (Types.binaryCofan_isColimit_iff _).1
    ⟨(isColimitMapCoconeBinaryCofanEquiv
        ((CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj m) _ _)
      (isColimitOfPreserves ((CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj m)
        (pullbackCofanIsColimit hc f))⟩

include hc in
/-- If the second pulled-back summand has no vertex, the first pulled-back leg is an iso. -/
lemma isIso_pullback_fst_inl [IsEmpty ((pullback f c.inr) _⦋0⦌)] :
    IsIso (pullback.fst f c.inl) := by
  have (m : SimplexCategoryᵒᵖ) : IsIso ((pullback.fst f c.inl).app m) := by
    have hm := pullbackCofan_app_isColimit hc f m
    rw [isIso_iff_bijective]
    refine ⟨hm.1, fun s ↦ ?_⟩
    have hs : s ∈ Set.range ((pullback.fst f c.inl).app m) ∪
        Set.range ((pullback.fst f c.inr).app m) := by
      rw [hm.2.2.sup_eq_top]
      exact Set.mem_univ s
    rcases hs with h | ⟨t, _⟩
    · exact h
    · exact ((isEmpty_obj_of_isEmpty_zero (pullback f c.inr) m).false t).elim
  exact NatIso.isIso_of_isIso_app _

include hc in
/-- If the first pulled-back summand has no vertex, the second pulled-back leg is an iso. -/
lemma isIso_pullback_fst_inr [IsEmpty ((pullback f c.inl) _⦋0⦌)] :
    IsIso (pullback.fst f c.inr) := by
  have (m : SimplexCategoryᵒᵖ) : IsIso ((pullback.fst f c.inr).app m) := by
    have hm := pullbackCofan_app_isColimit hc f m
    rw [isIso_iff_bijective]
    refine ⟨hm.2.1, fun s ↦ ?_⟩
    have hs : s ∈ Set.range ((pullback.fst f c.inl).app m) ∪
        Set.range ((pullback.fst f c.inr).app m) := by
      rw [hm.2.2.sup_eq_top]
      exact Set.mem_univ s
    rcases hs with ⟨t, _⟩ | h
    · exact ((isEmpty_obj_of_isEmpty_zero (pullback f c.inl) m).false t).elim
    · exact h
  exact NatIso.isIso_of_isIso_app _

include hc in
/-- A map from a connected simplicial set into a binary coproduct factors through one of the two
legs `c.inl`, `c.inr`. -/
theorem exists_factor_of_isConnected [K.IsConnected] :
    (∃ g : K ⟶ A, g ≫ c.inl = f) ∨ ∃ g : K ⟶ B, g ≫ c.inr = f := by
  obtain ⟨k⟩ := (inferInstance : K.Nonempty)
  have hcompl := isCompl_range_mapπ₀_pullbackCofan hc f
  have hk : π₀.mk k ∈ Set.range (mapπ₀ (pullback.fst f c.inl)) ∪
      Set.range (mapπ₀ (pullback.fst f c.inr)) := by
    rw [hcompl.sup_eq_top]
    exact Set.mem_univ _
  rcases hk with ⟨a, -⟩ | ⟨b, -⟩
  · have : IsEmpty ((pullback f c.inr) _⦋0⦌) := ⟨fun y ↦
      hcompl.disjoint.ne_of_mem ⟨a, rfl⟩ ⟨π₀.mk y, rfl⟩ (Subsingleton.elim _ _)⟩
    have := isIso_pullback_fst_inl hc f
    exact Or.inl ⟨inv (pullback.fst f c.inl) ≫ pullback.snd f c.inl, by
      rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩
  · have : IsEmpty ((pullback f c.inl) _⦋0⦌) := ⟨fun x ↦
      hcompl.disjoint.ne_of_mem ⟨π₀.mk x, rfl⟩ ⟨b, rfl⟩ (Subsingleton.elim _ _)⟩
    have := isIso_pullback_fst_inr hc f
    exact Or.inr ⟨inv (pullback.fst f c.inr) ≫ pullback.snd f c.inr, by
      rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

include hc in
/-- A map from a connected simplicial set into a binary coproduct factors uniquely through one of
the two legs `c.inl`, `c.inr`. -/
theorem existsUnique_factor_of_isConnected [K.IsConnected] :
    (∃! g : K ⟶ A, g ≫ c.inl = f) ∨ ∃! g : K ⟶ B, g ≫ c.inr = f := by
  have := FinitaryExtensive.mono_inl_of_isColimit hc
  have := FinitaryExtensive.mono_inr_of_isColimit hc
  rcases exists_factor_of_isConnected hc f with ⟨g, hg⟩ | ⟨g, hg⟩
  · exact Or.inl ⟨g, hg, fun g' hg' ↦ (cancel_mono c.inl).1 (hg'.trans hg.symm)⟩
  · exact Or.inr ⟨g, hg, fun g' hg' ↦ (cancel_mono c.inr).1 (hg'.trans hg.symm)⟩

end SSet
