/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.SeparatedMappingSpace
import Mathlib.Tactic.NormNum

/-! # Lifts, marked points, and maps of spaces with indistinguishable copies. -/

open ContinuousMap SeparationQuotient Topology Function Set
open scoped unitInterval

noncomputable section
namespace KolmogorovTest

-- An infinite non-T₀ space when the base is the real line: opens see the coordinate
-- but never the color. This is not the product with the discrete two-point space.
private structure Colored (B : Type*) where
  coord : B
  color : Bool

private instance coloredTopology {B : Type*} [TopologicalSpace B] : TopologicalSpace (Colored B) :=
  TopologicalSpace.induced Colored.coord inferInstance

private def forget (B : Type*) [TopologicalSpace B] : C(Colored B, B) :=
  ⟨Colored.coord, (show IsInducing (Colored.coord : Colored B → B) from ⟨rfl⟩).continuous⟩

private lemma inducing (B : Type*) [TopologicalSpace B] : IsInducing (forget B) := ⟨rfl⟩
private lemma onto (B : Type*) [TopologicalSpace B] : Surjective (forget B) :=
  fun x => ⟨⟨x, false⟩, rfl⟩

private def tagged {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] (f : C(X, B))
    (color : X → Bool) : C(X, Colored B) :=
  ⟨fun x => ⟨f x, color x⟩, (inducing B).continuous_iff.mpr f.continuous⟩

private lemma same_class {B : Type*} [TopologicalSpace B] [T0Space B] (p q : Colored B) :
    mk p = mk q ↔ p.coord = q.coord := by
  rw [mk_eq_mk, ← (inducing B).inseparable_iff, inseparable_iff_eq]; rfl

-- A jump in color at zero does not affect continuity, nor the quotient of the
-- compact-open mapping space. It matters exactly when zero is one of the marks.
private def solid := tagged (ContinuousMap.id ℝ) (fun _ => false)
private def shifted := tagged (ContinuousMap.id ℝ) (fun x => decide (x = 0))

example : solid ≠ shifted ∧ SeparationQuotient.mk solid = SeparationQuotient.mk shifted ∧
    descendMap solid = descendMap shifted ∧
    ∀ A : Set ℝ, solid.HomotopicRel shifted A ↔ 0 ∉ A := by
  have different : solid 0 ≠ shifted 0 := by
    intro eq; have he := congrArg Colored.color eq; simp [solid, shifted, tagged] at he
  have maps : SeparationQuotient.mk solid = SeparationQuotient.mk shifted :=
    mk_eq_mk.mpr <| ContinuousMap.inseparable_coe.mp <|
      inseparable_pi.mpr fun x => mk_eq_mk.mp ((same_class _ _).mpr rfl)
  have reflected := congrArg (mappingHomeomorph ℝ (Colored ℝ)) maps
  rw [mappingHomeomorph_mk, mappingHomeomorph_mk] at reflected
  refine ⟨fun e => different (DFunLike.congr_fun e 0), maps, reflected, fun A => ?_⟩
  rw [homotopicRel_iff_descend]; constructor
  · rintro ⟨eq, _⟩ h; exact different (eq h)
  · intro hz; refine ⟨?_, ?_⟩
    · intro x hx; have ne : x ≠ 0 := fun he => hz (he ▸ hx)
      simp [solid, shifted, tagged, ne]
    · rw [reflected]; exact HomotopicRel.refl _

-- The quotient homotopy crosses the origin. Prescribe both endpoints upstairs,
-- including the different color at the second endpoint for every nonzero input.
private def opposite : C(ℝ, Colored ℝ) := tagged ⟨Neg.neg, continuous_neg⟩ (fun x => decide (x ≠ 0))

private def crossing : ((forget ℝ).comp solid).HomotopyRel ((forget ℝ).comp opposite) {0} := by
  let k : C(I × ℝ, ℝ) := ⟨fun z => (1 - 2 * (z.1 : ℝ)) * z.2, by fun_prop⟩
  refine ⟨⟨k, ?_, ?_⟩, ?_⟩
  · intro x; change (1 - 2 * (0 : ℝ)) * x = x; ring
  · intro x; change (1 - 2 * (1 : ℝ)) * x = -x; ring
  · rintro t x (rfl : x = 0); change (1 - 2 * (t : ℝ)) * 0 = 0; ring

example : ∃ H : solid.HomotopyRel opposite {0},
    (∀ t x, (H (t, x)).coord = (1 - 2 * (t : ℝ)) * x) ∧
      (H (0, 4)).color = false ∧ (H (1, 4)).color = true ∧
      ∀ t, H (t, 0) = ⟨0, false⟩ := by
  have agree : EqOn solid opposite {0} := by
    rintro x (rfl : x = 0); simp [solid, opposite, tagged]
  obtain ⟨H, over⟩ := (inducing ℝ).exists_lift_homotopyRel (onto ℝ) agree crossing
  refine ⟨H, over, ?_, ?_, fun t => H.eq_fst t rfl⟩
  · rw [H.apply_zero]; rfl
  · rw [H.apply_one]; change decide ((4 : ℝ) ≠ 0) = true; norm_num

-- The separated mapping space does not identify all homotopic maps. The two
-- endpoints of the crossing homotopy are still distinguished at the class of 4.
example : solid.Homotopic opposite ∧
    mappingHomeomorph ℝ (Colored ℝ) (SeparationQuotient.mk solid) (mk 4) ≠
      mappingHomeomorph ℝ (Colored ℝ) (SeparationQuotient.mk opposite) (mk 4) := by
  constructor
  · apply HomotopicRel.homotopic (S := ({0} : Set ℝ))
    apply ((inducing ℝ).homotopicRel_iff_comp (onto ℝ) solid opposite _).mpr
    refine ⟨?_, ⟨crossing⟩⟩; rintro x (rfl : x = 0); simp [solid, opposite, tagged]
  · rw [mappingHomeomorph_mk, mappingHomeomorph_mk, descendMap_mk, descendMap_mk]
    intro eq; have h := (same_class _ _).mp eq; change (4 : ℝ) = -4 at h; norm_num at h

-- Colors can be prescribed independently on every point of an arbitrary set, even
-- a dense nonclosed one. There is no continuity condition on the color assignment.
example (A : Set ℝ) (paint : A → Bool) :
    ∃ s : C(ℝ, Colored ℝ), (∀ x, (s x).coord = x) ∧ ∀ a, (s a.val).color = paint a := by
  obtain ⟨s, eq, prescribed⟩ := (inducing ℝ).exists_lift_extending (onto ℝ) (.id ℝ) A
    (fun a => ⟨a.val, paint a⟩) (fun _ => rfl)
  exact ⟨s, DFunLike.congr_fun eq, fun a => congrArg Colored.color (prescribed a)⟩

-- Choosing two colors over one point cannot be required of a single section,
-- even in the indiscrete two-point case. Swapping colors induces the identity
-- on the quotient, although it fixes no representative.
private abbrev Twins := Colored Unit
private def swap : C(Twins, Twins) := tagged (forget Unit) (fun p => !p.color)

example : descendMap swap = ContinuousMap.id _ ∧
    ¬ ∃ s : C(SeparationQuotient Twins, Twins), RightInverse s mk ∧ ∀ z, swap (s z) = s z := by
  constructor
  · ext a; obtain ⟨p, rfl⟩ := surjective_mk a; rw [descendMap_mk]; exact (same_class _ _).mpr rfl
  · rintro ⟨s, _, hf⟩
    have h := congrArg Colored.color (hf (mk ⟨(), false⟩)); change (!_) = _ at h
    cases e : (s (mk ⟨(), false⟩)).color <;> simp [e] at h

example : ¬ T0Space Twins := by
  intro h; have := (same_class (⟨(), true⟩ : Twins) ⟨(), false⟩).mpr rfl
  have he := (mk_eq_mk.mp this).eq; cases he

example : (∃ s : C(SeparationQuotient Twins, Twins), RightInverse s mk ∧
    ∀ x ∈ ({⟨(), true⟩} : Set Twins), s (mk x) = x) ∧
    ¬ ∃ s : C(SeparationQuotient Twins, Twins), RightInverse s mk ∧ ∀ x ∈ (univ : Set Twins),
      s (mk x) = x := by
  refine ⟨(exists_section_fixing_iff _).mpr inferInstance, ?_⟩
  rintro ⟨s, _, hs⟩
  let a : Twins := ⟨(), true⟩; let b : Twins := ⟨(), false⟩
  have impossible := (hs a (mem_univ _)).symm.trans
    ((congrArg s ((same_class a b).mpr rfl)).trans (hs b (mem_univ _)))
  exact Bool.noConfusion (show true = false from congrArg Colored.color impossible)

-- The square for mapping spaces respects the order of pre- and postcomposition.
-- Start with a genuine quotient-space map, not a named representative of its class:
-- the inverse homeomorphism followed by the forward one must still evaluate correctly.
example : let f := descendMap shifted
    let c := (mappingHomeomorph ℝ (Colored ℝ)).symm f
    let pre : C(ℝ, ℝ) := ⟨fun x => x + 3, by fun_prop⟩
    let post := tagged (⟨fun z : Colored ℝ => 2 * z.coord - 1,
      continuous_const.mul (forget ℝ).continuous |>.sub continuous_const⟩ : C(Colored ℝ, ℝ))
      (fun z => !z.color)
    let both : C(C(ℝ, Colored ℝ), C(ℝ, Colored ℝ)) := ⟨fun h => post.comp (h.comp pre),
      (continuous_postcomp _).comp (continuous_precomp _)⟩
    mappingHomeomorph ℝ (Colored ℝ) (descendMap both c) (mk 4) = mk (⟨13, false⟩ : Colored ℝ) := by
  intro f c pre post both
  have eq := mappingHomeomorph_natural pre post c
  change mappingHomeomorph ℝ (Colored ℝ) (descendMap both c) = _ at eq
  rw [eq]; simp only [c, Homeomorph.apply_symm_apply, f, ContinuousMap.comp_apply, descendMap_mk]
  apply (same_class _ _).mpr; change 2 * ((4 : ℝ) + 3) - 1 = 13; norm_num

-- Mark *both* colors over zero. No representative section contains this marked fiber.
-- Nevertheless the class maps of the identity and reflection have a marked homotopy.
example : let X := Colored ℝ
    let A : Set X := {z | z.coord = 0}
    let reflection : C(X, X) := tagged ⟨fun z => -z.coord, (forget ℝ).continuous.neg⟩ Colored.color
    (¬ ∃ s : C(SeparationQuotient X, X), RightInverse s mk ∧ ∀ x ∈ A, s (mk x) = x) ∧
      (descendMap (ContinuousMap.id X)).HomotopicRel (descendMap reflection) (mk '' A) := by
  intro X A reflection; constructor
  · rintro ⟨s, _, fixed⟩
    let a : X := ⟨0, true⟩; let b : X := ⟨0, false⟩
    have eq := (fixed a rfl).symm.trans
      ((congrArg s ((same_class a b).mpr rfl)).trans (fixed b rfl))
    exact Bool.noConfusion (show true = false from congrArg Colored.color eq)
  · let k : C(I × X, ℝ) := ⟨fun z => (1 - 2 * (z.1 : ℝ)) * z.2.coord,
      (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul
        ((forget ℝ).continuous.comp continuous_snd)⟩
    let H := tagged k (fun z => z.2.color)
    have hom : (ContinuousMap.id X).HomotopicRel reflection A := by
      refine ⟨⟨⟨H, ?_, ?_⟩, ?_⟩⟩
      · rintro ⟨r, c⟩; simp [H, k, tagged]
      · rintro ⟨r, c⟩
        change (Colored.mk ((1 - 2 * (1 : ℝ)) * r) c) = Colored.mk (-r) c
        congr 1; ring
      · rintro t ⟨r, c⟩ (rfl : r = 0); simp [H, k, tagged]
    exact ((homotopicRel_iff_descend _ _ _).mp hom).2

-- There is no nonempty hypothesis in either direction of the equivalence.
example : ∃ e : Empty ≃ₕ SeparationQuotient Empty, ∀ x, e x = mk x :=
  (homotopy_reflection (ContinuousMap.id Empty)).1

end KolmogorovTest
