/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.CappedTelescope.Comparison

/-!
# Finite prefixes exhaust the simplicial cap without identifying their simplices
-/

public noncomputable section
open CategoryTheory Limits Opposite
namespace CappedTelescope

variable {S : TopCat.{0}} (f : S ⟶ S)

private lemma injective_change {A B : TopCat} (u : S ⟶ A) (v : S ⟶ B) (h : A ⟶ B)
    (w : u ≫ h = v) (inj : Function.Injective h) : Function.Injective (changeTarget u v h w) := by
  intro x y e
  have : Nonempty A := ⟨back u x⟩
  let k := Function.invFun h
  have hk : Function.LeftInverse k h := Function.leftInverse_invFun inj
  let read : cyl v → cyl u := Quot.lift (Sum.elim (MappingCylinder.cylinder u.hom)
    (fun b => right u (k b))) (by
      rintro _ _ ⟨s, rfl, rfl⟩; change MappingCylinder.cylinder u.hom (s, 1) = right u (k (v s))
      rw [MappingCylinder.cylinder_one, ← ConcreteCategory.congr_hom w s]; exact congrArg (right u)
        (hk (u s)).symm)
  have lhs : Function.LeftInverse read (changeTarget u v h w) := by
    rintro ⟨s | a⟩
    · rfl
    · exact congrArg (right u) (hk a)
  exact lhs.injective e

lemma mono_extend (i : ℕ) : Mono (extend f i).right := by
  induction i with
  | zero => exact inferInstanceAs (Mono (finite f 1).hom)
  | succ i ih =>
    apply (TopCat.mono_iff_injective _).mpr
    exact injective_change (bond f i) (bond f (i + 1)) (extend f i).right
      (by simp [bond, Category.assoc, Under.w]) ((TopCat.mono_iff_injective _).mp ih)

private lemma mono_next (i : ℕ) : Mono (next f i) := by
  let h := TopCat.toSSet.map (extend f i).right
  have := mono_extend f i
  have : Mono h := TopCat.toSSet.map_mono _
  have outer : IsPushout ((pair f i).hom ≫ h) (TopCat.toSSet.map S.coneBase) (inner f (i + 1))
      (disk f i ≫ next f i) := by
    change IsPushout (TopCat.toSSet.map _ ≫ TopCat.toSSet.map _) _ _ _
    erw [← Functor.map_comp, Under.w, disk_next]; exact IsPushout.of_hasPushout _ _
  have sq := outer.of_left (show h ≫ inner f (i + 1) = inner f i ≫ next f i from
    (pushout.inl_desc ..).symm) (IsPushout.of_hasPushout _ _)
  apply (NatTrans.mono_iff_mono_app _).mpr; intro j
  have hm := (NatTrans.mono_iff_mono_app h).mp ‹Mono h› j
  exact @Types.pushoutCocone_inr_mono_of_isColimit _ _ _ _ _ _
    ((SSet.evaluation.obj j).map_isPushout sq).isColimit hm

private lemma mono_map {i k : ℕ} (u : i ⟶ k) : Mono ((tower f).map u) := by
  have le := leOfHom u
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  induction d with
  | zero => have h : u = 𝟙 i := Subsingleton.elim _ _; rw [h, (tower f).map_id]; infer_instance
  | succ d ih =>
    let a := homOfLE (Nat.le_add_right i d)
    let b := homOfLE (Nat.le_succ (i + d))
    have : Mono ((tower f).map a) := ih a (leOfHom a)
    have eq : u = a ≫ b := Subsingleton.elim _ _
    rw [eq, Functor.map_comp, Functor.ofSequence_map_homOfLE_succ]
    exact @mono_comp _ _ _ _ _ _ ‹Mono ((tower f).map a)› _ (mono_next f (i + d))

/-- **Every simplex in the capped telescope lies in an embedded finite stage.** At any
simplex degree, each finite capped prefix injects into the sequential simplicial colimit,
and every simplex of that colimit is the image of a simplex from some finite prefix. This
does not require the bonding self-map of the original space to be injective.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Example 3F.4, printed p. 312, for the union of capped sphere
stages. The simplexwise exhaustion for a general self-map is derived here. -/
theorem simplex_exhaustion (j : SimplexCategoryᵒᵖ) :
    (∀ i, Function.Injective ((leg f i).app j)) ∧
    ∀ x : (model f).obj j, ∃ i y, (leg f i).app j y = x := by
  let E := SSet.evaluation.obj j
  let c := E.mapCocone (colimit.cocone (tower f))
  let hc : IsColimit c := isColimitOfPreserves E (colimit.isColimit (tower f))
  constructor
  · intro i x y he
    obtain ⟨k, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc x y).mp he
    have := mono_map f u; exact ((CategoryTheory.mono_iff_injective _).mp
      (inferInstanceAs (Mono (E.map ((tower f).map u))))) hu
  · exact Types.jointly_surjective_of_isColimit hc

end CappedTelescope
