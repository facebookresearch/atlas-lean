/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.FundamentalGroupoid.MonodromyElements
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Instances.AddCircle.Real

/-! # Tests of lifting functors through a groupoid covering -/

noncomputable section

open CategoryTheory CategoryTheory.GroupoidCover Set Function
open scoped unitInterval

namespace GroupoidCoverTest

-- A nonnormal three-sheet action. Restrict the source group to the stabilizer of zero.
-- The fixed-sheet test permits a unique functor lift at zero and none at either other sheet.
private abbrev G := Equiv.Perm (Fin 3)
private abbrev H := MulAction.stabilizer G (0 : Fin 3)
private abbrev T : SingleObj G ⥤ Type :=
  (Action.functorCategoryEquivalence (Type) G).functor.obj (Action.ofMulAction G (Fin 3))
private abbrev F : SingleObj H ⥤ SingleObj G := SingleObj.mapHom H G H.subtype
private abbrev x := SingleObj.star H

private lemma allowed (t : Fin 3) :
    (∃! L : SingleObj H ⥤ T.Elements,
      L.obj x = T.elementsMk (F.obj x) t ∧ L ⋙ Functor.Elements.π T = F) ↔
      t = 0 := by
  rw [lift_to_elements_iff T F x t fun _ => ⟨(1 : H)⟩]
  change (∀ g : H, g.val t = t) ↔ t = 0
  constructor
  · intro h
    let w : H := ⟨Equiv.swap 1 2, by decide⟩
    have fixed := h w
    fin_cases t
    · rfl
    · exact ((by decide : w.val 1 ≠ 1) fixed).elim
    · exact ((by decide : w.val 2 ≠ 2) fixed).elim
  · rintro rfl g; exact g.property

-- Evaluation classifies all lifts as actual functors over the base. Here there
-- is just one unpointed lift: the stabilizer has only one fixed point in the three sheets.
example : ∃! L : SingleObj H ⥤ T.Elements, L ⋙ Functor.Elements.π T = F := by
  obtain ⟨L, hL, uniq⟩ := (allowed 0).mpr rfl
  refine ⟨L, hL.2, fun M hM => uniq M ⟨?_, hM⟩⟩
  let m := M.obj x
  have f (g : H) : g.val m.val = m.val := by
    have a := (M.map (X := x) (Y := x) g).map_val
    have eq : (M.map (X := x) (Y := x) g).hom = g.val := by
      simpa [SingleObj.comp_as_mul] using Functor.congr_hom hM (show x ⟶ x from g)
    rw [eq] at a; exact a
  have zero := (allowed m.val).mp ((lift_to_elements_iff T F x m.val (fun _ => ⟨(1 : H)⟩)).mpr f)
  change m = T.elementsMk (F.obj x) (0 : Fin 3)
  revert zero; cases m with
  | @mk b t => cases b; exact fun h => congrArg (T.elementsMk (F.obj x)) h

-- The source-reachability hypothesis cannot be deleted. The functors agree over
-- the first object but choose different sheets on a second, disconnected object.
example : let A := (Functor.const (Discrete Unit)).obj Bool
    (Functor.Elements.π A).toPrefunctor.IsCovering ∧ ∃ (L M : Discrete Bool ⥤ A.Elements),
      L ≠ M ∧ L.obj (.mk false) = M.obj (.mk false) ∧
      L ⋙ Functor.Elements.π A = M ⋙ Functor.Elements.π A := by
  intro A; refine ⟨elements_covering (B := Discrete Unit) A, ?_⟩
  let L := Discrete.functor (fun _ : Bool => A.elementsMk (.mk ()) false)
  let M := Discrete.functor (fun b : Bool => A.elementsMk (.mk ()) b)
  refine ⟨L, M, fun h => ?_, rfl, CategoryTheory.Functor.ext (fun _ => rfl)
    (fun _ _ _ => Subsingleton.elim _ _)⟩
  exact Bool.noConfusion (congrArg (fun z : A.Elements => z.val) (Functor.congr_obj h (.mk true)))

-- The locally bijective star condition permits empty fibers, unlike May's surjective convention.
example : let A := (Functor.const (SingleObj G)).obj Empty
    (Functor.Elements.π A).toPrefunctor.IsCovering ∧ ¬ Surjective (Functor.Elements.π A).obj := by
  intro A; refine ⟨elements_covering (B := SingleObj G) A, fun h => ?_⟩
  obtain ⟨e, _⟩ := h (SingleObj.star G); exact e.val.elim

private abbrev proj : ℝ → UnitAddCircle := (↑)
private lemma cov : IsCoveringMap proj := AddCircle.isCoveringMap_coe _
private abbrev a : proj ⁻¹' {proj 7} := ⟨7, rfl⟩
private abbrev three := Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop 1 7 3)

-- The endpoint is 10 (not 4): the translation represented by positive winding is forward.
private lemma end_three : (cov.monodromy three a).val = 10 := by
  let γ : C(I, ℝ) := ⟨fun t => (3 : ℤ) • (t.val * 1) + 7, by fun_prop⟩
  have endpoint := cov.monodromy_eq_apply_one (γ := AddCircle.zsmulLoop 1 7 3) (e := a) (Γ := γ)
    (by funext t; rfl) (by norm_num [γ, a])
  exact endpoint.trans (by norm_num [γ])

example : ¬ ∃ q : Path.Homotopic.Quotient (7 : ℝ) 7, q.map ⟨proj, cov.continuous⟩ = three := by
  rintro ⟨q, eq⟩
  have fix := (cov.pathClassEquivMonodromy 7 7 q).property
  rw [cov.pathClassEquivMonodromy_apply, eq] at fix
  have : (10 : ℝ) = 7 := end_three.symm.trans (congrArg Subtype.val fix)
  norm_num at this

-- The corresponding arrow *does* exist with terminal sheet 10, and projection
-- after inverting the strict comparison recovers the specified three-turn path class.
example : ∃ q : Path.Homotopic.Quotient (7 : ℝ) 10,
    ∃ h : proj 10 = proj 7, (q.map ⟨proj, cov.continuous⟩).cast rfl h.symm = three := by
  have he : proj 10 = proj 7 :=
    (congrArg proj end_three).symm.trans (cov.monodromy three a).property
  let d := FundamentalGroupoid.mk (10 : ℝ)
  let v := FundamentalGroupoid.mk (7 : ℝ)
  let K := cov.toMonodromyElements
  let g : K.obj v ⟶ K.obj d := Functor.Elements.homMk (three.cast rfl he) (by
    apply Subtype.ext
    have dest : (cov.monodromy (three.cast rfl he) a).val = (cov.monodromy three a).val := by
      generalize proj 10 = y at he; subst y; rw [Path.Homotopic.Quotient.cast_rfl_rfl]
    exact dest.trans end_three)
  let : K.IsIso := cov.isIso_toMonodromyElements
  refine ⟨K.preimage g, he, ?_⟩
  have eq : (K.preimage g).map ⟨proj, cov.continuous⟩ = three.cast rfl he :=
    congrArg Functor.Elements.Hom.hom (K.map_preimage g)
  rw [eq]; exact eq_of_heq (((three.cast rfl he).cast_heq _ _).trans (three.cast_heq _ _))

-- No functorial section of the entire fundamental groupoid can start at the chosen
-- real sheet. A star lift exists nevertheless, with the different endpoint above.
example : ¬ ∃ L : FundamentalGroupoid UnitAddCircle ⥤ FundamentalGroupoid ℝ,
    L.obj (.mk (proj 7)) = .mk 7 ∧ L ⋙ FundamentalGroupoid.map ⟨proj, cov.continuous⟩ = 𝟭 _ := by
  rintro ⟨L, h, over⟩
  let x₀ := FundamentalGroupoid.mk (proj 7)
  have reach (z : FundamentalGroupoid UnitAddCircle) : Nonempty (x₀ ⟶ z) :=
    ⟨Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ z.as)⟩
  have fixed := (cov.existsUnique_groupoidLift_iff (𝟭 _) x₀ a reach).mp
    ⟨L, ⟨h, over⟩, fun M hm => eq_of_agree _ cov.fundamentalGroupoid_covering.1
      (hm.2.trans over.symm) x₀ (hm.1.trans h.symm) reach⟩ three
  have : (10 : ℝ) = 7 := end_three.symm.trans (congrArg Subtype.val fixed)
  norm_num at this

-- The lift over the circle projection taking 7 to 10 is the functor induced by
-- translation by 3. It is forced to take 2 to 5, not just to an isomorphic object.
example : let P := FundamentalGroupoid.map (⟨proj, cov.continuous⟩ : C(ℝ, UnitAddCircle))
    ∃ L : FundamentalGroupoid ℝ ⥤ FundamentalGroupoid ℝ,
      L.obj (.mk 7) = .mk 10 ∧ L ⋙ P = P ∧ L.obj (.mk 2) = .mk 5 ∧
      ∀ M : FundamentalGroupoid ℝ ⥤ FundamentalGroupoid ℝ, M.obj (.mk 7) = .mk 10 →
        M ⋙ P = P → M = L := by
  intro P
  let shift : C(ℝ, ℝ) := ⟨fun t => t + 3, by fun_prop⟩
  let L := FundamentalGroupoid.map shift
  have o : L.obj (.mk 7) = .mk 10 :=
    FundamentalGroupoid.ext (by change (7 : ℝ) + 3 = 10; norm_num)
  have over : L ⋙ P = P := by
    let q : C(ℝ, UnitAddCircle) := ⟨proj, cov.continuous⟩
    rw [show L ⋙ P = FundamentalGroupoid.map (q.comp shift) from
      (FundamentalGroupoid.map_comp _ _).symm]
    apply congrArg FundamentalGroupoid.map; ext t
    change ((t + 3 : ℝ) : UnitAddCircle) = (t : UnitAddCircle)
    rw [AddCircle.coe_add]; have h : ((3 : ℝ) : UnitAddCircle) = 0 := by
      rw [show (3 : ℝ) = (3 : ℤ) • (1 : ℝ) by norm_num, AddCircle.coe_zsmul, AddCircle.coe_period,
        zsmul_zero]
    rw [h, add_zero]
  exact ⟨L, o, over, FundamentalGroupoid.ext (by change (2 : ℝ) + 3 = 5; norm_num),
    fun M hm h => eq_of_agree P cov.fundamentalGroupoid_covering.1 (h.trans over.symm) _
      (hm.trans o.symm) fun z => ⟨Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ z.as)⟩⟩

end GroupoidCoverTest
