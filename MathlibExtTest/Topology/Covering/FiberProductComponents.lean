/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.FiberProductComponents
import MathlibExt.Topology.Covering.CyclicWedge
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

noncomputable section

open FiberProductCover Set Function FundamentalGroup
open scoped unitInterval Pointwise

namespace FiberProductComponentsTest

private abbrev T := UnitAddCircle
private abbrev times (n : ℕ) (x : T) := n • x
private lemma cov (n : ℕ) [NeZero n] : IsCoveringMap (times n) :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) n).isCoveringMap
private abbrev mark (n : ℕ) : (times n) ⁻¹' {(0 : T)} := ⟨0, nsmul_zero n⟩
private abbrev G := FundamentalGroup T 0
private abbrev H (n : ℕ) [NeZero n] :=
  (mapOfEq ⟨times n, (cov n).continuous⟩ (mark n).property).range
private instance : IsCyclic G := (AddCircle.windingNumberIso (0 : T)).isCyclic.mpr inferInstance

-- The common cover of the degree-two and degree-three maps is a single circle, not a disjoint
-- union of six circles. The inverse of the parametrization is the actual difference of angles.
private def coprimeModel : T ≃ₜ Function.Pullback (times 2) (times 3) where
  toFun t := ⟨(3 • t, 2 • t), by change 2 • (3 • t) = 3 • (2 • t); module⟩
  invFun z := z.val.1 - z.val.2
  left_inv t := by change 3 • t - 2 • t = t; module
  right_inv z := by
    have hz : 2 • z.val.1 = 3 • z.val.2 := z.property
    apply Subtype.ext; apply Prod.ext
    · change 3 • (z.val.1 - z.val.2) = z.val.1
      calc _ = z.val.1 + (2 • z.val.1 - 3 • z.val.2) := by module
           _ = _ := by rw [hz, sub_self, add_zero]
    · change 2 • (z.val.1 - z.val.2) = z.val.2
      calc _ = (2 • z.val.1 - 3 • z.val.2) + z.val.2 := by module
           _ = _ := by rw [hz, sub_self, zero_add]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

example (t : T) : times 2 (coprimeModel t).fst = 6 • t := by
  change 2 • (3 • t) = 6 • t; rw [← mul_smul]; rfl
example : (H 2 : Set G) * (H 3 : Set G) = univ :=
  (FiberProductCover.pathConnected_iff (cov 2) (cov 3) (mark 2) (mark 3)).mp
    coprimeModel.pathConnectedSpace

private abbrev W := Function.Pullback (times 3) (times 3)
private def third : T := (((1 / 3 : ℝ)) : T)
private lemma third_ne : third ≠ 0 := by
  have h : ZMod.toAddCircle (1 : ZMod 3) = third := by
    simpa [third] using ZMod.toAddCircle_natCast (N := 3) 1
  rw [← h, ne_eq, ZMod.toAddCircle_eq_zero]; decide
private lemma triple_third : times 3 third = 0 := by
  change 3 • (((1 / 3 : ℝ)) : T) = 0
  rw [← AddCircle.coe_nsmul, show 3 • (1 / 3 : ℝ) = 1 by norm_num, AddCircle.coe_period]
private abbrev negMark : times 3 ⁻¹' {(0 : T)} :=
  ⟨-third, by
    change 3 • (-third) = 0
    rw [smul_neg, show 3 • third = 0 from triple_third, neg_zero]⟩
private abbrev turn : Path (0 : T) 0 := (AddCircle.zsmulLoop 1 0 1).cast (by simp) (by simp)
private abbrev g := fromPath (.mk turn)

private lemma shift (v : times 3 ⁻¹' {(0 : T)}) :
    ((cov 3).monodromy g.asHom v).val = third + v.val := by
  let l : C(I, T) := ⟨fun t ↦ (((t.val / 3 : ℝ)) : T) + v.val, by fun_prop⟩
  refine ((cov 3).monodromy_eq_apply_one (γ := turn) (e := v) (Γ := l) ?_ (by simp [l])).trans ?_
  · funext t
    change 3 • ((↑(t.val / 3) : T) + v.val) = ↑((1 : ℤ) • (t.val * 1) + 0)
    rw [nsmul_add, show 3 • v.val = 0 from v.property, add_zero, ← AddCircle.coe_nsmul]
    congr 1; simp; ring
  · simp [l, third]

private lemma back : (cov 3).monodromy g⁻¹.asHom (mark 3) = negMark := by
  let := (cov 3).fundamentalGroupMulAction 0
  change g⁻¹ • mark 3 = negMark
  rw [inv_smul_eq_iff]; apply Subtype.ext
  exact (shift negMark).trans (add_neg_cancel third) |>.symm

private abbrev labels := selfEquivFiber (cov 3) (mark 3)
private abbrev firstOnly := sheetPair ((cov 3).monodromy g.asHom (mark 3)) (mark 3)
private abbrev both := sheetPair ((cov 3).monodromy g.asHom (mark 3))
  ((cov 3).monodromy g.asHom (mark 3))

-- Moving the first mark once and holding the second fixed gives minus a third, not plus a
-- third. Moving both marks the same way gives the diagonal component.
private lemma identity_transport : (cov 3).monodromy (1 : G).asHom (mark 3) = mark 3 :=
  congrFun ((cov 3).monodromy_refl (x := 0)) (mark 3)
private lemma first_label : labels (ZerothHomotopy.mk firstOnly) = negMark := by
  have h := selfEquivFiber_pair (cov 3) (mark 3) g 1
  rw [identity_transport, mul_one] at h
  exact h.trans back
private lemma both_label : labels (ZerothHomotopy.mk both) = mark 3 := by
  have h := selfEquivFiber_pair (cov 3) (mark 3) g g
  rw [inv_mul_cancel, identity_transport] at h
  exact h

example : ¬ Joined firstOnly both := by
  rintro ⟨r⟩
  have h := congrArg labels (ZerothHomotopy.sound r)
  rw [first_label, both_label] at h
  have : -third = 0 := congrArg Subtype.val h
  exact third_ne (neg_eq_zero.mp this)

-- A regular self-product has as many components as sheets, computed here using the public
-- sheet count for a circle cover (the extra coordinate in the singleton attachment is unique).
example : Nat.card (ZerothHomotopy W) = 3 := by
  let P := CyclicWedgeCover.projection () 3
  let x := CyclicWedgeCover.baseCircle () 0
  let e : (times 3 ⁻¹' {(0 : T)}) ≃ (P ⁻¹' {x}) := {
    toFun z := ⟨CyclicWedgeCover.circlePoint () 3 z.val, Subtype.ext (Prod.ext z.property rfl)⟩
    invFun z := ⟨z.val.val.1, congrArg (fun w : CyclicWedgeCover.base () ↦ w.val.1) z.property⟩
    left_inv _ := rfl
    right_inv _ := Subtype.ext (Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))) }
  exact (Nat.card_congr (labels.trans e)).trans (CyclicWedgeCover.sheets () 3 x)


-- The common projection of the (2,3) product has a loop winding six times upstairs in the
-- marked component. Winding once cannot occur there: the lift in the triple cover is not closed.
private abbrev mixedZero := sheetPair (mark 2) (mark 3)
private def mixedProj : C(Function.Pullback (times 2) (times 3), T) :=
  ⟨times 2 ∘ Pullback.fst, (common_covering (cov 2) (cov 3)).continuous⟩
private abbrev zbase : pathComponent mixedZero := ⟨mixedZero, mem_pathComponent_self _⟩
private abbrev subgroup := (mapOfEq
  (mixedProj.comp (ContinuousMap.subtypeVal (pathComponent mixedZero))) (x := zbase)
  (y := 0) (mark 2).property).range

private lemma range_at_zero (γ : G) : γ ∈ subgroup ↔ γ ∈ H 2 ∧ γ ∈ H 3 := by
  have h := mem_component_range_iff (cov 2) (cov 3) (mark 2) (mark 3) 1 γ
  dsimp only at h
  erw [identity_transport] at h
  simp only [inv_one, one_mul, mul_one] at h
  exact h

example : g ∉ subgroup := by
  intro h
  have hz := ((cov 3).mem_range_mapOfEq_iff_monodromy_eq (mark 3) g).mp ((range_at_zero g).mp h).2
  have hbad : third = 0 := (add_zero third).symm.trans
    ((shift (mark 3)).symm.trans (congrArg Subtype.val hz))
  exact third_ne hbad

private abbrev loopN (n : ℤ) : Path (0 : T) 0 :=
  (AddCircle.zsmulLoop 1 0 n).cast (by simp) (by simp)
private lemma six_mem (m n : ℕ) [NeZero m] (hm : m * n = 6) : fromPath (.mk (loopN 6)) ∈ H m := by
  apply ((cov m).mem_range_mapOfEq_iff_monodromy_eq (mark m) _).mpr
  apply Subtype.ext
  let l := loopN n
  have hl : times m ∘ l.toContinuousMap = loopN 6 := by
    funext t
    change m • (↑((n : ℤ) • ((t : ℝ) * 1) + 0) : T) = ↑((6 : ℤ) • ((t : ℝ) * 1) + 0)
    rw [← AddCircle.coe_nsmul]
    congr 1
    have hmn : (m : ℝ) * n = 6 := by exact_mod_cast hm
    simp [nsmul_eq_mul, zsmul_eq_mul]; linear_combination (t : ℝ) * hmn
  exact ((cov m).monodromy_eq_apply_one (γ := loopN 6) (Γ := l.toContinuousMap)
    (e := mark m) hl l.source).trans l.target
example : fromPath (.mk (loopN 6)) ∈ subgroup :=
  (range_at_zero _).mpr ⟨six_mem 2 3 rfl, six_mem 3 2 rfl⟩


-- Conditional nonabelian coordinate check. There is no construction of a three-letter cover
-- in this example. A 3-cycle makes the two candidate conjugation orders genuinely different.
example {B E F : Type*} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace F]
    {p : E → B} {q : F → B} (hp : IsCoveringMap p) (hq : IsCoveringMap q) {x : B}
    (e : p ⁻¹' {x}) (f : q ⁻¹' {x}) (w : FundamentalGroup B x ≃* Equiv.Perm (Fin 3))
    (rot t : FundamentalGroup B x) (hr : w rot = Equiv.swap 0 1 * Equiv.swap 1 2)
    (ht : w t = Equiv.swap 0 2) (he : t ∈ (mapOfEq ⟨p, hp.continuous⟩ e.property).range)
    (hf : ∀ k, k ∈ (mapOfEq ⟨q, hq.continuous⟩ f.property).range ↔ w k 0 = 0) :
    let z := sheetPair e (hq.monodromy rot.asHom f)
    let d : C(Function.Pullback p q, B) := ⟨p ∘ Pullback.fst, (common_covering hp hq).continuous⟩
    t ∈ (mapOfEq (d.comp (ContinuousMap.subtypeVal (pathComponent z)))
      (x := (⟨z, mem_pathComponent_self z⟩ : pathComponent z)) (y := x) e.property).range ∧
      rot * t * rot⁻¹ ∉ (mapOfEq ⟨q, hq.continuous⟩ f.property).range := by
  constructor
  · apply (mem_component_range_iff hp hq e f rot t).mpr
    refine ⟨he, (hf _).mpr ?_⟩
    rw [map_mul, map_mul, map_inv, hr, ht]; decide
  · rw [hf, map_mul, map_mul, map_inv, hr, ht]; decide

end FiberProductComponentsTest
