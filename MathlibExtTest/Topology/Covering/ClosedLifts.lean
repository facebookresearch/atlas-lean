/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.ClosedLifts
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic

noncomputable section

open ClosedLifts Set Function Topology FundamentalGroup
open scoped unitInterval

namespace ClosedLiftsTest

private abbrev T := UnitAddCircle
private abbrev double (x : T) := 2 • x
private lemma dc : IsCoveringMap double :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).isCoveringMap
private abbrev p : T ⊕ T → T := Sum.elim id double
private lemma cov : IsCoveringMap p := by
  apply isLocalHomeomorph_iff_isCoveringMap.mp
  have hl : IsLocalHomeomorphOn (p ∘ Sum.inl) (univ : Set T) :=
    (Homeomorph.refl T).isLocalHomeomorph.isLocalHomeomorphOn
  have hr : IsLocalHomeomorphOn (p ∘ Sum.inr) (univ : Set T) :=
    dc.isLocalHomeomorph.isLocalHomeomorphOn
  rintro (x | x)
  · exact hl.of_comp_right IsOpenEmbedding.inl.isLocalHomeomorph.isLocalHomeomorphOn _
      ⟨x, trivial, rfl⟩
  · exact hr.of_comp_right IsOpenEmbedding.inr.isLocalHomeomorph.isLocalHomeomorphOn _
      ⟨x, trivial, rfl⟩

private abbrev turn : Path (0 : T) 0 := (AddCircle.zsmulLoop 1 0 1).cast (by simp) (by simp)
private def leftLift : {l : C(I, T ⊕ T) // p ∘ l = turn ∧ l 1 = l 0} :=
  ⟨⟨fun t ↦ Sum.inl (turn t), continuous_inl.comp turn.continuous⟩, rfl,
    congrArg Sum.inl (turn.target.trans turn.source.symm)⟩
private lemma half_ne : (((1 / 2 : ℝ)) : T) ≠ 0 := by
  have h : ZMod.toAddCircle (1 : ZMod 2) = (((1 / 2 : ℝ)) : T) := by
    simpa using ZMod.toAddCircle_natCast (N := 2) 1
  rw [← h, ne_eq, ZMod.toAddCircle_eq_zero]; decide

-- This three-sheeted cover has one and only one closed lift of a positive turn. The other two
-- sheets are interchanged. Path-connectedness of the total space is not assumed for liftEquiv.
private lemma unique_closed (l : {l : C(I, T ⊕ T) // p ∘ l = turn ∧ l 1 = l 0}) : l = leftLift := by
  let L := liftEquiv cov turn
  apply L.injective
  let z := (L l).val
  have hz : p z.val = 0 := z.property
  cases he : z.val with
  | inl t =>
    apply Subtype.ext; apply Subtype.ext
    rw [he] at hz
    change t = 0 at hz
    exact he.trans ((congrArg Sum.inl (hz.trans turn.source.symm)).trans
      (liftEquiv_apply cov turn leftLift).symm)
  | inr t =>
    rw [he] at hz
    change 2 • t = 0 at hz
    let b : C(I, T) := ⟨fun s ↦ ((↑((s : ℝ) / 2) : T)) + t, by fun_prop⟩
    let pathLift : C(I, T ⊕ T) := ⟨fun s ↦ Sum.inr (b s), continuous_inr.comp b.continuous⟩
    have hproj : p ∘ pathLift = turn := by
      funext s
      change 2 • ((↑((s : ℝ) / 2) : T) + t) = ↑((1 : ℤ) • ((s : ℝ) * 1) + 0)
      rw [nsmul_add, hz, add_zero, ← AddCircle.coe_nsmul]
      congr 1; simp; ring
    have start : pathLift 0 = Sum.inr t := by simp [pathLift, b]
    have finish : pathLift 1 = Sum.inr ((((1 / 2 : ℝ)) : T) + t) := by simp [pathLift, b]
    have hfix := (L l).property
    have hmon := cov.monodromy_eq_apply_one (γ := turn) (e := (L l).val) (Γ := pathLift) hproj
    have hend : z.val = pathLift 1 :=
      (congrArg Subtype.val hfix).symm.trans (hmon (start.trans he.symm))
    have hbad := Sum.inr.inj (he.symm.trans (hend.trans finish))
    exact (half_ne (add_right_cancel (hbad.symm.trans (zero_add t).symm))).elim

-- In the connected double cover a double traversal has an actual closed lift starting at the
-- nonzero half-turn. The coset correspondence recovers that very parametrized lift.
private abbrev twice : Path (0 : T) 0 := (AddCircle.zsmulLoop 1 0 2).cast (by simp) (by simp)
private abbrev mark : double ⁻¹' {(0 : T)} := ⟨0, nsmul_zero 2⟩


private def half : T := ZMod.toAddCircle (1 : ZMod 2)
private lemma twice_half : double half = 0 := by
  change 2 • ZMod.toAddCircle (1 : ZMod 2) = 0
  rw [← map_nsmul, show 2 • (1 : ZMod 2) = 0 by decide, map_zero]
private def twiceLift : {l : C(I, T) // double ∘ l = twice ∧ l 1 = l 0} := by
  let f : C(I, T) := ⟨fun t ↦ ((t.val : ℝ) : T) + half, by fun_prop⟩
  refine ⟨f, funext fun t ↦ ?_, ?_⟩
  · change 2 • (((t.val : ℝ) : T) + half) = ↑((2 : ℤ) • (t.val * 1) + 0)
    rw [nsmul_add, show 2 • half = 0 from twice_half, add_zero, ← AddCircle.coe_nsmul]
    congr 1; simp
  · change ((↑(1 : ℝ) : T) + half) = ↑(0 : ℝ) + half
    rw [AddCircle.coe_period (1 : ℝ)]; rfl

-- Inverse coset labeling recovers the starting sheet, not just a free homotopy class.
example : let c := (cosetsEquivLifts dc mark twice).symm twiceLift
    (dc.quotientRangeEquivFiber mark c.val).val = half := by
  let f := cosetsEquivLifts dc mark twice
  refine (cosetsEquivLifts_start dc mark twice (f.symm twiceLift)).symm.trans ?_
  refine (congrArg (fun l : {l : C(I, T) // double ∘ l = twice ∧ l 1 = l 0} ↦ l.val 0)
    (f.apply_symm_apply twiceLift)).trans ?_
  change (↑(0 : ℝ) : T) + half = half
  simp

private def halfPath : C(I, T) := ⟨fun s ↦ ((↑((s : ℝ) / 2) : T)), by fun_prop⟩
private lemma once_end : (dc.monodromy (.mk turn) mark).val = (((1 / 2 : ℝ)) : T) := by
  apply (dc.monodromy_eq_apply_one (Γ := halfPath) ?_ (by simp [halfPath])).trans
  · simp [halfPath]
  · funext s
    change 2 • ((↑((s : ℝ) / 2) : T)) = ↑((1 : ℤ) • ((s : ℝ) * 1) + 0)
    rw [← AddCircle.coe_nsmul]; congr 1; simp; ring

example : fromPath (.mk turn) ∉ (FundamentalGroup.mapOfEq ⟨double, dc.continuous⟩
    mark.property).range.normalCore := by
  rw [← ker_eq_normalCore dc mark]
  intro h
  have eq := congrArg (fun v : Equiv.Perm (double ⁻¹' {(0 : T)}) ↦ (v mark).val)
    (show dc.monodromyPerm 0 (fromPath (.mk turn)) = 1 from h)
  exact half_ne (once_end.symm.trans eq)

example : ((quotientEquivMonodromy dc mark (QuotientGroup.mk (fromPath (.mk turn)))).val mark).val =
    (((1 / 2 : ℝ)) : T) := by
  rw [quotientEquivMonodromy_mk]; exact once_end

-- On the disconnected cover, one closed lift does not imply closure on each sheet.
example : Nat.card {l : C(I, T ⊕ T) // p ∘ l = turn ∧ l 1 = l 0} = 1 := by
  let : Unique {l : C(I, T ⊕ T) // p ∘ l = turn ∧ l 1 = l 0} := ⟨⟨leftLift⟩, unique_closed⟩
  exact Nat.card_unique

example : ¬ ∃ l : C(I, T ⊕ T), p ∘ l = turn ∧ l 1 = l 0 ∧ l 0 = Sum.inr (0 : T) := by
  rintro ⟨l, hl, hc, hz⟩
  have hh := congrArg (fun f : {l : C(I, T ⊕ T) // p ∘ l = turn ∧ l 1 = l 0} ↦ f.val 0)
    (unique_closed ⟨l, hl, hc⟩)
  have hfalse : (Sum.inr (0 : T) : T ⊕ T) = Sum.inl (turn 0) := hz.symm.trans hh
  cases hfalse


-- Conditional nonnormal client: in a connected cover with the three-letter stabilizer as
-- marked subgroup, a transposition closes at the sheet labeled by a 3-cycle but not at
-- the original sheet. The conjugator is not its own inverse, so the order matters.
private abbrev S₃ := Equiv.Perm (Fin 3)
private def rot : S₃ := Equiv.swap 0 1 * Equiv.swap 1 2
private def transposition : S₃ := Equiv.swap 0 2

example {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B] [PathConnectedSpace Y]
    {q : Y → B} (h : IsCoveringMap q) {y : B} (e : q ⁻¹' {y})
    (w : FundamentalGroup B y ≃* S₃)
    (hw : ∀ k, k ∈ (mapOfEq ⟨q, h.continuous⟩ e.property).range ↔ w k 0 = 0) :
    let g := w.symm transposition
    let k := w.symm rot
    h.monodromy g.asHom (h.monodromy k.asHom e) = h.monodromy k.asHom e ∧
      h.monodromy g.asHom e ≠ e := by
  dsimp only
  constructor
  · apply (closes_at_coset_iff h e _ _).mpr
    rw [hw, map_mul, map_mul, map_inv, w.apply_symm_apply, w.apply_symm_apply]
    decide
  · intro hz
    have hh := (hw _).mp ((h.mem_range_mapOfEq_iff_monodromy_eq e _).mpr hz)
    rw [w.apply_symm_apply] at hh
    exact (by decide : transposition 0 ≠ 0) hh

end ClosedLiftsTest
