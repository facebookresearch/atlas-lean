/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.TorusClassification
import MathlibExt.Topology.Covering.Lemmas
import Mathlib.Tactic

noncomputable section

open TorusCover Set Function FundamentalGroup
open scoped unitInterval

namespace TorusClassificationTest

local notation "T" => (UnitAddCircle × UnitAddCircle)
local notation "Z" => (ℤ × ℤ)
local notation "V" => (ℝ × ℝ)

private def diff : Z →+ ℤ := AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ
private def modDiff (d : ℕ) : Z →+ ZMod d := (Int.castAddHom (ZMod d)).comp diff
private abbrev skew (d : ℕ) := (modDiff d).ker
private lemma skew_iff (d : ℕ) (v : Z) : v ∈ skew d ↔ (d : ℤ) ∣ v.1 - v.2 :=
  ZMod.intCast_zmod_eq_zero_iff_dvd _ _
private lemma skew_index (d : ℕ) : (skew d).index = d := by
  have hs : Surjective (modDiff d) := fun z ↦ by
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective z
    exact ⟨(n, 0), by change ((n - 0 : ℤ) : ZMod d) = z; rwa [sub_zero]⟩
  exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ hs).toEquiv).trans
    (Nat.card_zmod d)
private lemma six_three : skew 6 ≤ skew 3 := fun v hv ↦
  (skew_iff 3 v).mpr ((by decide : (3 : ℤ) ∣ 6).trans ((skew_iff 6 v).mp hv))
private abbrev zeroSheet (L : AddSubgroup Z) : projection L ⁻¹' {(0 : T)} :=
  ⟨0, (projection L).map_zero⟩

-- The congruence is skew: the diagonal is in the subgroup while neither coordinate unit is.
example : (1, 1) ∈ skew 3 ∧ (1, 0) ∉ skew 3 ∧ (0, 1) ∉ skew 3 := by
  simp only [skew_iff]; decide
example (x : T) : Nat.card (projection (skew 6) ⁻¹' {x}) = 6 :=
  (card_fiber _ x).trans (skew_index 6)
example : ¬ ∃ u : Model (skew 3) → Model (skew 6),
    projection (skew 6) ∘ u = projection (skew 3) ∧ IsCoveringMap u ∧ Surjective u := by
  rw [factor_iff (covering _) (covering _) (zeroSheet _) (zeroSheet _),
    lattice_model, lattice_model]
  intro h
  have h₃ : (3, 0) ∈ skew 3 := (skew_iff _ _).mpr (by decide)
  exact (by decide : ¬ (6 : ℤ) ∣ 3 - 0) ((skew_iff _ _).mp (h h₃))

-- Evaluate the inverse parameterization at a nonzero residue and a fractional, nonzero point.
example : ((mapsEquiv six_three).symm (QuotientAddGroup.mk ((1, 0) : Z))).val
    (point (skew 6) (1/2, 2/3)) = point (skew 3) (3/2, 2/3) := by
  rw [mapsEquiv_symm_mk]; congr 1; ext <;> norm_num
example : ((mapsEquiv six_three).symm (QuotientAddGroup.mk ((1, 0) : Z))).val 0 ≠ 0 := by
  have h := mapsEquiv_symm_mk six_three ((1, 0) : Z) (0 : V)
  rw [map_zero, zero_add] at h
  rw [h]; intro he
  have hi := residues_mk (skew 3) ((1, 0) : Z)
  have hzero : residues (skew 3) (QuotientAddGroup.mk ((1, 0) : Z)) = 0 := Subtype.ext (hi.trans he)
  have hm := (QuotientAddGroup.eq_zero_iff ((1, 0) : Z)).mp ((residues (skew 3)).injective
    (hzero.trans (map_zero (residues (skew 3))).symm))
  exact (by decide : ¬ (3 : ℤ) ∣ 1 - 0) ((skew_iff _ _).mp hm)

-- A rank-one diagonal subgroup has genuinely infinitely many sheets over the origin.
example : Infinite (projection diff.ker ⁻¹' {(0 : T)}) := by
  have hs : Surjective diff := fun n ↦ ⟨(n, 0), sub_zero n⟩
  let e := (QuotientAddGroup.quotientKerEquivOfSurjective diff hs).symm.trans (residues diff.ker)
  exact e.toEquiv.infinite_iff.mp inferInstance

-- A covering that is not presented as a quotient in its type: (u,v) ↦ (3u+v,v).
private def shear : T ≃ₜ T where
  toFun z := (z.1 + z.2, z.2)
  invFun z := (z.1 - z.2, z.2)
  left_inv z := Prod.ext (add_sub_cancel_right ..) rfl
  right_inv z := Prod.ext (sub_add_cancel ..) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
private def p (z : T) : T := (3 • z.1 + z.2, z.2)
private lemma hp : IsCoveringMap p :=
  (((AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 3).isCoveringMap).prodMap
    (Homeomorph.refl UnitAddCircle).isCoveringMap).homeomorph_comp shear
private abbrev origin : p ⁻¹' {(0 : T)} := ⟨0, Prod.ext (by simp [p]) rfl⟩
private def ray (n : Z) : C(I, V) := ⟨fun t ↦ (t.val * n.1, t.val * n.2), by fun_prop⟩
private def loop (n : Z) : Path (0 : T) 0 where
  toFun t := (((ray n t).1 : UnitAddCircle), ((ray n t).2 : UnitAddCircle))
  continuous_toFun := by fun_prop
  source' := by simp [ray]
  target' := by
    apply Prod.ext <;> apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
    · exact ⟨n.1, by simp [ray]⟩
    · exact ⟨n.2, by simp [ray]⟩
private lemma wind (n : Z) : (winding (fromPath (.mk (loop n)))).toAdd = n := by
  have h := winding_of_lift (loop n) (ray n) (by simp [ray]) rfl
  change ray n 1 = _ at h
  apply Prod.ext
  · apply Int.cast_injective (α := ℝ); simpa [ray] using (congrArg Prod.fst h).symm
  · apply Int.cast_injective (α := ℝ); simpa [ray] using (congrArg Prod.snd h).symm
private def pathLift (n : Z) : C(I, T) :=
  ⟨fun t ↦ ((↑(t.val * ((n.1 : ℝ) - n.2) / 3) : UnitAddCircle), (↑(t.val * n.2) : UnitAddCircle)),
    by fun_prop⟩
private lemma closes (n : Z) :
    hp.monodromy (.mk (loop n)) origin = origin ↔ (3 : ℤ) ∣ n.1 - n.2 := by
  have h := hp.monodromy_eq_apply_one (γ := loop n) (e := origin) (Γ := pathLift n) (by
    funext t; apply Prod.ext
    · change 3 • (↑(t.val * ((n.1 : ℝ) - n.2) / 3) : UnitAddCircle) +
        ↑(t.val * n.2) = ↑(t.val * n.1)
      rw [← AddCircle.coe_nsmul, ← AddCircle.coe_add]; congr 1; simp [nsmul_eq_mul]; ring
    · rfl) (by simp [pathLift])
  rw [← Subtype.coe_inj, h, Prod.ext_iff]
  change ((↑((1 : ℝ) * ((n.1 : ℝ) - n.2) / 3) : UnitAddCircle) = 0 ∧
    (↑((1 : ℝ) * n.2) : UnitAddCircle) = 0) ↔ _
  simp only [one_mul, AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨⟨k, hk⟩, _⟩; refine ⟨k, ?_⟩
    have hr : (n.1 : ℝ) - n.2 = 3 * k := by linarith
    exact_mod_cast hr
  · rintro ⟨k, hk⟩; refine ⟨⟨k, ?_⟩, ⟨n.2, rfl⟩⟩
    have hr : (n.1 : ℝ) - n.2 = 3 * k := by exact_mod_cast hk
    linarith
private lemma shear_lattice : lattice hp origin = skew 3 := by
  ext n
  have h := mem_lattice_iff hp origin (fromPath (.mk (loop n)))
  rw [wind] at h
  exact h.trans ((closes n).trans (skew_iff 3 n).symm)
example : ∃ h : T ≃ₜ Model (skew 3), h 0 = 0 ∧ projection (skew 3) ∘ h = p :=
  (based_model_iff hp origin _).mpr shear_lattice


-- Same number of sheets, different covers over the fixed coordinate torus.
private def firstMod : Z →+ ZMod 3 := (Int.castAddHom (ZMod 3)).comp (AddMonoidHom.fst ℤ ℤ)
example : Nat.card (projection firstMod.ker ⁻¹' {(0 : T)}) = 3 ∧
    ¬ ∃ h : Model (skew 3) ≃ₜ Model firstMod.ker,
      projection firstMod.ker ∘ h = projection (skew 3) := by
  constructor
  · have hs : Surjective firstMod := fun z ↦ by
      obtain ⟨n, hn⟩ := ZMod.intCast_surjective z
      exact ⟨(n, 0), hn⟩
    exact (card_fiber _ _).trans ((Nat.card_congr
      (QuotientAddGroup.quotientKerEquivOfSurjective _ hs).toEquiv).trans (Nat.card_zmod 3))
  · rw [model_iff (covering _) (zeroSheet _) _, lattice_model]
    intro h
    have hx : ((1, 1) : Z) ∈ firstMod.ker := h ▸ (skew_iff 3 (1, 1)).mpr (by decide)
    exact (by decide : (1 : ZMod 3) ≠ 0) hx

end TorusClassificationTest
