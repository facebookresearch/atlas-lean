/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.DiskSymmetry.Fibers
public import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-!
# The punctured-disk covering, including neighborhoods of the boundary
-/

public noncomputable section
open Set Metric Function Complex NormedSpace
namespace Topology.DiskSymmetry
local notation "D" => closedBall (0 : ℂ) 1

private lemma root_disk {n : ℕ} (hn : n ≠ 0) (z : ℂ) : z ^ n ∈ D ↔ z ∈ D := by
  simp [norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) hn]

private def ordinary {n : ℕ} (hn : n ≠ 0) : C(D, D) :=
  ⟨fun x => ⟨x.val ^ n, (root_disk hn _).mpr x.property⟩,
    (continuous_subtype_val.pow n).subtype_mk _⟩

private lemma ordinary_onto {n : ℕ} (hn : n ≠ 0) : Surjective (ordinary hn) := by
  intro y; obtain ⟨z, h⟩ := IsAlgClosed.exists_pow_nat_eq y.val (Nat.pos_of_ne_zero hn)
  exact ⟨⟨z, (root_disk hn z).mp (h ▸ y.property)⟩, Subtype.ext h⟩

private lemma radial_change {n : ℕ} (hn : n ≠ 0) :
    ∃ e : D ≃ₜ D, ∀ z, e (ordinary hn z) = spinning n z := by
  let f := ordinary hn
  let g := spinning n
  have h : ∀ x y, f x = f y ↔ g x = g y := by
    intro x y; rw [Subtype.ext_iff, Subtype.ext_iff]; exact (angular_eq hn ..).symm
  have q := IsQuotientMap.of_surjective_continuous (ordinary_onto hn) f.continuous
  have p := IsQuotientMap.of_surjective_continuous (spinning_onto hn) g.continuous
  let e := q.homeomorph.symm.trans ((Homeomorph.Quotient.congrRight
    (r := Setoid.ker f) (r' := Setoid.ker g) h).trans p.homeomorph)
  refine ⟨e, fun z => ?_⟩; change e (q.homeomorph (Quotient.mk _ z)) = _
  simp only [e, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]; rfl

/-- **Away from the origin the radius-preserving disk projection is a covering map.**
For $n\ge1$ the angular power on the closed unit disk is a covering over every nonzero value,
including values on the unit circle with their relative neighborhoods.

Source: Derived here for the rotations posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev
and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.9(1, 3), printed p. 121. -/
theorem punctured_cover {n : ℕ} (hn : n ≠ 0) :
    IsCoveringMapOn (spinning n) {z : D | z.val ≠ 0} := by
  let p := fun z : ℂ => z ^ n
  have hpre : D = p ⁻¹' D := Set.ext fun z => (root_disk hn z).symm
  have h := (isCoveringMapOn_npow n (by exact_mod_cast hn : (n : ℂ) ≠ 0)).restrictPreimage D
  have ho : IsCoveringMapOn (ordinary hn) {z : D | z.val ≠ 0} :=
    h.comp_homeomorph (Homeomorph.setCongr hpre)
  obtain ⟨e, he⟩ := radial_change hn
  have eq : e ∘ ordinary hn = spinning n := funext he
  have maps : e.symm ⁻¹' {z : D | z.val ≠ 0} = {z : D | z.val ≠ 0} := by
    ext z; obtain ⟨x, rfl⟩ := spinning_onto hn z
    change (e.symm (spinning n x)).val ≠ 0 ↔ (spinning n x).val ≠ 0
    rw [← he, e.symm_apply_apply]
    change x.val ^ n ≠ 0 ↔ (e (ordinary hn x)).val ≠ 0
    rw [he]; change _ ↔ angular n x.val ≠ 0
    rw [← norm_ne_zero_iff, norm_pow, ← norm_ne_zero_iff (a := angular n x.val), norm_angular]
    simp [hn]
  simpa only [eq, maps] using ho.homeomorph_comp e

lemma not_cover {n : ℕ} (hn : 1 < n) : ¬ IsCoveringMap (spinning n) := by
  intro h
  have : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_closedBall zero_le_one)
  let a : D := ⟨0, mem_closedBall_self zero_le_one⟩
  let b : D := ⟨1, by simp⟩
  let p := PathConnectedSpace.somePath (spinning n a) (spinning n b)
  have e := Nat.card_congr (Equiv.ofBijective _ (h.monodromy_bijective (.mk p)))
  have hn' := Nat.ne_zero_of_lt hn
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, rotation_count hn' a, rotation_count hn' b] at e
  simp [a, b] at e; omega

lemma branch_origin {n : ℕ} (hn : 1 < n) (z : D) :
    IsEvenlyCovered (spinning n) z ((spinning n) ⁻¹' {z}) ↔ z.val ≠ 0 := by
  refine ⟨?_, fun h => punctured_cover (Nat.ne_zero_of_lt hn) z h⟩
  intro he hz; apply not_cover hn; intro w
  by_cases hw : w.val = 0
  · exact Subtype.ext (hw.trans hz.symm) ▸ he
  · exact punctured_cover (Nat.ne_zero_of_lt hn) w hw

end Topology.DiskSymmetry
