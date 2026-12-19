/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Constructions.AffineLineSpace.Projective
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic

/-!
# Scaling the offset, with the normal direction fixed
-/

public noncomputable section
open Set Complex Function
open scoped unitInterval
namespace Topology.AffineLineSpace
local notation "Lines" => {A : AffineSubspace ℝ ℂ //
  Module.finrank ℝ (AffineSubspace.direction A) = 1}
attribute [local instance] lineTopology

private def acted (r : ℝ) (p : Circle × ℝ) := normalLine (p.1, r * p.2)
private lemma acts (r : ℝ) : FactorsThrough (acted r) normalLine := by
  rintro ⟨u, t⟩ ⟨v, s⟩ h; rcases (same_line ..).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · simp [acted, flip_line]

def scaleOffset (r : ℝ) : Lines → Lines := extend normalLine (acted r) id
lemma scale_read (r : ℝ) (u : Circle) (t : ℝ) : scaleOffset r (normalLine (u, t)) =
    normalLine (u, r * t) := (acts r).extend_apply _ _

lemma scale_coordinates (r : ℝ) (A : Lines) : marking (scaleOffset r A) =
    ((marking A).1, (r:ℂ) * (marking A).2) := by
  obtain ⟨⟨u, t⟩, rfl⟩ := onto_lines A; simp [scale_read, marking_read, mul_assoc]

lemma scale_continuous : Continuous (fun z : ℝ × Lines => scaleOffset z.1 z.2) := by
  apply marking_embedding.isEmbedding.continuous_iff.mpr
  simp only [comp_def, scale_coordinates]
  exact (marking_embedding.continuous.fst.comp continuous_snd).prodMk
    ((Complex.continuous_ofReal.comp continuous_fst).mul
      (marking_embedding.continuous.snd.comp continuous_snd))

def throughOrigin : C(Lines, Lines) := ⟨scaleOffset 0, scale_continuous.comp
  (continuous_const.prodMk continuous_id)⟩

lemma origin_range : range throughOrigin = {A : Lines | (0 : ℂ) ∈ A.val} := by
  ext A; obtain ⟨⟨u, t⟩, rfl⟩ := onto_lines A; constructor
  · rintro ⟨B, e⟩; obtain ⟨⟨v, s⟩, rfl⟩ := onto_lines B
    rw [← e]; change (0 : ℂ) ∈ (scaleOffset 0 (normalLine (v, s))).val
    rw [scale_read, incidence]; simp
  · intro h; have ht : 0 = t := by simpa using (incidence ..).mp h
    exact ⟨normalLine (u, t), by change scaleOffset 0 _ = _; simp [scale_read, ← ht]⟩

/-- **Plane lines strongly deform onto the lines through the origin by parallel translation.**
At time $s$ the line with data $(u,t)$ moves to the parallel line with data $(u,(1-s)t)$.
At time one the image is the lines through the origin, all of which stay fixed throughout.

Source: Derived here for the identifications posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§23, Problem 23.1(a, b), printed p. 128. -/
def deformation :
    (ContinuousMap.id Lines).HomotopyRel throughOrigin {A : Lines | (0 : ℂ) ∈ A.val} where
  toFun p := scaleOffset (1 - p.1.val) p.2
  continuous_toFun := scale_continuous.comp
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  map_zero_left := by intro A; obtain ⟨⟨u, t⟩, rfl⟩ := onto_lines A; simp [scale_read]
  map_one_left := by
    intro A; change scaleOffset (1 - (1 : unitInterval).val) A = scaleOffset 0 A; simp
  prop' := by
    intro s A h; obtain ⟨⟨u, t⟩, rfl⟩ := onto_lines A
    have ht : 0 = t := by simpa using (incidence u t 0).mp h
    simp [scale_read, ← ht]

lemma deformation_read (s : unitInterval) (u : Circle) (t : ℝ) :
    deformation (s, normalLine (u, t)) = normalLine (u, (1 - s.val) * t) := scale_read ..

end Topology.AffineLineSpace
