/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.LoopFlippingSymmetries
public import MathlibExt.Topology.Knot.PLAmbientIsotopy

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polygonal loop-flipping templates

This module begins a geometric realization of the closed templates in Flapan--He--Wong,
“Topological descriptions of protein folding,” SI Appendix, Proposition 1. The first realization
is the concrete move in Figure S24 from `RR(+, 0, 0)` to `RL(+, 0, -1)`. Its vertices follow the
colored source template: the red hook occupies the shallow depth band, the green hook the deep
band, the black arc carries the bottom crossing, and the blue closing arc lies in the projection
plane.

The two polylines below are explicit geometric objects. Simplicity and the ambient shear between
them are proved from their coordinates; neither is supplied as an assumed isotopy witness.
-/

@[expose] public section

namespace Domains.Biology.Biophysics.LoopFlippingSymmetries.TemplateGeometry

open AffineMap
open MathlibExt.Topology.ConwayKnotShared.KnotTheory

abbrev IntPoint := ℤ × ℤ × ℤ

/-- The 34 vertices of the closed `RR(+, 0, 0)` template, with coordinates doubled.

Source: derived here. -/
def rrVertices : List IntPoint :=
  [(10, -12, 0), (2, -8, -2), (-4, -5, -2), (-6, -4, 0),
   (-6, 0, 0), (-6, 8, -2), (-6, 14, -2), (-2, 14, 2), (-2, 8, 2), (-2, 0, 0),
   (-2, -2, 0), (2, -2, 0), (2, 0, 0),
   (2, 2, -6), (2, 4, -6), (2, 6, -6), (2, 16, -6), (2, 17, -5),
   (4, 17, -3), (4, 18, 3), (6, 18, 5),
   (6, 17, 6), (6, 6, 6), (6, 4, 6), (6, 2, 6), (6, 0, 0),
   (6, -4, 0), (2, -5, 2), (-6, -7, 2), (-10, -8, 0),
   (-14, -8, 0), (-14, 10, 0), (14, 10, 0), (14, -12, 0)]

noncomputable def toR3 (p : IntPoint) : R3 :=
  BraidClosure.mkR3 ((p.1 : ℝ) / 2) ((p.2.1 : ℝ) / 2) ((p.2.2 : ℝ) / 2)

@[simp] theorem toR3_eq_vector (p : IntPoint) :
    toR3 p = WithLp.toLp 2 ![(p.1 : ℝ) / 2, (p.2.1 : ℝ) / 2, (p.2.2 : ℝ) / 2] := by
  ext i
  fin_cases i <;> simp [toR3, BraidClosure.mkR3, PiLp.toLp_apply]

/-- Explicit source-shaped closed template for `RR(+, 0, 0)`.

Source: Erica Flapan, Adam He and Helen Wong, “Topological descriptions of protein folding”,
Proc. Natl. Acad. Sci. USA 116 (2019), 9360–9369, DOI: 10.1073/pnas.1808312116, Supplementary
Fig. S3. Exact rational polygonal coordinates are derived here. -/
noncomputable def rrPosZeroZero : PLKnot where
  vertices := rrVertices.map toR3
  three_le := by decide

private def dot (n p : IntPoint) : ℤ :=
  n.1 * p.1 + n.2.1 * p.2.1 + n.2.2 * p.2.2

-- These three projections separate all pairs of half-open edges in the 34-vertex template.
private def directions : List IntPoint := [(8, 1, 0), (1, -8, 0), (0, 1, 2)]

private def before (a b c d : ℤ) : Bool :=
  decide (max a b < min c d ∨ max a b = min c d ∧ (a < b ∨ d < c))

abbrev Edge := Fin rrVertices.length

def finish (i : Edge) : Edge :=
  ⟨(i.val + 1) % rrVertices.length, Nat.mod_lt _ (by decide)⟩

private def edgeOK (i j : Edge) : Bool :=
  let a := rrVertices[i.val]
  let b := rrVertices[(finish i).val]
  let c := rrVertices[j.val]
  let d := rrVertices[(finish j).val]
  if i = j then
    directions.any fun n => decide (dot n a ≠ dot n b)
  else
    directions.any fun n =>
      before (dot n a) (dot n b) (dot n c) (dot n d) ||
      before (dot n c) (dot n d) (dot n a) (dot n b)

set_option maxRecDepth 4096 in
private theorem edges_checked :
    (List.finRange rrVertices.length).all
      (fun i => (List.finRange rrVertices.length).all (edgeOK i)) = true := by
  decide +kernel

private theorem edgeOK_eq_true (i j : Edge) : edgeOK i j = true :=
  List.all_eq_true.mp (List.all_eq_true.mp edges_checked i (List.mem_finRange i))
    j (List.mem_finRange j)

private def project (n : IntPoint) (v : R3) : ℝ :=
  2 * ((n.1 : ℝ) * v 0 + (n.2.1 : ℝ) * v 1 + (n.2.2 : ℝ) * v 2)

private theorem project_toR3 (n p : IntPoint) : project n (toR3 p) = (dot n p : ℝ) := by
  simp [project, toR3, BraidClosure.mkR3, dot, PiLp.toLp_apply]
  ring

private theorem project_lineMap (n : IntPoint) (a b : R3) (t : ℝ) :
    project n (lineMap a b t) = lineMap (project n a) (project n b) t := by
  simp only [project, lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem lineMap_lt_of_before {a b c d : ℤ} {u v : ℝ}
    (hu : u ∈ Set.Ico (0 : ℝ) 1) (hv : v ∈ Set.Ico (0 : ℝ) 1)
    (h : before a b c d = true) :
    lineMap (a : ℝ) (b : ℝ) u < lineMap (c : ℝ) (d : ℝ) v := by
  have upper : lineMap (a : ℝ) (b : ℝ) u ≤ (↑(max a b) : ℝ) := calc
    lineMap (a : ℝ) (b : ℝ) u ≤ lineMap (↑(max a b) : ℝ) (↑(max a b) : ℝ) u :=
      lineMap_mono_endpoints (by exact_mod_cast le_max_left a b)
        (by exact_mod_cast le_max_right a b) hu.1 hu.2.le
    _ = _ := lineMap_same_apply _ _
  have lower : (↑(min c d) : ℝ) ≤ lineMap (c : ℝ) (d : ℝ) v := calc
    (↑(min c d) : ℝ) = lineMap (↑(min c d) : ℝ) (↑(min c d) : ℝ) v :=
      (lineMap_same_apply _ _).symm
    _ ≤ _ := lineMap_mono_endpoints (by exact_mod_cast min_le_left c d)
      (by exact_mod_cast min_le_right c d) hv.1 hv.2.le
  rcases of_decide_eq_true h with hgap | ⟨htouch, hab | hdc⟩
  · exact upper.trans_lt ((Int.cast_lt.mpr hgap).trans_le lower)
  · have hlt := (lineMap_lt_right_iff_lt (E := ℝ) hu.2).mpr (Int.cast_lt.mpr hab)
    rw [max_eq_right hab.le] at htouch
    exact hlt.trans_le ((Int.cast_inj.mpr htouch : (b : ℝ) = ↑(min c d)).le.trans lower)
  · have hlt := (right_lt_lineMap_iff_lt (E := ℝ) hv.2).mpr (Int.cast_lt.mpr hdc)
    rw [min_eq_right hdc.le] at htouch
    exact (upper.trans (Int.cast_inj.mpr htouch : (↑(max a b) : ℝ) = (d : ℝ)).le).trans_lt hlt

private theorem edge_parameters_eq {i j : Edge} {u v : ℝ}
    (hu : u ∈ Set.Ico (0 : ℝ) 1) (hv : v ∈ Set.Ico (0 : ℝ) 1)
    (h : lineMap (toR3 rrVertices[i.val]) (toR3 rrVertices[(finish i).val]) u =
      lineMap (toR3 rrVertices[j.val]) (toR3 rrVertices[(finish j).val]) v) :
    i = j ∧ u = v := by
  have checked := edgeOK_eq_true i j
  by_cases hij : i = j
  · subst j
    simp only [edgeOK] at checked
    obtain ⟨n, _, hn⟩ := List.any_eq_true.mp checked
    have hne : toR3 rrVertices[i.val] ≠ toR3 rrVertices[(finish i).val] := by
      intro he
      have hp := congrArg (project n) he
      simp only [project_toR3, Int.cast_inj] at hp
      exact of_decide_eq_true hn hp
    exact ⟨rfl, lineMap_injective ℝ hne h⟩
  · simp only [edgeOK, ite_eq_right hij] at checked
    obtain ⟨n, _, hn⟩ := List.any_eq_true.mp checked
    have hp := congrArg (project n) h
    simp only [project_lineMap, project_toR3] at hp
    rcases Bool.or_eq_true_iff.mp hn with hbefore | hbefore
    · exact ((lineMap_lt_of_before hu hv hbefore).ne hp).elim
    · exact ((lineMap_lt_of_before hv hu hbefore).ne hp.symm).elim

theorem plCurve_eq_lineMap {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) (rrVertices.length : ℝ)) :
    ∃ i : Edge, ∃ u ∈ Set.Ico (0 : ℝ) 1, t = (i.val : ℝ) + u ∧
      plCurve rrPosZeroZero.vertices t =
        lineMap (toR3 rrVertices[i.val]) (toR3 rrVertices[(finish i).val]) u := by
  have hn : 0 < (rrVertices.length : ℝ) := ht.1.trans_lt ht.2
  have hn' : rrVertices.length ≠ 0 := by exact_mod_cast hn.ne'
  have hquot : Int.floor (t / (rrVertices.length : ℝ)) = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht.1 hn.le, (div_lt_one hn).mpr ht.2⟩
  let k := (Int.floor t).toNat
  have hkcast : (k : ℝ) = (Int.floor t : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.floor_nonneg.mpr ht.1)]
  have hkt : (k : ℝ) ≤ t := hkcast.le.trans (Int.floor_le t)
  have hk : k < rrVertices.length := by exact_mod_cast hkt.trans_lt ht.2
  refine ⟨⟨k, hk⟩, t - k, ⟨sub_nonneg.mpr hkt, ?_⟩, by simp, ?_⟩
  · rw [sub_lt_iff_lt_add, hkcast, add_comm]
    exact Int.lt_floor_add_one t
  · simp only [rrPosZeroZero, plCurve, List.length_map, dite_eq_right hn', hquot,
      Int.cast_zero, mul_zero, sub_zero, lineMap_apply_module, List.getElem_map, finish,
      Nat.mod_eq_of_lt hk, k]

/-- The 34-vertex `RR(+, 0, 0)` template is an embedded closed polygonal knot.

Source: derived here. -/
theorem rrPosZeroZero_isSimple : rrPosZeroZero.IsSimple := by
  intro s t hs ht heq
  change s ∈ Set.Ico (0 : ℝ) (rrVertices.length : ℝ) at hs
  change t ∈ Set.Ico (0 : ℝ) (rrVertices.length : ℝ) at ht
  obtain ⟨i, u, hu, hs, hi⟩ := plCurve_eq_lineMap hs
  obtain ⟨j, v, hv, ht, hj⟩ := plCurve_eq_lineMap ht
  obtain ⟨rfl, rfl⟩ := edge_parameters_eq hu hv (hi.symm.trans (heq.trans hj))
  exact hs.trans ht.symm

/-- Clamp a real number to a closed interval.

Source: derived here. -/
def clamp (lo hi x : ℝ) : ℝ := max lo (min hi x)

/-- Height cutoff for the Figure S24 hook shear.

Source: derived here. -/
def hookBeta (y : ℝ) : ℝ := clamp 0 1 (y - 2)

/-- Odd depth cutoff which fixes the shallow red band and acts on the deep green band.

Source: derived here. -/
noncomputable def hookSigma (z : ℝ) : ℝ :=
  clamp (-(5 / 2)) (5 / 2) z - clamp (-(3 / 2)) (3 / 2) z

/-- Horizontal displacement in the Figure S24 hook turn.

Source: derived here. -/
noncomputable def hookDisplacement (p : ℝ × ℝ) : ℝ := -2 * hookBeta p.1 * hookSigma p.2

private theorem continuous_clamp (lo hi : ℝ) : Continuous (clamp lo hi) := by
  unfold clamp
  fun_prop

theorem continuous_hookDisplacement : Continuous hookDisplacement := by
  exact (continuous_const.mul ((continuous_clamp 0 1).comp
      (continuous_fst.sub continuous_const))).mul
    (((continuous_clamp (-(5 / 2)) (5 / 2)).sub
      (continuous_clamp (-(3 / 2)) (3 / 2))).comp continuous_snd)

private theorem hookBeta_eq_zero {y : ℝ} (h : y ≤ 2) : hookBeta y = 0 := by
  rw [hookBeta, clamp, min_eq_right (by linarith), max_eq_left (by linarith)]

private theorem hookBeta_eq_one {y : ℝ} (h : 3 ≤ y) : hookBeta y = 1 := by
  rw [hookBeta, clamp, min_eq_left (by linarith), max_eq_right (by norm_num)]

private theorem hookBeta_eq_sub {y : ℝ} (h₀ : 2 ≤ y) (h₁ : y ≤ 3) :
    hookBeta y = y - 2 := by
  rw [hookBeta, clamp, min_eq_right (by linarith), max_eq_right (by linarith)]

private theorem hookSigma_eq_zero {z : ℝ} (h₀ : -(3 / 2) ≤ z) (h₁ : z ≤ 3 / 2) :
    hookSigma z = 0 := by
  rw [hookSigma, clamp, clamp, min_eq_right (by linarith), max_eq_right (by linarith),
    min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

private theorem hookSigma_eq_neg_one {z : ℝ} (h : z ≤ -(5 / 2)) : hookSigma z = -1 := by
  rw [hookSigma, clamp, clamp, min_eq_right (by linarith), max_eq_left (by linarith),
    min_eq_right (by linarith), max_eq_left (by linarith)]
  ring

private theorem hookSigma_eq_neg_ramp {z : ℝ} (h₀ : -(5 / 2) ≤ z)
    (h₁ : z ≤ -(3 / 2)) : hookSigma z = z + 3 / 2 := by
  rw [hookSigma, clamp, clamp, min_eq_right (by linarith), max_eq_right h₀,
    min_eq_right (by linarith), max_eq_left h₁]
  ring

private theorem hookSigma_eq_pos_ramp {z : ℝ} (h₀ : 3 / 2 ≤ z) (h₁ : z ≤ 5 / 2) :
    hookSigma z = z - 3 / 2 := by
  rw [hookSigma, clamp, clamp, min_eq_right h₁, max_eq_right (by linarith),
    min_eq_left h₀, max_eq_right (by linarith)]

private theorem hookSigma_eq_one {z : ℝ} (h : 5 / 2 ≤ z) : hookSigma z = 1 := by
  rw [hookSigma, clamp, clamp, min_eq_left h, max_eq_right (by linarith),
    min_eq_left (by linarith), max_eq_right (by linarith)]
  ring

/-- The explicit ambient shear turning the right-hand `R` loop of the special template into `L`.

Source: derived here. -/
noncomputable def hookTurn : TopAmbientIsotopy :=
  TopAmbientIsotopy.horizontalShear hookDisplacement continuous_hookDisplacement

/-- The 34 vertices of `RL(+, 0, -1)`, with coordinates doubled.

Source: derived here. -/
def rlVertices : List IntPoint :=
  [(10, -12, 0), (2, -8, -2), (-4, -5, -2), (-6, -4, 0),
   (-6, 0, 0), (-6, 8, -2), (-6, 14, -2), (-2, 14, 2), (-2, 8, 2), (-2, 0, 0),
   (-2, -2, 0), (2, -2, 0), (2, 0, 0),
   (2, 2, -6), (2, 4, -6), (6, 6, -6), (6, 16, -6), (6, 17, -5),
   (4, 17, -3), (4, 18, 3), (2, 18, 5),
   (2, 17, 6), (2, 6, 6), (6, 4, 6), (6, 2, 6), (6, 0, 0),
   (6, -4, 0), (2, -5, 2), (-6, -7, 2), (-10, -8, 0),
   (-14, -8, 0), (-14, 10, 0), (14, 10, 0), (14, -12, 0)]

/-- Explicit source-shaped closed template for `RL(+, 0, -1)`.

Source: Erica Flapan, Adam He and Helen Wong, “Topological descriptions of protein folding”,
Proc. Natl. Acad. Sci. USA 116 (2019), 9360–9369, DOI: 10.1073/pnas.1808312116, SI Appendix
Fig. S24 (the `RL(+, a, b - 1)` template at `a = b = 0`), p. 10. Exact rational polygonal
coordinates are derived here. -/
noncomputable def rlPosZeroNegOne : PLKnot where
  vertices := rlVertices.map toR3
  three_le := by decide

set_option maxHeartbeats 2000000 in
-- The 34 finite edge cases expand the piecewise-linear cutoffs at their rational breakpoints.
theorem hookTurn_lineMap (i : Edge) (u : ℝ) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    hookTurn.H 1
        (lineMap (toR3 rrVertices[i.val]) (toR3 rrVertices[(finish i).val]) u) =
      lineMap (hookTurn.H 1 (toR3 rrVertices[i.val]))
        (hookTurn.H 1 (toR3 rrVertices[(finish i).val])) u := by
  rcases hu with ⟨hu0, hu1⟩
  fin_cases i <;> ext j <;> fin_cases j <;>
    norm_num [rrVertices, finish, hookTurn, TopAmbientIsotopy.horizontalShear,
      horizontalShearMap, hookDisplacement, hookBeta, hookSigma, clamp, toR3_eq_vector,
      lineMap_apply_module, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      min_def, max_def] <;>
    split_ifs <;> (try simp only [not_le] at *) <;> (repeat' intro) <;>
      ring_nf at * <;> linarith

private theorem hookTurn_vertices :
    rrPosZeroZero.vertices.map (hookTurn.H 1) = rlPosZeroNegOne.vertices := by
  simp only [rrPosZeroZero, rlPosZeroNegOne, rrVertices, rlVertices, List.map_cons,
    List.map_nil, List.cons.injEq, and_true]
  repeat' apply And.intro
  all_goals ext i
  all_goals fin_cases i <;>
    norm_num [hookTurn, TopAmbientIsotopy.horizontalShear, horizontalShearMap,
      hookDisplacement, hookBeta, hookSigma, clamp, toR3_eq_vector, PiLp.toLp_apply]

theorem hookTurn_vertex (i : Edge) :
    hookTurn.H 1 (toR3 rrVertices[i.val]) = toR3 rlVertices[i.val] := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    norm_num [rrVertices, rlVertices, hookTurn, TopAmbientIsotopy.horizontalShear,
      horizontalShearMap, hookDisplacement, hookBeta, hookSigma, clamp, toR3_eq_vector,
      PiLp.toLp_apply]

end Domains.Biology.Biophysics.LoopFlippingSymmetries.TemplateGeometry
