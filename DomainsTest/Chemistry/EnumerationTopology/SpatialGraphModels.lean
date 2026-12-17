/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.EnumerationTopology.SpatialGraphModels
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Polygonal spatial graph tests

The constant path is polygonal; the one-vertex graph has a polygonal embedding at the origin
whose image is the origin; the reflection in the plane $z = 0$ is orientation-reversing and makes
that embedding achiral with labelled vertices. Constant arcs have Gauss linking integral $0$;
darts, edge-cycle images and linking integrals are computed on small lists; the planar unit
circle contains $(1, 0, 0)$ and is unknotted; the Möbius ladder $M_3$ has the side $v_0 v_1$ and
the rung $v_0 v_3$ but not $v_0 v_2$; and the loop of the embedding of the empty ladder is empty.
-/

@[expose] public section

namespace DomainsTest.Chemistry.EnumerationTopology.SpatialGraphModels

open Domains.Chemistry.EnumerationTopology
open MathlibExt.Topology.ConwayKnotShared.KnotTheory (R3 reflectZ)

/-- The constant path at the origin is polygonal. -/
example : IsPolygonalPath (fun _ : ℝ => (0 : R3)) :=
  ⟨0, ![0, 1], rfl, rfl, by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    simp, fun _ _ _ => by simp⟩

/-- The embedding of the one-vertex graph at the origin. -/
private noncomputable def originEmbedding : SpatialGraph (⊥ : SimpleGraph (Fin 1)) where
  vertex := fun _ => 0
  arc := fun _ _ _ => 0
  vertex_injective := fun a b _ => Subsingleton.elim a b
  arc_polygonal := fun _ _ h => absurd h (by simp)
  arc_zero := fun _ _ h => absurd h (by simp)
  arc_one := fun _ _ h => absurd h (by simp)
  arc_symm := fun _ _ h => absurd h (by simp)
  arc_injOn := fun _ _ h => absurd h (by simp)
  arc_avoids_vertices := fun _ _ h => absurd h (by simp)
  arc_disjoint := fun _ _ _ _ h => absurd h (by simp)

private theorem originEmbedding_image : originEmbedding.image = {0} := by
  ext x
  constructor
  · rintro (⟨_, rfl⟩ | hx)
    · exact rfl
    · simp only [Set.mem_iUnion] at hx
      obtain ⟨_, _, h, _⟩ := hx
      exact absurd h (by simp)
  · rintro rfl
    exact Or.inl ⟨0, rfl⟩

example : (0 : R3) ∈ originEmbedding.image := by rw [originEmbedding_image]; exact rfl

private theorem reflectZ_reflectZ (p : R3) : reflectZ (reflectZ p) = p := by
  ext i
  by_cases h : i = 2 <;> simp [reflectZ, h]

private theorem reflectZ_zero : reflectZ 0 = 0 := by
  ext i
  simp [reflectZ]

private theorem continuous_reflectZ : Continuous reflectZ := by
  unfold reflectZ
  refine (PiLp.continuous_toLp _ _).comp (continuous_pi fun i => ?_)
  split_ifs <;> fun_prop

/-- The reflection in the plane $z = 0$ as a homeomorphism. -/
private noncomputable def reflectHomeo : R3 ≃ₜ R3 where
  toFun := reflectZ
  invFun := reflectZ
  left_inv := reflectZ_reflectZ
  right_inv := reflectZ_reflectZ
  continuous_toFun := continuous_reflectZ
  continuous_invFun := continuous_reflectZ

private theorem reflectHomeo_isOrientationReversing : IsOrientationReversing reflectHomeo :=
  ⟨fun _ => reflectHomeo, (reflectHomeo.continuous.comp continuous_snd).continuousOn,
    (reflectHomeo.symm.continuous.comp continuous_snd).continuousOn, fun _ => rfl,
    fun _ => rfl⟩

/-- The embedding of the one-vertex graph is achiral with labelled vertices. -/
example : originEmbedding.IsAchiralLabeled :=
  ⟨reflectHomeo, reflectHomeo_isOrientationReversing, by
    rw [originEmbedding_image, Set.image_singleton]
    show ({reflectZ 0} : Set R3) = {0}
    rw [reflectZ_zero], fun _ => show reflectZ 0 = 0 from reflectZ_zero⟩

/-- Constant arcs have Gauss linking integral zero. -/
example : gaussLinkingIntegral (fun _ => (0 : R3)) (fun _ => 0) = 0 := by
  simp [gaussLinkingIntegral]

example : cycleDarts [(0 : Fin 3), 1, 2] = [(0, 1), (1, 2), (2, 0)] := by
  rfl

example : cycleDarts ([] : List (Fin 3)) = [] := rfl

example : originEmbedding.cycleLinking [] [] = 0 := by
  simp [SpatialGraph.cycleLinking, cycleDarts]

example : originEmbedding.cycleImage [] = ∅ := by
  simp [SpatialGraph.cycleImage, cycleDarts]

example : (0 : R3) ∈ originEmbedding.cycleImage [0] :=
  Set.mem_iUnion₂.2 ⟨(0, 0), by decide, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩

example : (WithLp.toLp 2 ![1, 0, 0] : R3) ∈ unitCircleXY := by
  simp [unitCircleXY]

example : IsUnknottedCurve unitCircleXY := ⟨Homeomorph.refl R3, by simp⟩

example : (mobiusLadder 3).Adj ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ := by
  rw [mobiusLadder, SimpleGraph.fromRel_adj]
  decide

example : (mobiusLadder 3).Adj ⟨0, by norm_num⟩ ⟨3, by norm_num⟩ := by
  rw [mobiusLadder, SimpleGraph.fromRel_adj]
  decide

example : ¬ (mobiusLadder 3).Adj ⟨0, by norm_num⟩ ⟨2, by norm_num⟩ := by
  rw [mobiusLadder, SimpleGraph.fromRel_adj]
  decide

/-- The embedding of the Möbius ladder with no vertices. -/
private noncomputable def emptyLadder : SpatialGraph (mobiusLadder 0) where
  vertex := fun v => v.elim0
  arc := fun v => v.elim0
  vertex_injective := fun v => v.elim0
  arc_polygonal := fun v => v.elim0
  arc_zero := fun v => v.elim0
  arc_one := fun v => v.elim0
  arc_symm := fun v => v.elim0
  arc_injOn := fun v => v.elim0
  arc_avoids_vertices := fun v => v.elim0
  arc_disjoint := fun v => v.elim0

example : loopImage emptyLadder = ∅ := by
  ext x
  simp only [loopImage, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
  rintro ⟨i, _⟩
  exact i.elim0

end DomainsTest.Chemistry.EnumerationTopology.SpatialGraphModels
