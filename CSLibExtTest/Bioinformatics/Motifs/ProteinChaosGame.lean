/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Motifs.ProteinChaosGame
import Mathlib.Tactic.FinCases

/-! # Examples of the three-dimensional chaos game representation of proteins -/

@[expose] public section

namespace Cslib.Bioinformatics.Motifs.ProteinChaosGame

open Metric AminoAcid

-- The first five amino acids `MKLIT` of kininogen-1, the example of the source's Figure 2.
private def mklit : Fin 5 → AminoAcid := ![M, K, L, I, T]

-- Exact coordinates: the vertex of `G` is `X₀ + (1 / φ, φ, 0) / √3`.
private theorem vertex_G :
    vertex G = center + (√3)⁻¹ • !₂[(√5 - 1) / 2, (√5 + 1) / 2, 0] := rfl

private theorem cgrPoint_mklit_zero : cgrPoint mklit 0 = center := cgrPoint_zero mklit

private theorem cgrPoint_mklit_one :
    cgrPoint mklit 1 = (1 - contraction) • vertex M + contraction • center :=
  cgrPoint_succ mklit 0

private theorem cgrPoint_mklit_two :
    cgrPoint mklit 2 = (1 - contraction) • vertex K +
      contraction • ((1 - contraction) • vertex M + contraction • center) :=
  cgrPoint_succ mklit 1

-- The fifth point lies in the ball of `T`, and the second in the ball of the dipeptide `MK`.
private theorem cgrPoint_mklit_five : cgrPoint mklit 5 ∈ aminoBall T :=
  cgrPoint_mem_aminoBall mklit 4

private theorem cgrPoint_mklit_MK : cgrPoint mklit ⟨2, by omega⟩ ∈ dipeptideBall M K := by
  have h := cgrPoint_mem_dipeptideBall mklit 0 (by omega)
  have hM : mklit ⟨0, by omega⟩ = M := rfl
  have hK : mklit ⟨0 + 1, by omega⟩ = K := rfl
  rw [hM, hK] at h
  exact h

open scoped Classical in
-- Counting points: one point of `MKLIT` lies in the ball of `L`, one in the ball of the dipeptide
-- `KL`, and none in the ball of `LK`, as the dipeptides are read in order.
private theorem count_L :
    (Finset.univ.filter fun n : Fin 6 => cgrPoint mklit n ∈ aminoBall L).card = 1 := by
  rw [card_cgrPoint_mem_aminoBall, Finset.filter_congr_decidable]
  decide

open scoped Classical in
private theorem count_KL :
    (Finset.univ.filter fun n : Fin 6 => cgrPoint mklit n ∈ dipeptideBall K L).card = 1 := by
  rw [card_cgrPoint_mem_dipeptideBall, Finset.filter_congr_decidable]
  decide

open scoped Classical in
private theorem count_LK :
    (Finset.univ.filter fun n : Fin 6 => cgrPoint mklit n ∈ dipeptideBall L K).card = 0 := by
  rw [card_cgrPoint_mem_dipeptideBall, Finset.filter_congr_decidable]
  decide

-- `GL` and `LG` have different second points, and the point of `MK` is no point of `MKLIT` at
-- another cut.
private theorem GL_ne_LG : cgrPoint ![G, L] 2 ≠ cgrPoint ![L, G] 2 := by
  intro h
  have := (eq_of_cgrPoint_eq _ _ _ _ h).2 0 (by norm_num) (by norm_num)
  exact absurd this (by decide)

private theorem MK_ne_MKL : cgrPoint mklit 2 ≠ cgrPoint mklit 3 := by
  intro h
  have := (eq_of_cgrPoint_eq _ _ _ _ h).1
  simp at this

-- The vertex of `G` lies on the boundary of its own ball, where that ball touches `B`.
private theorem vertex_mem_aminoBall : vertex G ∈ aminoBall G := by
  have h := (aminoBall_inscribed G).2
  exact (Set.mem_of_mem_inter_left (h.symm ▸ Set.mem_singleton (vertex G) :
    vertex G ∈ aminoBall G ∩ frontier (closedBall center 1)))

-- `G` and `Q` are adjacent: their vertices are at the edge length, so their balls are tangent.
private theorem dist_G_Q : dist (vertex G) (vertex Q) = edgeLength := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5' : 1 < √5 := by nlinarith [Real.sqrt_nonneg 5]
  have h3' : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [vertex, center, offset, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.dist_eq]
  norm_num
  rw [edgeLength, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  field_simp
  nlinarith

private theorem tangent_G_Q : ∃ x, aminoBall G ∩ aminoBall Q = {x} :=
  aminoBall_inter_aminoBall dist_G_Q

end Cslib.Bioinformatics.Motifs.ProteinChaosGame
