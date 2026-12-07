/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RayIntersectionCliqueDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : RayIntersectionCliqueInstance) :
    rayIntersectionCliqueDec (bitEncode i) = true ↔
      WellFormed i ∧ RayIntersectionCliqueFeasible i := by
  simp [rayIntersectionCliqueDec, bitDecode_bitEncode]

/-- A pair of rays whose point sets meet spans a clique of size `2`. -/
private theorem feasible_pair (ρ σ : Ray) (K : ℕ) (hK : K ≤ 2)
    (h : (rayPoints ρ ∩ rayPoints σ).Nonempty) : RayIntersectionCliqueFeasible ([ρ, σ], K) := by
  refine ⟨Finset.univ, by simpa using hK, ?_⟩
  intro x _ y _ hxy
  rw [Graph, SimpleGraph.fromRel_adj]
  refine ⟨hxy, ?_⟩
  fin_cases x <;> fin_cases y
  · exact absurd rfl hxy
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd rfl hxy

/-- A pair of disjoint rays has no clique of size `2`. -/
private theorem not_feasible_pair (ρ σ : Ray) (h : rayPoints ρ ∩ rayPoints σ = ∅) :
    ¬ RayIntersectionCliqueFeasible ([ρ, σ], 2) := by
  rintro ⟨S, hS, hc⟩
  have hu : S = Finset.univ :=
    Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) (by simpa using hS))
  have hadj := hc (by simp [hu] : (0 : Fin 2) ∈ (S : Set (Fin 2)))
    (by simp [hu] : (1 : Fin 2) ∈ (S : Set (Fin 2))) (by simp)
  rw [Graph, SimpleGraph.fromRel_adj] at hadj
  rcases hadj.2 with h' | h'
  · exact h'.ne_empty h
  · exact h'.ne_empty (by rw [Set.inter_comm]; exact h)

/-- A ray with direction `(0, 0)` is the single point at its origin. -/
example (x y : ℕ × ℕ) :
    rayPoints ((x, y), ((0, 0), (0, 0))) = {((toInt x : ℝ), (toInt y : ℝ))} := by
  ext p
  simp only [rayPoints, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, -, rfl⟩
    simp [toInt]
  · rintro rfl
    exact ⟨1, one_pos, by simp [toInt]⟩

/-- A ray with a nonzero direction does not contain its origin. -/
example (x y d e : ℕ × ℕ) (h : toInt d ≠ 0 ∨ toInt e ≠ 0) :
    ((toInt x : ℝ), (toInt y : ℝ)) ∉ rayPoints ((x, y), (d, e)) := by
  rintro ⟨t, ht, he⟩
  simp only [Prod.ext_iff] at he
  rcases h with h | h
  · have h0 : t * (toInt d : ℝ) = 0 := by linarith [he.1]
    rcases mul_eq_zero.1 h0 with h1 | h1
    · linarith
    · exact h (by exact_mod_cast h1)
  · have h0 : t * (toInt e : ℝ) = 0 := by linarith [he.2]
    rcases mul_eq_zero.1 h0 with h1 | h1
    · linarith
    · exact h (by exact_mod_cast h1)

/-- The ray from `(0, 0)` in direction `(1, 1)`. -/
private abbrev up : Ray := (((0, 0), (0, 0)), ((1, 0), (1, 0)))

/-- The ray from `(2, 0)` in direction `(-1, 1)`. -/
private abbrev back : Ray := (((2, 0), (0, 0)), ((0, 1), (1, 0)))

/-- The ray from `(0, 0)` in direction `(1, 0)`. -/
private abbrev horiz : Ray := (((0, 0), (0, 0)), ((1, 0), (0, 0)))

/-- The ray from `(0, 1)` in direction `(1, 0)`. -/
private abbrev horiz' : Ray := (((0, 0), (1, 0)), ((1, 0), (0, 0)))

/-- The rays `up` and `back` cross at `(1, 1)`. -/
private theorem up_back : (rayPoints up ∩ rayPoints back).Nonempty :=
  ⟨(1, 1), ⟨1, one_pos, by norm_num [toInt]⟩, ⟨1, one_pos, by norm_num [toInt]⟩⟩

/-- Two crossing rays with distinct point sets form a clique of size `2`: accepted with
`K = 2`. -/
example : rayIntersectionCliqueDec (bitEncode (([up, back], 2) : RayIntersectionCliqueInstance)) =
    true := by
  have hne : rayPoints up ≠ rayPoints back := by
    intro h
    have hm : ((2 : ℝ), (2 : ℝ)) ∈ rayPoints back := h ▸ ⟨2, two_pos, by norm_num [toInt]⟩
    obtain ⟨t, -, he⟩ := hm
    simp only [Prod.ext_iff] at he
    norm_num [toInt] at he
    linarith [he.1, he.2]
  have hw : WellFormed (([up, back], 2) : RayIntersectionCliqueInstance) :=
    ⟨by decide, by simpa using hne, by decide, by decide⟩
  simp [rayIntersectionCliqueDec, bitDecode_bitEncode, hw, feasible_pair up back 2 le_rfl up_back]

/-- Two parallel horizontal rays never meet: the well-formed instance is rejected with
`K = 2`. -/
example : WellFormed (([horiz, horiz'], 2) : RayIntersectionCliqueInstance) ∧
    rayIntersectionCliqueDec
      (bitEncode (([horiz, horiz'], 2) : RayIntersectionCliqueInstance)) = false := by
  have h : rayPoints horiz ∩ rayPoints horiz' = ∅ := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨t, -, rfl⟩ ⟨s, -, he⟩
    simp only [Prod.ext_iff] at he
    norm_num [toInt] at he
  have hne : rayPoints horiz ≠ rayPoints horiz' := fun e => by
    have hm : ((1 : ℝ), (0 : ℝ)) ∈ rayPoints horiz := ⟨1, one_pos, by norm_num [toInt]⟩
    rw [e] at hm
    exact (Set.eq_empty_iff_forall_notMem.1 h) _ ⟨by rw [e]; exact hm, hm⟩
  exact ⟨⟨by decide, by simpa using hne, by decide, by decide⟩,
    by simp [rayIntersectionCliqueDec, bitDecode_bitEncode, not_feasible_pair _ _ h]⟩

/-- The ray at `(0, 0)` with direction `(0, 0)` is the origin, which the ray from `(-1, 0)` in
direction `(1, 0)` passes: a clique of size `2`, but a zero direction is malformed. -/
example : RayIntersectionCliqueFeasible
      (([(((0, 0), (0, 0)), ((0, 0), (0, 0))), (((0, 1), (0, 0)), ((1, 0), (0, 0)))], 2) :
        RayIntersectionCliqueInstance) ∧
    rayIntersectionCliqueDec (bitEncode
      (([(((0, 0), (0, 0)), ((0, 0), (0, 0))), (((0, 1), (0, 0)), ((1, 0), (0, 0)))], 2) :
        RayIntersectionCliqueInstance)) = false := by
  have hw : ¬ WellFormed
      (([(((0, 0), (0, 0)), ((0, 0), (0, 0))), (((0, 1), (0, 0)), ((1, 0), (0, 0)))], 2) :
        RayIntersectionCliqueInstance) := fun h => by
    have := h.1 _ (List.mem_cons_self ..)
    norm_num [toInt] at this
  exact ⟨feasible_pair _ _ 2 le_rfl
      ⟨(0, 0), ⟨1, one_pos, by norm_num [toInt]⟩, ⟨1, one_pos, by norm_num [toInt]⟩⟩,
    by simp [rayIntersectionCliqueDec, bitDecode_bitEncode, hw]⟩

/-- Rays with directions `(1, 0)` and `(2, 0)` from the same origin are one point set: listing
both is malformed, although they meet and form a clique of size `2`. -/
example : RayIntersectionCliqueFeasible
      (([horiz, (((0, 0), (0, 0)), ((2, 0), (0, 0)))], 2) : RayIntersectionCliqueInstance) ∧
    rayIntersectionCliqueDec (bitEncode
      (([horiz, (((0, 0), (0, 0)), ((2, 0), (0, 0)))], 2) : RayIntersectionCliqueInstance)) =
      false := by
  have heq : rayPoints horiz = rayPoints (((0, 0), (0, 0)), ((2, 0), (0, 0))) := by
    ext p
    simp only [rayPoints, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t / 2, by positivity, by norm_num [toInt]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨2 * t, by positivity, by norm_num [toInt]; ring⟩
  have hw : ¬ WellFormed (([horiz, (((0, 0), (0, 0)), ((2, 0), (0, 0)))], 2) :
      RayIntersectionCliqueInstance) := fun h => by
    have := h.2.1
    simp [heq] at this
  exact ⟨feasible_pair _ _ 2 le_rfl
      ⟨(1, 0), ⟨1, one_pos, by norm_num [toInt]⟩, ⟨1 / 2, by norm_num, by norm_num [toInt]⟩⟩,
    by simp [rayIntersectionCliqueDec, bitDecode_bitEncode, hw]⟩

/-- The bound must satisfy `0 < K` and `K ≤` the number of rays. -/
example : ¬ WellFormed (([up, back], 0) : RayIntersectionCliqueInstance) ∧
    ¬ WellFormed (([up, back], 3) : RayIntersectionCliqueInstance) :=
  ⟨fun h => absurd h.2.2.1 (by decide), fun h => absurd h.2.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : rayIntersectionCliqueDec [true] = false := by
  have h : bitDecode (α := RayIntersectionCliqueInstance) [true] = none := rfl
  simp [rayIntersectionCliqueDec, h]

end MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique
