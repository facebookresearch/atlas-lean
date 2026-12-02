/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.FieldTheory.Finite.GaloisField
public import MathlibExt.Combinatorics.SimpleGraph.PeisertType

open SimpleGraph
open scoped Affine

noncomputable section

namespace MathlibExtTest.PeisertType

private abbrev QuadraticField (p : ℕ) [Fact p.Prime] := GaloisField p 2

local instance (p : ℕ) [Fact p.Prime] : Fintype (QuadraticField p) := Fintype.ofFinite _

section

variable (p : ℕ) [Fact p.Prime]

private def directions : Fin 1 → (QuadraticField p)ˣ := fun _ => 1

private theorem base_mem (t : ZMod p) (ht : t ≠ 0) :
    algebraMap (ZMod p) (QuadraticField p) t ∈ peisertTypeConnectionSet (ZMod p) (directions p) :=
  mem_peisertTypeConnectionSet.mpr ⟨0, Units.mk0 t ht, by simp [directions]⟩

private def baseEmbedding : ZMod p ↪ QuadraticField p :=
  ⟨algebraMap (ZMod p) (QuadraticField p), (algebraMap (ZMod p) (QuadraticField p)).injective⟩

private def baseLine : Finset (QuadraticField p) := Finset.univ.map (baseEmbedding p)

private theorem baseLine_card : (baseLine p).card = p := by
  rw [baseLine, Finset.card_map, Finset.card_univ, ZMod.card]

private theorem baseLine_maximum :
    (addCayley (peisertTypeConnectionSet (ZMod p) (directions p))).IsMaximumClique
      (baseLine p) := by
  classical
  constructor
  · intro x hx y hy hxy
    apply (addCayley_peisertTypeConnectionSet_adj (ZMod p) (directions p)).mpr
    change x ∈ Finset.univ.map (baseEmbedding p) at hx
    change y ∈ Finset.univ.map (baseEmbedding p) at hy
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hy
    change algebraMap (ZMod p) (QuadraticField p) s - algebraMap (ZMod p) (QuadraticField p) t ∈ _
    rw [← map_sub]
    exact base_mem p _ (fun h => hxy (congrArg _ (sub_eq_zero.mp h)))
  · intro D hD
    rw [baseLine_card p]
    by_cases h : D.Nonempty
    · obtain ⟨v, hv⟩ := h
      have hdiff (x : D) :
          ∃ t : ZMod p, algebraMap (ZMod p) (QuadraticField p) t = (x : QuadraticField p) - v := by
        by_cases hx : (x : QuadraticField p) = v
        · exact ⟨0, by simp [hx]⟩
        · have hadj := (addCayley_peisertTypeConnectionSet_adj (ZMod p) (directions p)).mp
              (hD x.property hv hx)
          obtain ⟨i, t, ht⟩ := mem_peisertTypeConnectionSet.mp hadj
          exact ⟨t, by simpa [directions] using ht.symm⟩
      choose f hf using hdiff
      have hinj : Function.Injective f := by
        intro x y hxy
        apply Subtype.ext
        apply sub_left_injective (b := v)
        change (x : QuadraticField p) - v = (y : QuadraticField p) - v
        rw [← hf x, ← hf y, hxy]
      simpa only [Fintype.card_coe, ZMod.card] using Fintype.card_le_of_injective f hinj
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]

end

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

-- Apply the theorem to the embedded three-element field in the nine-vertex graph.
private theorem baseLine_indicator_mem_span :
    Set.indicatorOne (R := ℚ) (baseLine 3 : Set (QuadraticField 3)) ∈ Submodule.span ℚ
      {v | ∃ (i : Fin 1) (b : QuadraticField 3),
        v = Set.indicatorOne (R := ℚ)
          (line[ZMod 3, b, (directions 3 i : QuadraticField 3) + b] : Set (QuadraticField 3))} := by
  exact (baseLine_maximum 3).indicatorOne_mem_span_peisertType
    (by rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide), ZMod.card])
    (by
      rw [ZMod.card]
      decide) (base_mem 3)

-- Apply the same theorem to the embedded two-element field in characteristic two.
private theorem evenBaseLine_indicator_mem_span :
    Set.indicatorOne (R := ℚ) (baseLine 2 : Set (QuadraticField 2)) ∈ Submodule.span ℚ
      {v | ∃ (i : Fin 1) (b : QuadraticField 2),
        v = Set.indicatorOne (R := ℚ)
          (line[ZMod 2, b, (directions 2 i : QuadraticField 2) + b] : Set (QuadraticField 2))} := by
  exact (baseLine_maximum 2).indicatorOne_mem_span_peisertType
    (by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide), ZMod.card])
    (by
      rw [ZMod.card]
      decide) (base_mem 2)

-- The base-field direction gives an edge between zero and one and excludes a zero difference.
private theorem baseDirection_edge :
    (addCayley (peisertTypeConnectionSet (ZMod 3) (directions 3))).Adj (1 : QuadraticField 3) 0 := by
  apply (addCayley_peisertTypeConnectionSet_adj (ZMod 3) (directions 3)).mpr
  simpa using base_mem 3 1 one_ne_zero

private theorem baseDirection_zero_notMem :
    (0 : QuadraticField 3) ∉ peisertTypeConnectionSet (ZMod 3) (directions 3) :=
  zero_notMem_peisertTypeConnectionSet (ZMod 3) (directions 3)

-- With zero selected directions, the same two distinct vertices are nonadjacent.
private theorem noDirections_nonedge :
    ¬(addCayley (peisertTypeConnectionSet (ZMod 3)
      (Fin.elim0 : Fin 0 → (QuadraticField 3)ˣ))).Adj (1 : QuadraticField 3) 0 := by
  intro h
  obtain ⟨i, _, _⟩ := mem_peisertTypeConnectionSet.mp
    ((addCayley_peisertTypeConnectionSet_adj (ZMod 3) _).mp h)
  exact Fin.elim0 i

/-- With zero directions, the singleton at zero is a maximum clique and its indicator lies
outside the span of the empty family of line indicators. -/
public theorem zeroDirections_singleton_maximum_indicator_notMem_span
    (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L] [Finite L] :
    (addCayley (peisertTypeConnectionSet K (Fin.elim0 : Fin 0 → Lˣ))).IsMaximumClique
        ({0} : Finset L) ∧
      Set.indicatorOne (R := ℚ) (({0} : Finset L) : Set L) ∉ Submodule.span ℚ
        {v | ∃ (i : Fin 0) (b : L),
          v = Set.indicatorOne (R := ℚ) (line[K, b, (Fin.elim0 i : Lˣ) + b] : Set L)} := by
  constructor
  · have hset : peisertTypeConnectionSet K (Fin.elim0 : Fin 0 → Lˣ) = ∅ := by
      ext x
      simp [mem_peisertTypeConnectionSet]
    rw [hset, addCayley_empty]
    refine ⟨by simp, ?_⟩
    intro D hD
    simpa using Finset.card_le_one_iff_subsingleton.mpr hD.subsingleton
  · have hempty : {v | ∃ (i : Fin 0) (b : L),
        v = Set.indicatorOne (R := ℚ) (line[K, b, (Fin.elim0 i : Lˣ) + b] : Set L)} = ∅ := by
      ext v
      simp
    rw [hempty, Submodule.span_empty]
    intro h
    have hzero := congrFun ((Submodule.mem_bot ℚ).mp h) (0 : L)
    change Set.indicator _ (fun _ => (1 : ℚ)) (0 : L) = 0 at hzero
    simp at hzero

end MathlibExtTest.PeisertType
