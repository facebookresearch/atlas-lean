/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.StringToGraphMatching
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Tests for string-to-graph substitution matching

Concrete checks of the paths, spelled strings, mismatch counts, label edits, approximate,
restricted and minimum matchings, compatibility, binary queries, encoded instances, decision
problems, acyclicity, set covers and the Set Cover construction of
`Domains.Biology.ComputationalBiology.StringToGraphMatching`. Negative examples are proved
from the definitions.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.StringToGraphMatching

open Domains.Biology.ComputationalBiology.StringToGraphMatching
open MetaMathlibExt.BitstringEncoding (bitEncode)

/-- One arc, from vertex `0` to vertex `1`. -/
def G2 : Digraph (Fin 2) where
  Adj a b := a = 0 ∧ b = 1

/-- The two vertices `0` and `1` and no arc. -/
def Giso : Digraph (Fin 2) where
  Adj _ _ := False

/-- One vertex and no arc. -/
def G1 : Digraph (Fin 1) where
  Adj _ _ := False

/-- The arcs `0 → 1` and `1 → 0`. -/
def C2 : Digraph (Fin 2) where
  Adj a b := a ≠ b

/-- The arcs `0 → 1` and `1 → 0` on the vertices `0, 1, 2`. -/
def C2iso : Digraph (Fin 3) where
  Adj a b := a ≠ b ∧ a.val < 2 ∧ b.val < 2

/-- Every arc between distinct vertices of `Fin 3`. -/
def C3 : Digraph (Fin 3) where
  Adj a b := a ≠ b

/-- The arcs within the pairs `{0, 1}` and `{2, 3}`. -/
def D4 : Digraph (Fin 4) where
  Adj a b := a ≠ b ∧ a.val / 2 = b.val / 2

/-- Labels `[1]` and `[2]`. -/
def σab : Fin 2 → List ℕ := ![[1], [2]]

/-- The single label `[1]`. -/
def σ1 : Fin 1 → List ℕ := fun _ => [1]

/-! ### Paths, spelled strings and mismatches -/

theorem isPath_G2 : IsPath G2 [0, 1] := by
  simp [IsPath, G2]

theorem not_isPath_G2 : ¬ IsPath G2 [1, 0] := by
  simp [IsPath, G2]

theorem not_isPath_G2_loop : ¬ IsPath G2 [0, 0] := by
  simp [IsPath, G2]

example : IsPath G2 [] := by
  simp [IsPath]

example : IsPath G2 [1] := by
  simp [IsPath]

theorem isPath_C2_back : IsPath C2 [0, 1, 0] := by
  simp [IsPath, C2, List.isChain_cons_cons]

theorem spell_σab : spell σab [0, 1] = [1, 2] := by
  simp [spell, σab]

theorem spell_σab_rev : spell σab [1, 0, 1] = [2, 1, 2] := by
  simp [spell, σab]

theorem spell_long : spell (![[1, 2], [3]] : Fin 2 → List ℕ) [0, 1] = [1, 2, 3] := by
  simp [spell]

theorem mismatches_one : mismatches [1, 2, 3] [1, 5, 3] = 1 := by
  decide

theorem mismatches_past_end : mismatches [1, 2, 3] [1] = 2 := by
  decide

theorem mismatches_short : mismatches [1] [1, 2, 3] = 0 := by
  decide

theorem mismatches_zero : mismatches [1, 2] [1, 2] = 0 := by
  decide

/-! ### Label edits -/

theorem isLabelEdit_σab : IsLabelEdit σab ![[5], [6]] := by
  intro v
  fin_cases v <;> rfl

theorem not_isLabelEdit_long : ¬ IsLabelEdit σab ![[5, 6], [6]] := by
  intro h
  have := h 0
  simp [σab] at this

theorem not_isLabelEdit_short : ¬ IsLabelEdit σab ![[], [6]] := by
  intro h
  have := h 0
  simp [σab] at this

theorem labelEditCost_one : labelEditCost σab ![[5], [2]] = 1 := by
  simp [labelEditCost, σab, mismatches_singleton]

theorem labelEditCost_two : labelEditCost σab ![[5], [6]] = 2 := by
  simp [labelEditCost, σab, mismatches_singleton]

theorem labelEditCost_longer : labelEditCost σ1 (fun _ => [2, 3]) = 1 := by
  decide

theorem labelEditCost_two_positions :
    labelEditCost (fun _ : Fin 1 => [1, 2]) (fun _ => [3, 4]) = 2 := by
  decide

/-! ### Matchings on one vertex -/

/-- On the one-vertex graph with label `[1]`, every edited labeling and every edited query of
`[2]` spelled by a list of vertices costs at least one edit and at most two. -/
theorem approx_cost_bounds {q : List (Fin 1)} {j : ℕ}
    (h : IsApproxMatching G1 σ1 [2] q j) : 1 ≤ j ∧ j ≤ 2 := by
  obtain ⟨-, τ, s', hτ, hlen, hsp, hk⟩ := h
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.1 ((hτ 0).trans rfl)
  obtain ⟨d, rfl⟩ := List.length_eq_one_iff.1 hlen
  have hτc : τ = fun _ => [c] := funext fun v => by rw [Subsingleton.elim v 0, hc]
  subst hτc
  have hd : d = c := by
    have hmem : d ∈ spell (fun _ => [c]) q := by rw [hsp]; simp
    simp only [spell, List.mem_flatten, List.mem_map] at hmem
    obtain ⟨l, ⟨v, -, rfl⟩, hl⟩ := hmem
    simpa using hl
  subst hd
  rw [labelEditCost, Fin.sum_univ_one, σ1, mismatches_singleton, mismatches_singleton] at hk
  constructor <;> split_ifs at hk <;> omega

theorem isApproxMatching_query : IsApproxMatching G1 σ1 [2] [0] 1 :=
  ⟨by simp [IsPath], σ1, [1], fun _ => rfl, rfl, rfl, by
    simp [labelEditCost, σ1, mismatches_singleton]⟩

theorem isApproxMatching_both : IsApproxMatching G1 σ1 [2] [0] 2 :=
  ⟨by simp [IsPath], fun _ => [3], [3], fun _ => rfl, rfl, rfl, by
    simp [labelEditCost, σ1, mismatches_singleton]⟩

theorem not_isApproxMatching_zero : ¬ IsApproxMatching G1 σ1 [2] [0] 0 := fun h =>
  absurd (approx_cost_bounds h).1 (by omega)

theorem not_isApproxMatching_three : ¬ IsApproxMatching G1 σ1 [2] [0] 3 := fun h =>
  absurd (approx_cost_bounds h).2 (by omega)

theorem not_isApproxMatching_length : ¬ ∃ k, IsApproxMatching G1 σ1 [1, 1] [0] k := by
  rintro ⟨k, -, τ, s', hτ, hlen, hsp, -⟩
  have h1 : (spell τ [0]).length = 1 := by simp [spell, hτ 0, σ1]
  rw [hsp, hlen] at h1
  simp at h1

theorem not_isApproxMatching_path : ¬ IsApproxMatching G2 σab [1, 2] [1, 0] 2 := by
  rintro ⟨hp, -⟩
  exact not_isPath_G2 hp

theorem isApproxMatching_G2 : IsApproxMatching G2 σab [1, 2] [0, 1] 0 :=
  ⟨isPath_G2, σab, [1, 2], fun _ => rfl, rfl, spell_σab, by decide⟩

theorem isRestrictedApproxMatching_one : IsRestrictedApproxMatching G1 σ1 [2] [0] 1 :=
  ⟨by simp [IsPath], fun _ => [2], fun _ => rfl, rfl, by
    simp [labelEditCost, σ1, mismatches_singleton]⟩

theorem not_isRestrictedApproxMatching_zero : ¬ IsRestrictedApproxMatching G1 σ1 [2] [0] 0 :=
  fun h => not_isApproxMatching_zero h.isApproxMatching

theorem not_isRestrictedApproxMatching_two : ¬ IsRestrictedApproxMatching G1 σ1 [2] [0] 2 := by
  rintro ⟨-, τ, hτ, hsp, hk⟩
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.1 ((hτ 0).trans rfl)
  rw [labelEditCost, Fin.sum_univ_one, σ1, hc, mismatches_singleton] at hk
  split_ifs at hk
  omega

theorem not_isRestrictedApproxMatching_length :
    ¬ ∃ k, IsRestrictedApproxMatching G1 σ1 [1, 1] [0] k := by
  rintro ⟨k, -, τ, hτ, hsp, -⟩
  have h1 : (spell τ [0]).length = 1 := by simp [spell, hτ 0, σ1]
  rw [hsp] at h1
  simp at h1

theorem not_isRestrictedApproxMatching_path :
    ¬ IsRestrictedApproxMatching G2 σab [2, 1] [1, 0] 0 := by
  rintro ⟨hp, -⟩
  exact not_isPath_G2 hp

theorem isRestrictedApproxMatching_G2 : IsRestrictedApproxMatching G2 σab [1, 2] [0, 1] 0 :=
  ⟨isPath_G2, σab, fun _ => rfl, spell_σab, by decide⟩

theorem isMinimumApproxMatching_G1 : IsMinimumApproxMatching G1 σ1 [2] [0] 1 :=
  ⟨isApproxMatching_query, fun _ _ h => (approx_cost_bounds h).1⟩

theorem isMinimumRestrictedApproxMatching_G1 :
    IsMinimumRestrictedApproxMatching G1 σ1 [2] [0] 1 :=
  ⟨isRestrictedApproxMatching_one, fun _ _ h => (approx_cost_bounds h.isApproxMatching).1⟩

theorem not_isMinimumApproxMatching_Giso : ¬ IsMinimumApproxMatching Giso σab [2] [0] 1 := by
  rintro ⟨-, hmin⟩
  have h0 : IsApproxMatching Giso σab [2] [1] 0 :=
    ⟨by simp [IsPath], σab, [2], fun _ => rfl, rfl, by simp [spell, σab], by
      simp [labelEditCost, σab, mismatches_singleton]⟩
  exact absurd (hmin _ _ h0) (by omega)

theorem not_isMinimumRestrictedApproxMatching_Giso :
    ¬ IsMinimumRestrictedApproxMatching Giso σab [2] [0] 1 := by
  rintro ⟨-, hmin⟩
  have h0 : IsRestrictedApproxMatching Giso σab [2] [1] 0 :=
    ⟨by simp [IsPath], σab, fun _ => rfl, by simp [spell, σab], by
      simp [labelEditCost, σab, mismatches_singleton]⟩
  exact absurd (hmin _ _ h0) (by omega)

theorem isRestrictedApproxMatching_Giso_one : IsRestrictedApproxMatching Giso σab [2] [0] 1 :=
  ⟨by simp [IsPath], ![[2], [2]], fun v => by fin_cases v <;> rfl, by simp [spell], by
    simp [labelEditCost, σab, mismatches_singleton]⟩

/-! ### Compatibility -/

/-- Under labels of length one, a list of vertices spells one symbol per vertex. -/
theorem length_spell_of_length_one {V : Type} (τ : V → List ℕ) (hτ : ∀ v, (τ v).length = 1) :
    ∀ p : List V, (spell τ p).length = p.length
  | [] => rfl
  | v :: p => by
      have ih := length_spell_of_length_one τ hτ p
      simp only [spell, List.map_cons, List.flatten_cons, List.length_append,
        List.length_cons] at ih ⊢
      rw [hτ v, ih, Nat.add_comm]

theorem hasCompatiblePath_G2 : HasCompatiblePath G2 σab [5, 6] :=
  ⟨[0, 1], isPath_G2, ![[5], [6]], isLabelEdit_σab, by simp [spell]⟩

theorem not_hasCompatiblePath_Giso : ¬ HasCompatiblePath Giso σab [5, 6] := by
  rintro ⟨p, hp, τ, hτ, hs⟩
  have hl : p.length = 2 := by
    rw [← length_spell_of_length_one τ (fun v => (hτ v).trans (by fin_cases v <;> rfl)) p, hs]
    rfl
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hl
  simp [IsPath, Giso] at hp

theorem not_hasCompatiblePath_G2_three : ¬ HasCompatiblePath G2 σab [5, 6, 7] := by
  rintro ⟨p, hp, τ, hτ, hs⟩
  have hl : p.length = 3 := by
    rw [← length_spell_of_length_one τ (fun v => (hτ v).trans (by fin_cases v <;> rfl)) p, hs]
    rfl
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hl
  simp only [IsPath, G2, List.isChain_cons_cons, List.isChain_singleton, and_true] at hp
  exact absurd (hp.1.2.symm.trans hp.2.1) (by decide)

theorem isCompatible_G2 : IsCompatible G2 σab [5, 6] [0, 1] :=
  ⟨isPath_G2, ![[5], [6]], isLabelEdit_σab, by simp [spell]⟩

theorem not_isCompatible_G2 : ¬ IsCompatible G2 σab [5, 6] [1, 0] := by
  rintro ⟨hp, -⟩
  exact not_isPath_G2 hp

example : HasCompatiblePath G2 σab [5, 6] ↔ ∃ p, IsPath G2 p ∧ p.Nodup ∧ p.length = 2 :=
  hasCompatiblePath_iff_exists_nodup_of_length_one (fun v => by fin_cases v <;> rfl)
    (by decide)

theorem hasCompatiblePath_nil : HasCompatiblePath Giso σab [] :=
  ⟨[], by simp [IsPath], σab, fun _ => rfl, rfl⟩

/-! ### Minimum matchings around a loop -/

/-- The loop `0 → 0` and the arc `1 → 2`. -/
def Gmix : Digraph (Fin 3) where
  Adj a b := (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 2)

/-- Labels `[1]`, `[0]` and `[0]`. -/
def σmix : Fin 3 → List ℕ := ![[1], [0], [0]]

/-- Reading `[1, 2]` around the loop at `0` costs one edit of the query. -/
theorem isApproxMatching_mix_loop : IsApproxMatching Gmix σmix [1, 2] [0, 0] 1 :=
  ⟨by simp [IsPath, Gmix], σmix, [1, 1], fun _ => rfl, rfl, by simp [spell, σmix], by decide⟩

/-- Editing both labels on the arc `1 → 2` is not a minimum approximate matching: the loop at `0`
needs one edit. -/
theorem not_isMinimumApproxMatching_mix :
    ¬ IsMinimumApproxMatching Gmix σmix [1, 2] [1, 2] 2 :=
  fun ⟨_, hmin⟩ => absurd (hmin _ _ isApproxMatching_mix_loop) (by omega)

/-- Every restricted approximate matching of `[1, 2]` uses the arc `1 → 2` and edits both of its
labels, since the loop at `0` reads one label twice. -/
theorem isMinimumRestrictedApproxMatching_mix :
    IsMinimumRestrictedApproxMatching Gmix σmix [1, 2] [1, 2] 2 := by
  refine ⟨⟨by simp [IsPath, Gmix], ![[1], [1], [2]], fun v => by fin_cases v <;> rfl,
    by simp [spell], by decide⟩, ?_⟩
  rintro q j ⟨hq, τ, hτ, hs, rfl⟩
  have hτ1 : ∀ v, (τ v).length = 1 := fun v => (hτ v).trans (by fin_cases v <;> rfl)
  have hl : q.length = 2 := by
    rw [← length_spell_of_length_one τ hτ1 q, hs]
    rfl
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hl
  have hab := List.isChain_pair.1 hq
  choose c hc using fun v => List.length_eq_one_iff.1 (hτ1 v)
  have hτc : τ = fun v => [c v] := funext hc
  subst hτc
  simp only [spell, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.singleton_append, List.cons.injEq, and_true] at hs
  obtain ⟨ha, hb⟩ := hs
  rw [labelEditCost_eq_card_of_length_one (fun v => by fin_cases v <;> rfl) hτ]
  simp only [Gmix] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ha] at hb
    simp at hb
  · have hsub : ({1, 2} : Finset (Fin 3)) ⊆ Finset.univ.filter fun v => σmix v ≠ [c v] := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ha, hb] <;> decide
    exact le_trans (by decide) (Finset.card_le_card hsub)

/-! ### Binary queries -/

theorem binaryBlock_three_one : binaryBlock 3 1 = [false, true, false] := by
  decide

theorem binaryBlock_two_zero : binaryBlock 2 0 = [true, false] := by
  decide

theorem binaryQuery_two : binaryQuery 2 = [true, false, false, true] := by
  decide

theorem binaryQuery_zero : binaryQuery 0 = [] := by
  decide

example : HasCompatiblePath G2 (fun _ => List.replicate 2 false) (binaryQuery 2) ↔
    ∃ p, IsPath G2 p ∧ p.Nodup ∧ p.length = 2 :=
  hasCompatiblePath_binaryQuery_iff G2 2

/-! ### Encoded instances and decision problems -/

/-- Two vertices, the arc `0 → 1`, labels `[1]` and `[2]`, query `[5, 6]`. -/
def inst₀ : CompatibilityInstance ℕ := (2, [(0, 1)], [[1], [2]], [5, 6])

/-- Two vertices, the arc `0 → 1`, labels `[1, 2]` and `[3]`, query `[5, 6, 7]`. -/
def inst₁ : CompatibilityInstance ℕ := (2, [(0, 1)], [[1, 2], [3]], [5, 6, 7])

/-- Two vertices with no arcs, labels `[1]` and `[2]`, query `[5, 6]`. -/
def instNoArc : CompatibilityInstance ℕ := (2, [], [[1], [2]], [5, 6])

/-- The arcs `0 → 1` and `(5, 5)`, the second out of range; labels `[1]` and `[2]`. -/
def instBadArc : CompatibilityInstance ℕ := (2, [(0, 1), (5, 5)], [[1], [2]], [5, 6])

/-- One vertex labeled `[false]` with query `[true]`. -/
def instBool : CompatibilityInstance Bool := (1, [], [[false]], [true])

theorem wellFormed_inst₀ : WellFormedInstance inst₀ := by
  unfold WellFormedInstance
  decide

theorem not_wellFormed_head : ¬ WellFormedInstance ((2, [(2, 0)], [[1], [2]], [5, 6]) :
    CompatibilityInstance ℕ) := by
  unfold WellFormedInstance
  decide

theorem not_wellFormed_tail : ¬ WellFormedInstance ((2, [(0, 2)], [[1], [2]], [5, 6]) :
    CompatibilityInstance ℕ) := by
  unfold WellFormedInstance
  decide

theorem not_wellFormed_labels : ¬ WellFormedInstance ((2, [(0, 1)], [[1]], [5, 6]) :
    CompatibilityInstance ℕ) := by
  unfold WellFormedInstance
  decide

theorem not_wellFormed_extraLabel : ¬ WellFormedInstance ((1, [], [[1], [2]], [5]) :
    CompatibilityInstance ℕ) := by
  unfold WellFormedInstance
  decide

/-- Vertex `0` of a two-vertex encoded instance. -/
def v₀ {i : CompatibilityInstance ℕ} (h : i.1 = 2) : Fin i.1 := ⟨0, h.symm ▸ Nat.zero_lt_two⟩

/-- Vertex `1` of a two-vertex encoded instance. -/
def v₁ {i : CompatibilityInstance ℕ} (h : i.1 = 2) : Fin i.1 := ⟨1, h.symm ▸ Nat.one_lt_two⟩

theorem instanceGraph_inst₀ : (instanceGraph inst₀).Adj (v₀ rfl) (v₁ rfl) := by
  simp [instanceGraph, inst₀, v₀, v₁]

theorem not_instanceGraph_inst₀ : ¬ (instanceGraph inst₀).Adj (v₁ rfl) (v₀ rfl) := by
  simp [instanceGraph, inst₀, v₀, v₁]

theorem instanceLabel_inst₀_zero : instanceLabel inst₀ (v₀ rfl) = [1] := rfl

theorem instanceLabel_inst₀_one : instanceLabel inst₀ (v₁ rfl) = [2] := rfl

theorem instanceLabel_inst₁_zero : instanceLabel inst₁ (v₀ rfl) = [1, 2] := rfl

theorem instanceLabel_missing :
    instanceLabel ((2, [], [[1]], []) : CompatibilityInstance ℕ) (v₁ rfl) = [] := rfl

/-- On an encoded instance whose labels have length one, the labeling `v ↦ [v + 5]` is an
edited labeling. -/
theorem isLabelEdit_plusFive {i : CompatibilityInstance ℕ}
    (hl : ∀ v : Fin i.1, (instanceLabel i v).length = 1) :
    IsLabelEdit (instanceLabel i) fun v => [v.val + 5] := fun v => (hl v).symm

theorem isCompatibleInstance_inst₀ : IsCompatibleInstance inst₀ := by
  refine ⟨wellFormed_inst₀, [v₀ rfl, v₁ rfl], by simp [IsPath, instanceGraph, inst₀, v₀, v₁],
    fun v => [v.val + 5], isLabelEdit_plusFive ?_, rfl⟩
  rintro ⟨v, hv⟩
  change v < 2 at hv
  interval_cases v <;> rfl

theorem isCompatibleInstance_inst₁ : IsCompatibleInstance inst₁ := by
  refine ⟨by unfold WellFormedInstance; decide, [v₀ rfl, v₁ rfl],
    by simp [IsPath, instanceGraph, inst₁, v₀, v₁],
    fun v => if v.val = 0 then [5, 6] else [7], ?_, rfl⟩
  rintro ⟨v, hv⟩
  change v < 2 at hv
  interval_cases v <;> rfl

theorem not_isCompatibleInstance_noArc : ¬ IsCompatibleInstance instNoArc := by
  rintro ⟨-, p, hp, τ, hτ, hs⟩
  have hτ1 : ∀ v, (τ v).length = 1 := by
    rintro ⟨v, hv⟩
    rw [hτ]
    change v < 2 at hv
    interval_cases v <;> rfl
  have hl : p.length = 2 := by
    rw [← length_spell_of_length_one τ hτ1 p, hs]
    rfl
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hl
  simpa [instanceGraph, instNoArc] using List.isChain_pair.1 hp

theorem not_isCompatibleInstance_badArc : ¬ IsCompatibleInstance instBadArc := by
  rintro ⟨hw, -⟩
  revert hw
  unfold WellFormedInstance
  decide

theorem hasCompatiblePath_badArc :
    HasCompatiblePath (instanceGraph instBadArc) (instanceLabel instBadArc) [5, 6] := by
  refine ⟨[v₀ rfl, v₁ rfl], by simp [IsPath, instanceGraph, instBadArc, v₀, v₁],
    fun v => [v.val + 5], isLabelEdit_plusFive ?_, rfl⟩
  rintro ⟨v, hv⟩
  change v < 2 at hv
  interval_cases v <;> rfl

theorem hasUnitLabels_inst₀ : HasUnitLabels inst₀ := by
  unfold HasUnitLabels
  decide

theorem not_hasUnitLabels_inst₁ : ¬ HasUnitLabels inst₁ := by
  unfold HasUnitLabels
  decide

theorem not_hasUnitLabels_empty :
    ¬ HasUnitLabels ((2, [], [[], [1]], []) : CompatibilityInstance ℕ) := by
  unfold HasUnitLabels
  decide

theorem not_hasUnitLabels_second :
    ¬ HasUnitLabels ((2, [], [[1], []], []) : CompatibilityInstance ℕ) := by
  unfold HasUnitLabels
  decide

/-- The loop `1 → 1` and the arc `1 → 0`, labels `[1]` and `[2]`, query `[5, 5, 6]`. -/
def instLoop : CompatibilityInstance ℕ := (2, [(1, 1), (1, 0)], [[1], [2]], [5, 5, 6])

/-- The graph and labels of `instLoop` with the query `[6, 5, 5]`. -/
def instLoopRev : CompatibilityInstance ℕ := (2, [(1, 1), (1, 0)], [[1], [2]], [6, 5, 5])

theorem isCompatibleInstance_loop : IsCompatibleInstance instLoop := by
  refine ⟨by unfold WellFormedInstance; decide, [v₁ rfl, v₁ rfl, v₀ rfl],
    by simp [IsPath, instanceGraph, instLoop, v₀, v₁, List.isChain_cons_cons],
    fun v => if v.val = 1 then [5] else [6], ?_, rfl⟩
  rintro ⟨v, hv⟩
  change v < 2 at hv
  interval_cases v <;> rfl

/-- Every list of three vertices along the arcs of `instLoopRev` starts at `1, 1`, so it would
read the two symbols `6` and `5` from the label of `1`. -/
theorem not_isCompatibleInstance_loopRev : ¬ IsCompatibleInstance instLoopRev := by
  rintro ⟨-, p, hp, τ, hτ, hs⟩
  have hτ1 : ∀ v, (τ v).length = 1 := by
    rintro ⟨v, hv⟩
    rw [hτ]
    change v < 2 at hv
    interval_cases v <;> rfl
  have hl : p.length = 3 := by
    rw [← length_spell_of_length_one τ hτ1 p, hs]
    rfl
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hl
  obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hp
  have h2' := List.isChain_pair.1 h2
  simp [instanceGraph, instLoopRev] at h1 h2'
  have hab : a = b := Fin.ext (by omega)
  subst hab
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 (hτ1 a)
  have h3 : spell τ [a, a, c] = x :: x :: τ c := by simp [spell, hx]
  rw [h3] at hs
  change x :: x :: τ c = [6, 5, 5] at hs
  simp only [List.cons.injEq] at hs
  obtain ⟨h5, h6, -⟩ := hs
  omega

theorem isCompatibleInstance_bool : IsCompatibleInstance instBool :=
  ⟨by unfold WellFormedInstance; decide, [⟨0, by decide⟩], by simp [IsPath], fun _ => [true],
    fun v => by obtain ⟨v, hv⟩ := v; change v < 1 at hv; interval_cases v; rfl, rfl⟩

theorem compatibilityDec_inst₁ : compatibilityDec ℕ (bitEncode inst₁) = true := by
  simp [compatibilityDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    isCompatibleInstance_inst₁]

theorem compatibilityDec_noArc : compatibilityDec ℕ (bitEncode instNoArc) = false := by
  simp [compatibilityDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    not_isCompatibleInstance_noArc]

theorem unitCompatibilityDec_inst₀ : unitCompatibilityDec (bitEncode inst₀) = true := by
  simp [unitCompatibilityDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    hasUnitLabels_inst₀, isCompatibleInstance_inst₀]

theorem unitCompatibilityDec_inst₁ : unitCompatibilityDec (bitEncode inst₁) = false := by
  simp [unitCompatibilityDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    not_hasUnitLabels_inst₁]

theorem unitCompatibilityDec_noArc : unitCompatibilityDec (bitEncode instNoArc) = false := by
  simp [unitCompatibilityDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    not_isCompatibleInstance_noArc]

theorem compatibilityDec_bool : compatibilityDec Bool (bitEncode instBool) = true := by
  simp [compatibilityDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    isCompatibleInstance_bool]

theorem compatibilityDec_nil : compatibilityDec ℕ [] = false := by
  decide

theorem unitCompatibilityDec_nil : unitCompatibilityDec [] = false := by
  decide

/-! ### Acyclicity and distance one from a DAG -/

theorem isAcyclic_G2 : G2.IsAcyclic := by
  have key : ∀ a b, Relation.TransGen G2.Adj a b → a < b := by
    intro a b h
    induction h with
    | single hab => obtain ⟨rfl, rfl⟩ := hab; decide
    | tail _ hbc ih => obtain ⟨rfl, rfl⟩ := hbc; simp at ih
  exact fun v hv => lt_irrefl v (key v v hv)

theorem not_isAcyclic_C2 : ¬ C2.IsAcyclic := fun h =>
  h 0 (Relation.TransGen.head (by simp [C2] : C2.Adj 0 1)
    (Relation.TransGen.single (by simp [C2] : C2.Adj 1 0)))

theorem isDistanceOneFromDAG_C2 : IsDistanceOneFromDAG C2 := by
  have hno : ∀ a b, ¬ (deleteVertex C2 0).Adj a b := by
    rintro a b ⟨ha, hb, hab⟩
    fin_cases a <;> fin_cases b <;> simp_all [C2]
  refine ⟨0, fun v hv => ?_⟩
  cases hv with
  | single h => exact hno _ _ h
  | tail _ h => exact hno _ _ h

theorem isDistanceOneFromDAG_C2iso : IsDistanceOneFromDAG C2iso := by
  have hno : ∀ a b, ¬ (deleteVertex C2iso 0).Adj a b := by
    rintro a b ⟨ha, hb, hab, ha2, hb2⟩
    fin_cases a <;> fin_cases b <;> simp_all
  refine ⟨0, fun v hv => ?_⟩
  cases hv with
  | single h => exact hno _ _ h
  | tail _ h => exact hno _ _ h

theorem not_isAcyclic_deleteVertex_C2iso : ¬ (deleteVertex C2iso 2).IsAcyclic := fun h =>
  h 0 (Relation.TransGen.head (by simp [deleteVertex, C2iso] : (deleteVertex C2iso 2).Adj 0 1)
    (Relation.TransGen.single (by simp [deleteVertex, C2iso] : (deleteVertex C2iso 2).Adj 1 0)))

theorem deleteVertex_keep : (deleteVertex C3 0).Adj 1 2 := by
  simp [deleteVertex, C3]

theorem not_deleteVertex_out : ¬ (deleteVertex C3 0).Adj 0 1 := by
  simp [deleteVertex, C3]

theorem not_deleteVertex_in : ¬ (deleteVertex C3 0).Adj 1 0 := by
  simp [deleteVertex, C3]

theorem not_isDistanceOneFromDAG_D4 : ¬ IsDistanceOneFromDAG D4 := by
  rintro ⟨w, hw⟩
  fin_cases w
  · exact hw 2 (Relation.TransGen.head (by simp [deleteVertex, D4] : (deleteVertex D4 0).Adj 2 3)
      (Relation.TransGen.single (by simp [deleteVertex, D4] : (deleteVertex D4 0).Adj 3 2)))
  · exact hw 2 (Relation.TransGen.head (by simp [deleteVertex, D4] : (deleteVertex D4 1).Adj 2 3)
      (Relation.TransGen.single (by simp [deleteVertex, D4] : (deleteVertex D4 1).Adj 3 2)))
  · exact hw 0 (Relation.TransGen.head (by simp [deleteVertex, D4] : (deleteVertex D4 2).Adj 0 1)
      (Relation.TransGen.single (by simp [deleteVertex, D4] : (deleteVertex D4 2).Adj 1 0)))
  · exact hw 0 (Relation.TransGen.head (by simp [deleteVertex, D4] : (deleteVertex D4 3).Adj 0 1)
      (Relation.TransGen.single (by simp [deleteVertex, D4] : (deleteVertex D4 3).Adj 1 0)))

/-! ### Set covers -/

/-- The sets `{0, 2, 3}`, `{1, 2}` and `{1, 3}` over the universe `{0, 1, 2, 3}`. -/
def Sfig : Fin 3 → Finset (Fin 4) := ![{0, 2, 3}, {1, 2}, {1, 3}]

theorem isSetCover_Sfig : IsSetCover Sfig {0, 1} := by
  unfold IsSetCover
  decide

theorem not_isSetCover_Sfig : ¬ IsSetCover Sfig {1, 2} := by
  unfold IsSetCover
  decide

theorem isMinimumSetCover_Sfig : IsMinimumSetCover Sfig {0, 1} := by
  unfold IsMinimumSetCover IsSetCover
  decide

theorem not_isMinimumSetCover_Sfig : ¬ IsMinimumSetCover Sfig {0, 1, 2} := by
  rintro ⟨-, h⟩
  have := h {0, 1} isSetCover_Sfig
  simp at this

theorem not_isMinimumSetCover_empty : ¬ IsMinimumSetCover Sfig ∅ := by
  unfold IsMinimumSetCover IsSetCover
  decide

/-! ### The Set Cover construction -/

/-- The hub of the construction on `Sfig`. -/
def hub : CoverVertex Sfig := .inl ()

/-- The vertex of the set `S i` in the construction on `Sfig`. -/
def setV (i : Fin 3) : CoverVertex Sfig := .inr (.inl i)

/-- The leaf `(i, u)` of the construction on `Sfig`, for `u ∈ S i`. -/
def leafV (i : Fin 3) (u : Fin 4) (h : u ∈ Sfig i) : CoverVertex Sfig := .inr (.inr ⟨(i, u), h⟩)

theorem coverGraph_hub_set : (coverGraph Sfig).Adj hub (setV 1) := by
  simp [coverGraph, hub, setV]

theorem not_coverGraph_set_hub : ¬ (coverGraph Sfig).Adj (setV 1) hub := by
  simp [coverGraph, hub, setV]

theorem coverGraph_set_leaf : (coverGraph Sfig).Adj (setV 0) (leafV 0 2 (by decide)) := by
  simp [coverGraph, setV, leafV]

theorem not_coverGraph_set_leaf : ¬ (coverGraph Sfig).Adj (setV 1) (leafV 0 2 (by decide)) := by
  simp [coverGraph, setV, leafV]

theorem coverGraph_leaf_hub : (coverGraph Sfig).Adj (leafV 0 2 (by decide)) hub := by
  simp [coverGraph, hub, leafV]

theorem not_coverGraph_leaf_set : ¬ (coverGraph Sfig).Adj (leafV 0 2 (by decide)) (setV 0) := by
  simp [coverGraph, setV, leafV]

theorem not_coverGraph_hub_leaf : ¬ (coverGraph Sfig).Adj hub (leafV 0 2 (by decide)) := by
  simp [coverGraph, hub, leafV]

theorem not_coverGraph_hub_hub : ¬ (coverGraph Sfig).Adj hub hub := by
  simp [coverGraph, hub]

theorem not_coverGraph_set_set : ¬ (coverGraph Sfig).Adj (setV 0) (setV 1) := by
  simp [coverGraph, setV]

theorem not_coverGraph_leaf_leaf :
    ¬ (coverGraph Sfig).Adj (leafV 0 2 (by decide)) (leafV 1 2 (by decide)) := by
  simp [coverGraph, leafV]

theorem coverLabel_hub : coverLabel Sfig hub = [.x0] := rfl

theorem coverLabel_set : coverLabel Sfig (setV 2) = [.x 2] := rfl

theorem coverLabel_leaf : coverLabel Sfig (leafV 0 3 (by decide)) = [.y 3] := rfl

theorem coverQuery_two : coverQuery 3 2 = [.x0, .z, .y 0, .x0, .z, .y 1] := by
  decide

theorem coverQuery_zero : coverQuery 3 0 = [] := by
  decide

/-- A path of the construction on `Sfig` that uses the cover `{0, 1}`. -/
def figPath : List (CoverVertex Sfig) :=
  [hub, setV 0, leafV 0 0 (by decide), hub, setV 1, leafV 1 1 (by decide),
    hub, setV 0, leafV 0 2 (by decide), hub, setV 0, leafV 0 3 (by decide)]

/-- The labels of the construction on `Sfig` with the vertices of `S 0` and `S 1` relabeled
`z`. -/
def figEdit : CoverVertex Sfig → List (CoverSymbol 3 4)
  | .inr (.inl i) => if i = 2 then [.x 2] else [.z]
  | v => coverLabel Sfig v

theorem isRestrictedApproxMatching_fig :
    IsRestrictedApproxMatching (coverGraph Sfig) (coverLabel Sfig) (coverQuery 3 4) figPath 2 := by
  refine ⟨?_, figEdit, ?_, ?_, ?_⟩
  · simp [IsPath, figPath, coverGraph, hub, setV, leafV, List.isChain_cons_cons]
  · rintro (v | v | v)
    · rfl
    · simp only [figEdit, coverLabel]
      split_ifs <;> rfl
    · rfl
  · decide
  · decide

theorem not_isRestrictedApproxMatching_fig_one :
    ¬ IsRestrictedApproxMatching (coverGraph Sfig) (coverLabel Sfig) (coverQuery 3 4)
      figPath 1 := by
  rintro ⟨-, τ, hτ, hs, hk⟩
  have hτ1 : ∀ v, ∃ a, τ v = [a] := fun v =>
    List.length_eq_one_iff.1 ((hτ v).trans (by rcases v with v | v | v <;> rfl))
  choose c hc using hτ1
  have hτc : τ = fun v => [c v] := funext hc
  subst hτc
  have hq : coverQuery 3 4 =
      [.x0, .z, .y 0, .x0, .z, .y 1, .x0, .z, .y 2, .x0, .z, .y 3] := by
    decide
  rw [hq] at hs
  simp only [spell, figPath, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.singleton_append, List.cons.injEq] at hs
  obtain ⟨-, h0, -, -, h1, -⟩ := hs
  rw [labelEditCost_eq_card_of_length_one (by rintro (v | v | v) <;> rfl) (fun v => hτ v)] at hk
  have hsub : ({setV 0, setV 1} : Finset (CoverVertex Sfig)) ⊆
      Finset.univ.filter fun v => coverLabel Sfig v ≠ [c v] := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0, h1] <;> decide
  have h2 : ({setV 0, setV 1} : Finset (CoverVertex Sfig)).card = 2 := by
    decide
  have := Finset.card_le_card hsub
  omega

example : IsDistanceOneFromDAG (coverGraph Sfig) :=
  isDistanceOneFromDAG_coverGraph Sfig

example : (∃ p, IsMinimumRestrictedApproxMatching (coverGraph Sfig) (coverLabel Sfig)
    (coverQuery 3 4) p 2) :=
  (exists_isMinimumRestrictedApproxMatching_coverGraph_iff (by decide) 2).2
    ⟨{0, 1}, isMinimumSetCover_Sfig, rfl⟩

end DomainsTest.Biology.ComputationalBiology.StringToGraphMatching
