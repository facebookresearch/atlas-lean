/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.CoveragePreservingAssemblyGraphs
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Tests for coverage-preserving de Bruijn and overlap graphs

Concrete positive and negative examples over the alphabet `Fin 4`, with `A, C, G, T = 0, 1, 2, 3`.

* Three hand-built assembly graphs: `G₃`, a cycle of three arcs `0 → 1 → 2 → 0` with labels of
  lengths `3, 4, 5` and weights `2, 3, 4`; `G₂`, one arc `0 → 1` of weight `2` and no closed walk;
  and `G₁`, one loop of weight `3` at a vertex labelled `ACGT`. With its weight raised to `5`, the
  arc of `G₂` spells the whole label `CAG` of its source.
* The circular string `z₁ = ACGTAGCT` of length `8` with the coverage parameters `l₁ = 7`, `l₂ = 3`:
  the reads `R₁ = (ACGTAGC, AGCTACGTA)` of lengths `7` and `9`, which start at the positions `0`
  and `4` of `z₁`, cover it; the read families `Rb`, `Rc`, `Rd` and `Re`, whose reads start at the
  positions their docstrings give, do not (the second read of `Re` has length `6 = l₁ - 1`). The
  strings that do not occur include two that differ from `z₁` only in their first letter or only in
  a letter past `|z₁|`. The candidates are tested with `φ = 6, 7, 8, 9`, and the vertices of
  `B_4(R₁)` are the eight `4`-mers of `z₁`, which start at the positions `0, …, 7`.
* The circular string `z₂ = ACGAGTC` of length `7` with the reads `R₂ = (ACGAG, AGTCAC)` of lengths
  `5` and `6`, which start at the positions `0` and `3` of `z₂` and have the suffix–prefix matches
  `AG` from `ACGAG` to `AGTCAC` and `AC` back, both of length `2`, and none of length at least `3`;
  they are tested in `O_2(R₂)` and `O_3(R₂)`. The reads `R₄ = (ACGT, GTA)` have a suffix–prefix
  match of length `2` from `ACGT` to `GTA` and none of length at least `2` from `GTA` to `ACGT`.
* `O_3(R₁)` spells `z₁` along the overlap `AGC`, of length `l₂ = 3`, from `ACGTAGC` to `AGCTACGTA`
  and the overlap `ACGTA` back, and `O_1` of the one-read family `(ACA)` spells the circular string
  `AC` along the loop of the suffix–prefix match `A` of `ACA` with itself.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.CoveragePreservingAssemblyGraphs

open Domains.Biology.ComputationalBiology.CoveragePreservingAssemblyGraphs

/-- The letter `A`. -/
abbrev A : Fin 4 := 0
/-- The letter `C`. -/
abbrev C : Fin 4 := 1
/-- The letter `G`. -/
abbrev G : Fin 4 := 2
/-- The letter `T`. -/
abbrev T : Fin 4 := 3

/-- The arc type of an assembly graph. -/
abbrev ArcType {α V E : Type*} (_ : AssemblyGraph α V E) : Type _ := E

instance {α : Type*} [DecidableEq α] (z x : List α) (s : ℕ) : Decidable (OccursAt z x s) := by
  unfold OccursAt; infer_instance

instance {α : Type*} [DecidableEq α] {n : ℕ} (R : Fin n → List α) (l₁ l₂ : ℕ) (z : List α) :
    Decidable (SufficientlyCovered R l₁ l₂ z) := by
  unfold SufficientlyCovered; infer_instance

instance {α : Type*} [DecidableEq α] {n : ℕ} (R : Fin n → List α) (l₁ l₂ φ : ℕ) (z : List α) :
    Decidable (z ∈ candidates R l₁ l₂ φ) := by
  unfold candidates; infer_instance

instance {V E : Type*} [DecidableEq V] (G : Cslib.Bioinformatics.Assembly.Omnitig.Multigraph V E)
    (w : List E) : Decidable (Cslib.Bioinformatics.Assembly.Omnitig.IsWalk G w) := by
  unfold Cslib.Bioinformatics.Assembly.Omnitig.IsWalk; infer_instance

instance {α V E : Type*} [DecidableEq V] [DecidableEq E] (G : AssemblyGraph α V E) (w : List E) :
    Decidable (IsClosedWalk G w) := by
  unfold IsClosedWalk; infer_instance

/-! ### Closed walks and spelling -/

/-- The cycle `0 → 1 → 2 → 0` (arc `e` goes from `e` to `e + 1`) with labels `AGC`, `GTAC`, `TAAGC`
and weights `2, 3, 4`. -/
def G₃ : AssemblyGraph (Fin 4) (Fin 3) (Fin 3) where
  src e := e
  tgt e := e + 1
  label := ![[A, G, C], [G, T, A, C], [T, A, A, G, C]]
  weight := ![2, 3, 4]

/-- One arc from `0` to `1`, of weight `2`, with labels `CAG` and `G`. -/
def G₂ : AssemblyGraph (Fin 4) (Fin 2) (Fin 1) where
  src _ := 0
  tgt _ := 1
  label := ![[C, A, G], [G]]
  weight _ := 2

/-- One loop of weight `3` at the vertex `1`, labelled `ACGT`; the vertex `0` is labelled `T`. -/
def G₁ : AssemblyGraph (Fin 4) (Fin 2) (Fin 1) where
  src _ := 1
  tgt _ := 1
  label := ![[T], [A, C, G, T]]
  weight _ := 3

example : spelling G₃ [0, 1, 2] = [A, G, G, T, A, T, A, A, G] := by decide
example : spelling G₃ [2, 0] = [T, A, A, G, A, G] := by decide
example : spelling { G₂ with weight := fun _ => 5 } [0] = [C, A, G] := by decide
example : IsClosedWalk G₃ [0, 1, 2] := by decide
example : IsClosedWalk G₃ [1, 2, 0] := by decide
example : ¬ IsClosedWalk G₃ [] := by decide
example : ¬ IsClosedWalk G₃ [0, 2] := by decide
example : ¬ IsClosedWalk G₃ [0, 1] := by decide

/-- `G₃` spells `GGTATAAGA`, the rotation of `AGGTATAAG` by one letter. -/
example : Spells G₃ [G, G, T, A, T, A, A, G, A] := ⟨[0, 1, 2], by decide, by decide⟩

/-- For each arc `e` of `G₃`, the first `w(e)` letters of the label of its source contain no `C`,
so `G₃` does not spell `C`. -/
theorem not_spells_G₃ : ¬ Spells G₃ [C] := by
  rintro ⟨w, -, hw⟩
  have hC : C ∈ spelling G₃ w := hw.symm.mem_iff.1 (List.mem_singleton_self C)
  obtain ⟨e, -, he⟩ := List.mem_flatMap.1 hC
  fin_cases e <;> revert he <;> decide

/-- `G₂` has no closed walk: its only arc does not end where it starts. -/
theorem not_isClosedWalk_G₂ (w : List (Fin 1)) : ¬ IsClosedWalk G₂ w := by
  rintro ⟨hne, -, hcl⟩
  have h := hcl (w.getLast hne) (by simp [List.getLast?_eq_some_getLast hne]) (w.head hne)
    (by simp [List.head?_eq_some_head hne])
  simp [G₂] at h

/-- `G₂` spells nothing. -/
theorem not_spells_G₂ (z : List (Fin 4)) : ¬ Spells G₂ z := fun ⟨w, hw, _⟩ =>
  not_isClosedWalk_G₂ w hw

example : ¬ Spells G₂ [C, A] := not_spells_G₂ _

example : Spells G₁ [G, A, C] := ⟨[0], by decide, by decide⟩

example : List.Perm [A, C, G] [C, A, G] ∧ ¬ [A, C, G] ~r [C, A, G] := by decide

/-- A closed walk of `G₁` with one arc spells `ACG` and a longer one spells at least `6` letters, so
`G₁` does not spell `CAG`, a permutation of `ACG` that is not a rotation of it. -/
example : ¬ Spells G₁ [C, A, G] := by
  rintro ⟨w, ⟨hne, -, -⟩, hw⟩
  have hlen := hw.perm.length_eq
  rcases w with _ | ⟨e, _ | ⟨e', rest⟩⟩
  · exact hne rfl
  · fin_cases e
    revert hw
    decide
  · simp [spelling, G₁] at hlen

/-! ### Occurrences and sufficient coverage -/

/-- The circular string `ACGTAGCT`. -/
abbrev z₁ : List (Fin 4) := [A, C, G, T, A, G, C, T]

/-- The reads `ACGTAGC` and `AGCTACGTA`, starting at the positions `0` and `4` of `z₁`. -/
abbrev R₁ : Fin 2 → List (Fin 4) := ![[A, C, G, T, A, G, C], [A, G, C, T, A, C, G, T, A]]

/-- The reads `ACGTAGC` and `GCTACGTAG`, starting at the positions `0` and `5` of `z₁`. -/
abbrev Rb : Fin 2 → List (Fin 4) := ![[A, C, G, T, A, G, C], [G, C, T, A, C, G, T, A, G]]

/-- The reads `ACGTAGC` and `TAGCTACGT`, starting at the positions `0` and `3` of `z₁`. -/
abbrev Rc : Fin 2 → List (Fin 4) := ![[A, C, G, T, A, G, C], [T, A, G, C, T, A, C, G, T]]

/-- The reads `TAGCTAC` and `CTACGTAGC`, starting at the positions `3` and `6` of `z₁`. -/
abbrev Rd : Fin 2 → List (Fin 4) := ![[T, A, G, C, T, A, C], [C, T, A, C, G, T, A, G, C]]

/-- The reads `ACGTAGC` and `AGCTAC`, starting at the positions `0` and `4` of `z₁`. -/
abbrev Re : Fin 2 → List (Fin 4) := ![[A, C, G, T, A, G, C], [A, G, C, T, A, C]]

example : OccursAt z₁ (R₁ 0) 0 ∧ OccursAt z₁ (R₁ 1) 4 ∧ OccursAt z₁ (Rb 0) 0 ∧
    OccursAt z₁ (Rb 1) 5 ∧ OccursAt z₁ (Rc 0) 0 ∧ OccursAt z₁ (Rc 1) 3 ∧ OccursAt z₁ (Rd 0) 3 ∧
    OccursAt z₁ (Rd 1) 6 ∧ OccursAt z₁ (Re 0) 0 ∧ OccursAt z₁ (Re 1) 4 := by decide
example : OccursAt z₁ (R₁ 1) 4 := by decide
example : OccursAt z₁ (R₁ 1) 12 := by decide
example : ¬ OccursAt z₁ (R₁ 1) 3 := by decide
example : ¬ OccursAt z₁ [A, C, G, A] 0 := by decide
example : ¬ OccursAt z₁ [C, C, G, T] 0 := by decide
example : ¬ OccursAt z₁ [A, C, G, T, A, G, C, T, C] 0 := by decide

example : SufficientlyCovered R₁ 7 3 z₁ := by decide
example : ¬ SufficientlyCovered Rb 7 3 z₁ := by decide
example : ¬ SufficientlyCovered Rc 7 3 z₁ := by decide
example : ¬ SufficientlyCovered Rd 7 3 z₁ := by decide
example : ¬ SufficientlyCovered Re 7 3 z₁ := by decide

example : z₁ ∈ candidates R₁ 7 3 8 := by decide
example : z₁ ∉ candidates R₁ 7 3 6 := by decide
example : z₁ ∉ candidates R₁ 7 3 7 := by decide
example : [] ∉ candidates R₁ 7 3 9 := by decide
example : z₁ ∉ candidates Re 7 3 9 := by decide

/-- With no reads there are no candidates, so every assembly graph over `Fin 4` is
coverage-preserving for `l₁ = 7`, `l₂ = 3` and `φ = 9`. -/
example {V E : Type} (G' : AssemblyGraph (Fin 4) V E) :
    IsCoveragePreserving G' (Fin.elim0 : Fin 0 → List (Fin 4)) 7 3 9 := by
  rintro z ⟨hz, -, hcov⟩
  obtain ⟨s, -, j, -⟩ := hcov 0 (List.length_pos_iff.2 hz)
  exact j.elim0

example : ¬ IsCoveragePreserving G₂ R₁ 7 3 9 := fun h =>
  not_spells_G₂ z₁ (h z₁ (by decide))

/-! ### The de Bruijn graph `B_4(R₁)` -/

example : [A, C, G, T] ∈ readKmers R₁ 4 := by decide
example : [A, G, C, T] ∈ readKmers R₁ 4 := by decide
example : [A, C, G, A] ∉ readKmers R₁ 4 := by decide
example : [A, C, G] ∉ readKmers R₁ 4 := by decide
example : (readKmers R₁ 4).card = 8 := by decide
example : readKmers R₁ 4 = {[A, C, G, T], [C, G, T, A], [G, T, A, G], [T, A, G, C], [A, G, C, T],
    [G, C, T, A], [C, T, A, C], [T, A, C, G]} := by decide

/-- The vertex `ACGT` of `B_4(R₁)`. -/
abbrev v₀ : readKmers R₁ 4 := ⟨[A, C, G, T], by decide⟩
/-- The vertex `CGTA` of `B_4(R₁)`. -/
abbrev v₁ : readKmers R₁ 4 := ⟨[C, G, T, A], by decide⟩
/-- The vertex `GTAG` of `B_4(R₁)`. -/
abbrev v₂ : readKmers R₁ 4 := ⟨[G, T, A, G], by decide⟩
/-- The vertex `TAGC` of `B_4(R₁)`. -/
abbrev v₃ : readKmers R₁ 4 := ⟨[T, A, G, C], by decide⟩
/-- The vertex `AGCT` of `B_4(R₁)`. -/
abbrev v₄ : readKmers R₁ 4 := ⟨[A, G, C, T], by decide⟩
/-- The vertex `GCTA` of `B_4(R₁)`. -/
abbrev v₅ : readKmers R₁ 4 := ⟨[G, C, T, A], by decide⟩
/-- The vertex `CTAC` of `B_4(R₁)`. -/
abbrev v₆ : readKmers R₁ 4 := ⟨[C, T, A, C], by decide⟩
/-- The vertex `TACG` of `B_4(R₁)`. -/
abbrev v₇ : readKmers R₁ 4 := ⟨[T, A, C, G], by decide⟩

example : OccursAt z₁ v₀.1 0 ∧ OccursAt z₁ v₁.1 1 ∧ OccursAt z₁ v₂.1 2 ∧ OccursAt z₁ v₃.1 3 ∧
    OccursAt z₁ v₄.1 4 ∧ OccursAt z₁ v₅.1 5 ∧ OccursAt z₁ v₆.1 6 ∧ OccursAt z₁ v₇.1 7 := by decide

/-- The closed walk of `B_4(R₁)` through the eight `4`-mers of `z₁` in order. -/
def walk₁ : List (ArcType (deBruijnGraph R₁ 4)) :=
  [⟨(v₀, v₁), by decide⟩, ⟨(v₁, v₂), by decide⟩, ⟨(v₂, v₃), by decide⟩, ⟨(v₃, v₄), by decide⟩,
    ⟨(v₄, v₅), by decide⟩, ⟨(v₅, v₆), by decide⟩, ⟨(v₆, v₇), by decide⟩, ⟨(v₇, v₀), by decide⟩]

example : IsClosedWalk (deBruijnGraph R₁ 4) walk₁ := by decide
example : spelling (deBruijnGraph R₁ 4) walk₁ = z₁ := by decide
example : Spells (deBruijnGraph R₁ 4) z₁ := ⟨walk₁, by decide, List.IsRotated.refl _⟩

example : ∃ e, (deBruijnGraph R₁ 4).src e = v₀ ∧ (deBruijnGraph R₁ 4).tgt e = v₁ :=
  ⟨⟨(v₀, v₁), by decide⟩, rfl, rfl⟩

example : ¬ ∃ e, (deBruijnGraph R₁ 4).src e = v₁ ∧ (deBruijnGraph R₁ 4).tgt e = v₀ := by
  rintro ⟨⟨⟨u, v⟩, h⟩, hu, hv⟩
  simp only [deBruijnGraph] at hu hv
  subst hu hv
  revert h
  decide

/-! ### The overlap graphs `O_2(R₂)`, `O_3(R₂)` and `O_2(R₄)` -/

/-- The circular string `ACGAGTC`. -/
abbrev z₂ : List (Fin 4) := [A, C, G, A, G, T, C]

/-- The reads `ACGAG` and `AGTCAC`, starting at the positions `0` and `3` of `z₂`. -/
abbrev R₂ : Fin 2 → List (Fin 4) := ![[A, C, G, A, G], [A, G, T, C, A, C]]

/-- The reads `ACGT` and `GTA`. -/
abbrev R₄ : Fin 2 → List (Fin 4) := ![[A, C, G, T], [G, T, A]]

example : OccursAt z₂ (R₂ 0) 0 ∧ OccursAt z₂ (R₂ 1) 3 := by decide

/-- The closed walk of `O_2(R₂)` along the overlap `AG` from `ACGAG` to `AGTCAC` and the overlap
`AC` back. -/
def walk₂ : List (ArcType (overlapGraph R₂ 2)) :=
  [⟨(0, 1, 2), by decide, ⟨_, rfl⟩, ⟨_, rfl⟩, by decide, by decide, by decide⟩,
    ⟨(1, 0, 2), by decide, ⟨_, rfl⟩, ⟨_, rfl⟩, by decide, by decide, by decide⟩]

example : IsClosedWalk (overlapGraph R₂ 2) walk₂ := by decide
example : spelling (overlapGraph R₂ 2) walk₂ = z₂ := by decide
example : Spells (overlapGraph R₂ 2) z₂ := ⟨walk₂, by decide, List.IsRotated.refl _⟩

/-- `R₂` has no suffix–prefix match of length at least `3`, so `O_3(R₂)` has no arc. -/
theorem no_arc_R₂ (a : ArcType (overlapGraph R₂ 3)) : False := by
  obtain ⟨⟨i, j, ℓ⟩, hk, -, -, -, hlt, heq⟩ := a
  change 3 ≤ ℓ at hk
  change ℓ < min (R₂ i).length (R₂ j).length at hlt
  change (R₂ i).rtake ℓ = (R₂ j).take ℓ at heq
  have h6 : ℓ < 6 := lt_of_lt_of_le hlt (by fin_cases i <;> fin_cases j <;> decide)
  interval_cases ℓ <;> fin_cases i <;> fin_cases j <;> revert hlt heq <;> decide

example : ¬ Spells (overlapGraph R₂ 3) z₂ := by
  rintro ⟨w, ⟨hne, -, -⟩, -⟩
  obtain ⟨a, -⟩ := List.exists_mem_of_ne_nil w hne
  exact no_arc_R₂ a

example : ∃ e, (overlapGraph R₄ 2).src e = 0 ∧ (overlapGraph R₄ 2).tgt e = 1 :=
  ⟨⟨(0, 1, 2), by decide, ⟨_, rfl⟩, ⟨_, rfl⟩, by decide, by decide, by decide⟩, rfl, rfl⟩

example : ¬ ∃ e, (overlapGraph R₄ 2).src e = 1 ∧ (overlapGraph R₄ 2).tgt e = 0 := by
  rintro ⟨⟨⟨i, j, ℓ⟩, hk, _, _, _, hlt, heq⟩, hi, hj⟩
  change i = 1 at hi
  change j = 0 at hj
  subst hi hj
  change 2 ≤ ℓ at hk
  have h3 : ℓ < 3 := lt_of_lt_of_le hlt (min_le_left _ _)
  change (R₄ 1).rtake ℓ = (R₄ 0).take ℓ at heq
  interval_cases ℓ
  revert heq
  decide

/-- The closed walk of `O_3(R₁)` along the overlap `AGC` from `ACGTAGC` to `AGCTACGTA` and the
overlap `ACGTA` back. -/
def walk₃ : List (ArcType (overlapGraph R₁ 3)) :=
  [⟨(0, 1, 3), by decide, ⟨_, rfl⟩, ⟨_, rfl⟩, by decide, by decide, by decide⟩,
    ⟨(1, 0, 5), by decide, ⟨_, rfl⟩, ⟨_, rfl⟩, by decide, by decide, by decide⟩]

example : IsClosedWalk (overlapGraph R₁ 3) walk₃ := by decide
example : spelling (overlapGraph R₁ 3) walk₃ = z₁ := by decide

/-- The read `ACA` has the suffix–prefix match `A` with itself, so `O_1` of the one-read family
`(ACA)` spells the circular string `AC` along a loop. -/
example : Spells (overlapGraph ![[A, C, A]] 1) [A, C] :=
  ⟨[⟨(0, 0, 1), by decide, ⟨_, rfl⟩, ⟨_, rfl⟩, by decide, by decide, by decide⟩], by decide,
    by decide⟩

end DomainsTest.Biology.ComputationalBiology.CoveragePreservingAssemblyGraphs
