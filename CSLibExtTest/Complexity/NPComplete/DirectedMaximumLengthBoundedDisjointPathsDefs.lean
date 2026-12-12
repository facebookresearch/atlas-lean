/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPathsDefs

namespace MetaMathlibExt.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPaths

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open DirectedTwoDisjointConnectingPaths (IsDirectedPath)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DirectedMaximumLengthBoundedDisjointPathsInstance) :
    directedMaximumLengthBoundedDisjointPathsDec (bitEncode i) = true ↔
      WellFormed i ∧ DirectedMaximumLengthBoundedDisjointPathsFeasible i := by
  simp [directedMaximumLengthBoundedDisjointPathsDec, bitDecode_bitEncode]

/-- A directed path between distinct vertices leaves its start along an arc to a vertex on it. -/
private theorem second {A : List (ℕ × ℕ)} {s t : ℕ} {p : List ℕ}
    (h : IsDirectedPath A s t p) (hst : s ≠ t) : ∃ b, (s, b) ∈ A ∧ b ∈ p := by
  obtain ⟨hh, hl, -, hc⟩ := h
  rcases p with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at hh
  · simp at hh hl
    exact absurd (hh.symm.trans hl) hst
  · simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    exact ⟨b, (List.isChain_cons_cons.mp hc).1, by simp⟩

/-- The start and the end of a directed path lie on it. -/
private theorem ends_mem {A : List (ℕ × ℕ)} {s t : ℕ} {p : List ℕ}
    (h : IsDirectedPath A s t p) : s ∈ p ∧ t ∈ p :=
  ⟨List.mem_of_mem_head? h.1, List.mem_of_mem_getLast? h.2.1⟩

/-- The path `0 → 1 → 2` with `s = 0`, `t = 2`, `J = 1` path and at most `K` arcs. -/
private abbrev line (K : ℕ) : DirectedMaximumLengthBoundedDisjointPathsInstance :=
  (3, [(0, 1), (1, 2)], 0, 2, 1, K)

/-- `line K` is well formed for `0 < K ≤ 3`. -/
private theorem line_wellFormed (K : ℕ) (h₀ : 0 < K) (h₃ : K ≤ 3) : WellFormed (line K) := by
  dsimp only [line, WellFormed]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, h₀, h₃⟩

/-- `[0, 1, 2]` is a directed path from `0` to `2`. -/
private theorem line_path : IsDirectedPath [(0, 1), (1, 2)] 0 2 [0, 1, 2] := by
  unfold IsDirectedPath; decide

/-- With `K = 2` the path `[0, 1, 2]` is short enough. -/
private theorem line_two_feasible : DirectedMaximumLengthBoundedDisjointPathsFeasible (line 2) :=
  ⟨fun _ => [0, 1, 2], fun a b _ => Subsingleton.elim a b,
    fun _ => ⟨line_path, show ([0, 1, 2] : List ℕ).length ≤ 2 + 1 by decide⟩,
    fun j j' h => absurd (Subsingleton.elim j j') h⟩

/-- With `K = 1` a path from `0` to `2` must also pass `1`, so it has three vertices, too many. -/
private theorem line_one_infeasible :
    ¬ DirectedMaximumLengthBoundedDisjointPathsFeasible (line 1) := by
  rintro ⟨paths, -, hp, -⟩
  obtain ⟨hpath, hlen⟩ := hp 0
  obtain ⟨b, hb, hbp⟩ := second hpath (by decide)
  simp at hb
  subst hb
  have h02 := ends_mem hpath
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ (paths 0).toFinset := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [h02.1, h02.2, hbp]
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hpath.2.2.1] at this
  change _ ≤ 1 + 1 at hlen
  simp at this
  omega

/-- The decision problem accepts the encoding of `line 2`. -/
example : directedMaximumLengthBoundedDisjointPathsDec (bitEncode (line 2)) = true := by
  simp [directedMaximumLengthBoundedDisjointPathsDec, bitDecode_bitEncode,
    line_wellFormed 2 (by decide) (by decide), line_two_feasible]

/-- It rejects the encoding of the well-formed instance `line 1`. -/
example : WellFormed (line 1) ∧
    directedMaximumLengthBoundedDisjointPathsDec (bitEncode (line 1)) = false :=
  ⟨line_wellFormed 1 (by decide) (by decide), by
    simp [directedMaximumLengthBoundedDisjointPathsDec, bitDecode_bitEncode,
      line_one_infeasible]⟩

/-- Two internally disjoint paths `0 → 1 → 3` and `0 → 2 → 3`, `J = 2`, `K = 2`. -/
private abbrev diamond : DirectedMaximumLengthBoundedDisjointPathsInstance :=
  (4, [(0, 1), (1, 3), (0, 2), (2, 3)], 0, 3, 2, 2)

/-- `diamond` has two paths sharing only `s` and `t`. -/
example : WellFormed diamond ∧ DirectedMaximumLengthBoundedDisjointPathsFeasible diamond := by
  refine ⟨by unfold WellFormed; decide, fun j => if (j : ℕ) = 0 then [0, 1, 3] else [0, 2, 3],
    ?_, ?_, ?_⟩
  · intro a b h; revert a b; decide
  · intro j; revert j; unfold IsDirectedPath; decide
  · decide

/-- Malformed: `J = 0` paths. The feasibility predicate holds vacuously. -/
example : DirectedMaximumLengthBoundedDisjointPathsFeasible (2, [], 0, 1, 0, 1) ∧
    ¬ WellFormed ((2, [], 0, 1, 0, 1) : DirectedMaximumLengthBoundedDisjointPathsInstance) :=
  ⟨⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩,
    by unfold WellFormed; decide⟩

/-- Malformed: `s = t`, and the bound `K = 4` above the vertex count `3`. -/
example : ¬ WellFormed ((3, [(0, 1)], 1, 1, 1, 1) :
      DirectedMaximumLengthBoundedDisjointPathsInstance) ∧
    ¬ WellFormed (line 4) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : directedMaximumLengthBoundedDisjointPathsDec [true] = false := by
  have h : bitDecode (α := DirectedMaximumLengthBoundedDisjointPathsInstance) [true] = none := rfl
  simp [directedMaximumLengthBoundedDisjointPathsDec, h]

end MetaMathlibExt.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPaths
