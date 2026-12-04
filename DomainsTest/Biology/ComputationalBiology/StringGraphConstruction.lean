/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.StringGraphConstruction

/-!
# Tests for the external-memory string graph construction

Concrete checks of every definition of
`Domains.Biology.ComputationalBiology.StringGraphConstruction`. On the reads `x = 123`, `y = 234`
and `w = 345` over `ℕ` (`R3`), the arc `(x, y, 2)` is an arc of the string graph and the arc
`(x, w, 1)` is reducible through `y`. On `R3' = {12, 23, 34}`, the triple `(12, 34, 0)` is not an
arc although a path from `12` to `34` spells `12`. On `R4 = {123, 343, 356}`, the arc
`(123, 356, 1)` is not reducible although a second path from `123` to `356` goes through `343`.

Substring-freeness is tested on a read inside another read; left and right extensions on reads of
different lengths; paths on a wrong endpoint, a broken chain, a non-arc first or only step and
the empty list; string intervals on a small sorted list; the interval test against both
conjuncts and against unreversed labels; and the reduction on the divisibility test over
`[2, 3, 4, 5, 6]` with chunk sizes `1`, `2` and `3` and over `[2, 3]` with chunk size `1`, and on
the arcs entering `w`.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.StringGraphConstruction

open Domains.Biology.ComputationalBiology.StringGraphConstruction
open Cslib.Bioinformatics.Assembly.SuffixPrefixMatch

/-- **Three overlapping reads.** The read set `{123, 234, 345}`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2 (overlap graph). -/
def R3 : Set (List ℕ) := {[1, 2, 3], [2, 3, 4], [3, 4, 5]}

/-- **Reversed suffixes of the three reads.** Every suffix of the reversed reads `321`, `432` and
`543`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2 (string intervals on
the reversed reads). -/
def Lr3 : List (List ℕ) :=
  [[3, 2, 1], [2, 1], [1], [], [4, 3, 2], [3, 2], [2], [], [5, 4, 3], [4, 3], [3], []]

/-- **Divisibility test.** `a` reduces `b` when `a` is a proper divisor of `b`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 4, Algorithm 5 (a test
on the arcs entering one read). -/
def redDiv (a b : ℕ) : Bool := decide (a ∣ b ∧ a < b)

private theorem mem_R3 {r : List ℕ} :
    r ∈ R3 ↔ r = [1, 2, 3] ∨ r = [2, 3, 4] ∨ r = [3, 4, 5] := by
  simp [R3]

private theorem isSPM_R3 {r t : List ℕ} {ℓ : ℕ} (hr : r ∈ R3) (ht : t ∈ R3) (h1 : 1 ≤ ℓ)
    (h2 : ℓ < min r.length t.length) (h3 : r.rtake ℓ = t.take ℓ) : IsSPM R3 r t ℓ :=
  ⟨hr, ht, h1, h2, h3⟩

private theorem labels_ne_nil {A : List ℕ → List ℕ → ℕ → Prop}
    (hA : ∀ r t ℓ, A r t ℓ → ℓ < r.length) {x y : List ℕ} {p : List (Arc ℕ)}
    (hp : IsPath A x y p) : labels p ≠ [] := by
  intro he
  have h0 := congrArg List.length he
  cases hp with
  | @single r t ℓ h =>
    have := hA _ _ _ h
    simp only [labels, leftExtension, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, length_rdrop, List.length_nil] at h0
    omega
  | @cons r s t ℓ p h _ =>
    have := hA _ _ _ h
    simp only [labels, leftExtension, List.map_cons, List.flatten_cons, List.length_append,
      length_rdrop, List.length_nil] at h0
    omega

-- Substring-freeness.
example : SubstringFree R3 := by
  intro r hr s hs h
  rw [mem_R3] at hr hs
  rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;>
    first | rfl | (exfalso; revert h; decide)

example : ¬SubstringFree ({[2], [1, 2, 3]} : Set (List ℕ)) := by
  intro h
  have := h [2] (by simp) [1, 2, 3] (by simp) ⟨[1], [3], rfl⟩
  simp at this

-- Left and right extensions.
example : leftExtension ([1, 2, 3, 4, 5], [4, 5, 6], 2) = [1, 2, 3] := by decide
example : rightExtension ([1, 2], [2, 3, 4, 5], 1) = [3, 4, 5] := by decide

-- Labels and assemblies.
example : labels [([1, 2, 3], [2, 3, 4], 2), ([2, 3, 4], [3, 4, 5], 2)] = [1, 2] := by decide
example : labels [([2, 3, 4], [3, 4, 5], 2), ([1, 2, 3], [2, 3, 4], 2)] = [2, 1] := by decide
example : assembly [([1, 2, 3], [2, 3, 4], 2), ([2, 3, 4], [3, 4, 5], 2)] [3, 4, 5] =
    [1, 2, 3, 4, 5] := by decide

-- Paths.
private theorem arc_xy : IsSPM R3 [1, 2, 3] [2, 3, 4] 2 :=
  isSPM_R3 (by simp [R3]) (by simp [R3]) (by decide) (by decide) (by decide)

private theorem arc_yw : IsSPM R3 [2, 3, 4] [3, 4, 5] 2 :=
  isSPM_R3 (by simp [R3]) (by simp [R3]) (by decide) (by decide) (by decide)

private theorem arc_xw : IsSPM R3 [1, 2, 3] [3, 4, 5] 1 :=
  isSPM_R3 (by simp [R3]) (by simp [R3]) (by decide) (by decide) (by decide)

example : IsPath (IsSPM R3) [1, 2, 3] [3, 4, 5]
    [([1, 2, 3], [2, 3, 4], 2), ([2, 3, 4], [3, 4, 5], 2)] :=
  .cons arc_xy (.single arc_yw)

example : ¬IsPath (IsSPM R3) [1, 2, 3] [3, 4, 5] [([1, 2, 3], [2, 3, 4], 2)] := by
  intro h
  cases h with
  | cons _ h' => cases h'

example : ¬IsPath (IsSPM R3) [1, 2, 3] [3, 4, 5]
    [([1, 2, 3], [2, 3, 4], 2), ([1, 2, 3], [3, 4, 5], 1)] := by
  intro h
  cases h with
  | cons _ h' => cases h'

example : ¬IsPath (IsSPM R3) [1, 2, 3] [2, 3, 4] [([1, 2, 3], [2, 3, 4], 1)] := by
  intro h
  cases h with
  | single h => exact absurd h.2.2.2.2 (by decide)
  | cons _ h' => cases h'

example : ¬IsPath (IsSPM R3) [1, 2, 3] [3, 4, 5]
    [([1, 2, 3], [2, 3, 4], 1), ([2, 3, 4], [3, 4, 5], 2)] := by
  intro h
  cases h with
  | cons h _ => exact absurd h.2.2.2.2 (by decide)

example : ¬IsPath (IsSPM R3) [1, 2, 3] [1, 2, 3] [] := by
  intro h
  cases h

-- Reducible arcs and the string graph.
/-- **Three reads in a chain.** The read set `{12, 23, 34}`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2 (reducible arcs). -/
def R3' : Set (List ℕ) := {[1, 2], [2, 3], [3, 4]}

example : IsPath (IsSPM R3') [1, 2] [3, 4] [([1, 2], [2, 3], 1), ([2, 3], [3, 4], 1)] ∧
    assembly [([1, 2], [2, 3], 1), ([2, 3], [3, 4], 1)] [3, 4] = [1, 2].rdrop 0 ++ [3, 4] :=
  ⟨.cons ⟨by simp [R3'], by simp [R3'], by decide, by decide, by decide⟩
    (.single ⟨by simp [R3'], by simp [R3'], by decide, by decide, by decide⟩), by decide⟩

-- The path above spells `[1, 2]`, but `([1, 2], [3, 4], 0)` is not an arc.
example : ¬IsReducible R3' [1, 2] [3, 4] 0 := fun h => absurd h.1.2.2.1 (by decide)

example : ¬IsStringArc R3 [1, 2, 3] [2, 3, 4] 1 := fun h => absurd h.1.2.2.2.2 (by decide)

example : IsReducible R3 [1, 2, 3] [3, 4, 5] 1 :=
  ⟨arc_xw, _, .cons arc_xy (.single arc_yw), by decide, by decide⟩

private theorem not_isReducible_xy : ¬IsReducible R3 [1, 2, 3] [2, 3, 4] 2 := by
  rintro ⟨-, p, hp, hne, hasm⟩
  have hA : ∀ r t ℓ, IsSPM R3 r t ℓ → ℓ < r.length := fun r t ℓ h => IsSPM.lt_length_left h
  cases hp with
  | @single _ _ ℓ h =>
    have h2 := IsSPM.lt_length_left h
    have h1 : 1 ≤ ℓ := h.2.2.1
    simp only [assembly, labels, leftExtension, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_left_inj] at hasm
    simp only [List.length_cons, List.length_nil] at h2
    obtain rfl | rfl : ℓ = 1 ∨ ℓ = 2 := by omega
    · exact absurd hasm (by decide)
    · exact hne rfl
  | @cons _ s _ ℓ p h hp' =>
    have h1 := IsSPM.lt_length_left h
    have h2 : 1 ≤ ℓ := h.2.2.1
    have h3 := labels_ne_nil hA hp'
    have := congrArg List.length hasm
    simp only [assembly, labels, leftExtension, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.length_append, length_rdrop] at this h3
    have := List.length_pos_iff.2 h3
    simp only [List.length_cons, List.length_nil] at h1 this
    omega

example : IsStringArc R3 [1, 2, 3] [2, 3, 4] 2 := ⟨arc_xy, not_isReducible_xy⟩

example : ¬IsStringArc R3 [1, 2, 3] [3, 4, 5] 1 :=
  fun h => h.2 ⟨arc_xw, _, .cons arc_xy (.single arc_yw), by decide, by decide⟩

/-- **A read with a self-overlap.** The read set `{123, 343, 356}`: the read `343` overlaps itself
and `356`, so `123` reaches `356` directly and through `343`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2 (reducible arcs). -/
def R4 : Set (List ℕ) := {[1, 2, 3], [3, 4, 3], [3, 5, 6]}

-- The path through `343` spells `1234`, not the label `12` of the arc `(123, 356, 1)`.
example : IsPath (IsSPM R4) [1, 2, 3] [3, 5, 6]
      [([1, 2, 3], [3, 4, 3], 1), ([3, 4, 3], [3, 5, 6], 1)] ∧
    labels [([1, 2, 3], [3, 4, 3], 1), ([3, 4, 3], [3, 5, 6], 1)] = [1, 2, 3, 4] :=
  ⟨.cons ⟨by simp [R4], by simp [R4], by decide, by decide, by decide⟩
    (.single ⟨by simp [R4], by simp [R4], by decide, by decide, by decide⟩), by decide⟩

example : ¬IsReducible R4 [1, 2, 3] [3, 5, 6] 1 := by
  rintro ⟨-, p, hp, hne, hasm⟩
  have hA : ∀ r t ℓ, IsSPM R4 r t ℓ → ℓ < r.length := fun r t ℓ h => IsSPM.lt_length_left h
  cases hp with
  | @single _ _ ℓ h =>
    have h2 := IsSPM.lt_length_left h
    have h1 : 1 ≤ ℓ := h.2.2.1
    simp only [assembly, labels, leftExtension, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_left_inj] at hasm
    simp only [List.length_cons, List.length_nil] at h2
    obtain rfl | rfl : ℓ = 1 ∨ ℓ = 2 := by omega
    · exact hne rfl
    · exact absurd hasm (by decide)
  | @cons _ s _ ℓ p h hp' =>
    have h1 := IsSPM.lt_length_left h
    have h2 : 1 ≤ ℓ := h.2.2.1
    have h3 := labels_ne_nil hA hp'
    have hl := congrArg List.length hasm
    simp only [assembly, labels, leftExtension, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.length_append, length_rdrop] at hl h3
    have := List.length_pos_iff.2 h3
    simp only [List.length_cons, List.length_nil] at h1 hl
    -- The first arc would have the one-letter label `1`, so `s` would start with `23`.
    obtain rfl : ℓ = 2 := by omega
    have hs : s ∈ R4 := h.2.1
    have hst : [1, 2, 3].rtake 2 = s.take 2 := h.2.2.2.2
    simp only [R4, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl <;> exact absurd hst (by decide)

-- String intervals.
example : qInterval [[1], [1, 2], [2]] [1] = {0, 1} := by decide
example : qInterval [[1], [1, 2], [2]] [1, 2] = {1} := by decide
example : qInterval [[1], [1, 2], [2]] [] = Finset.univ := by decide

-- The interval test.
example : intervalTest Lr3 ([2, 3, 4], [3, 4, 5], 2) ([1, 2, 3], [3, 4, 5], 1) = true := by
  decide
example : intervalTest Lr3 ([1, 2, 3], [3, 4, 5], 1) ([2, 3, 4], [3, 4, 5], 2) = false := by
  decide
example : intervalTest Lr3 ([2, 3, 4], [3, 4, 5], 2) ([2, 3, 4], [3, 4, 5], 2) = false := by
  decide
example : intervalTest Lr3 ([1, 2, 3], [2, 3, 4], 2) ([1, 2, 3], [3, 4, 5], 1) = false := by
  decide
example : intervalTest [[2, 1]] ([5, 9], [9], 1) ([1, 2, 3], [3], 1) = false := by decide

-- One pass of the reduction.
example : reducePass 2 redDiv [(2, false), (3, false), (4, false), (5, false), (6, false)] [] =
    ([(2, true), (3, true), (4, true), (5, false), (6, true)], [2, 3]) := by decide
example : reducePass 1 redDiv [(2, true), (3, false), (4, false)] [] =
    ([(2, true), (3, true), (4, false)], [3]) := by decide
example : reducePass 2 redDiv [(4, false), (5, false)] [2] =
    ([(4, true), (5, true)], [2, 5]) := by decide

-- The reduction loop, its passes and its records.
example : reduceLoop 2 redDiv 5 [(2, true), (3, false), (4, false), (6, false)] =
    ([3, 4], 1) := by decide
example : reduceArcs 1 redDiv [2, 3, 4, 5, 6] = ([2, 3, 5], 3) := by decide
-- Two elements that no element reduces take one pass each with chunk size `1`.
example : reduceArcs 1 redDiv [2, 3] = ([2, 3], 2) := by decide
example : reduceArcs 2 redDiv [2, 3, 4, 5, 6] = ([2, 3, 5], 2) := by decide
example : reduceArcs 3 redDiv [2, 3, 4, 5, 6] = ([2, 3, 5], 1) := by decide
example : reduceRecords 1 redDiv [2, 3, 4, 5, 6] = 45 := by decide
example : reduceRecords 2 redDiv [2, 3, 4, 5, 6] = 30 := by decide

-- The arcs entering `w = 345`, ordered by left-extension length: only `(y, w, 2)` is kept.
example : reduceArcs 1 (intervalTest Lr3)
    [([2, 3, 4], [3, 4, 5], 2), ([1, 2, 3], [3, 4, 5], 1)] =
      ([([2, 3, 4], [3, 4, 5], 2)], 1) := by
  decide

end DomainsTest.Biology.ComputationalBiology.StringGraphConstruction
