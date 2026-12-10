/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RoutingWithMustPairsDefs

namespace MetaMathlibExt.Complexity.NPComplete.RoutingWithMustPairs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PathWithForbiddenPairs.PathWithForbiddenPairsInstance) :
    routingWithMustPairsDec (bitEncode i) = true ↔
      WellFormed i ∧ RoutingWithMustPairsFeasible i := by
  simp [routingWithMustPairsDec, bitDecode_bitEncode]

/-- A vertex of a chain other than its last one has an arc out of it. -/
private theorem exists_next {R : ℕ → ℕ → Prop} :
    ∀ {p : List ℕ}, p.IsChain R → ∀ x ∈ p, p.getLast? ≠ some x → ∃ y, R x y
  | [], _, x, hx, _ => absurd hx (by simp)
  | [a], _, x, hx, hl => by
    simp only [List.mem_singleton] at hx
    subst hx
    exact absurd rfl hl
  | a :: b :: l, hc, x, hx, hl => by
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, hc.1⟩
    · exact exists_next hc.2 x hx (by simpa using hl)

/-- When every arc goes from a smaller to a larger vertex, a nonempty chain of arcs does too. -/
private theorem lt_of_transGen {A : List (ℕ × ℕ)} (h : ∀ a ∈ A, a.1 < a.2) {u v : ℕ}
    (huv : Relation.TransGen (fun u w => (u, w) ∈ A) u v) : u < v := by
  induction huv with
  | single h' => exact h _ h'
  | tail _ h' ih => exact ih.trans (h _ h')

/-- The arcs `0 → 1` and `0 → 2`, from `0` to `1`, with must pairs `M`. -/
private abbrev fork (M : List (ℕ × ℕ)) : PathWithForbiddenPairs.PathWithForbiddenPairsInstance :=
  (3, [(0, 1), (0, 2)], 0, 1, M)

/-- The fork has no directed cycle. -/
private theorem fork_acyclic (M : List (ℕ × ℕ)) :
    ∀ v, ¬ Relation.TransGen (fun u w => (u, w) ∈ (fork M).2.1) v v :=
  fun v h => lt_irrefl v (lt_of_transGen
    (show ∀ a ∈ ([(0, 1), (0, 2)] : List (ℕ × ℕ)), a.1 < a.2 by decide) h)

/-- The must pair `(0, 1)` is met by the direct path `0, 1`: accepted. -/
example : routingWithMustPairsDec (bitEncode (fork [(0, 1)])) = true := by
  have hw : WellFormed (fork [(0, 1)]) :=
    ⟨by unfold PathWithForbiddenPairs.WellFormed; decide, fork_acyclic _,
      by simp only [List.mem_singleton, forall_eq]; exact .single (by simp)⟩
  have hf : RoutingWithMustPairsFeasible (fork [(0, 1)]) :=
    ⟨[0, 1], ⟨rfl, rfl, by decide, by simp⟩, by simp⟩
  simp [routingWithMustPairsDec, bitDecode_bitEncode, hw, hf]

/-- The must pair `(0, 2)` forces `2` onto any path from `0`, but no arc leaves `2`, so no path
reaches `1` through it: the well-formed instance is rejected. -/
example : WellFormed (fork [(0, 2)]) ∧
    routingWithMustPairsDec (bitEncode (fork [(0, 2)])) = false := by
  have h : ¬ RoutingWithMustPairsFeasible (fork [(0, 2)]) := by
    rintro ⟨p, ⟨hs, ht, -, hc⟩, hm⟩
    have h2 : 2 ∈ p := hm (0, 2) (by simp) (List.mem_of_mem_head? hs)
    obtain ⟨y, hy⟩ := exists_next hc 2 h2 (by rw [ht]; decide)
    simp at hy
  exact ⟨⟨by unfold PathWithForbiddenPairs.WellFormed; decide, fork_acyclic _,
      by simp only [List.mem_singleton, forall_eq]; exact .single (by simp)⟩,
    by simp [routingWithMustPairsDec, bitDecode_bitEncode, h]⟩

/-- A must pair only binds when its first vertex is on the path: `(2, 1)` is met by `0, 1`. -/
example : RoutingWithMustPairsFeasible (fork [(2, 1)]) :=
  ⟨[0, 1], ⟨rfl, rfl, by decide, by simp⟩, by simp⟩

/-- The second vertex of a must pair must be reachable from its first: `(1, 0)` is malformed,
although the path `0, 1` meets it. -/
example : RoutingWithMustPairsFeasible (fork [(1, 0)]) ∧ ¬ WellFormed (fork [(1, 0)]) := by
  refine ⟨⟨[0, 1], ⟨rfl, rfl, by decide, by simp⟩, by simp⟩, fun h => ?_⟩
  have := h.2.2 (1, 0) (by simp)
  exact absurd (lt_of_transGen (show ∀ a ∈ ([(0, 1), (0, 2)] : List (ℕ × ℕ)), a.1 < a.2 by decide)
    this) (by decide)

/-- A directed cycle is malformed. -/
example :
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 0, 1,
        []) : PathWithForbiddenPairs.PathWithForbiddenPairsInstance) :=
  fun h => h.2.1 0 (.tail (b := 1) (.single (by simp)) (by simp))

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : routingWithMustPairsDec [true] = false := by
  have h :
      bitDecode
        (α := PathWithForbiddenPairs.PathWithForbiddenPairsInstance) [true] = none := rfl
  simp [routingWithMustPairsDec, h]

end MetaMathlibExt.Complexity.NPComplete.RoutingWithMustPairs
