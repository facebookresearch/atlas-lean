/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.BigOperators

/-!
# State complexity of exact majority reporting on insertion streams

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.5, Definition 22.5.3 and Theorem 22.5.4, p. 424. The book
states an asymptotic space lower bound for deterministic exact hot-item reporting. Here
strict-majority reporting on insertion-only streams already requires exponentially many states
in the universe size.
-/

namespace Cslib.Algorithms.Streaming

private def bitPrefix {m : ℕ} (b : Fin m → Bool) := List.ofFn fun j ↦ (j, b j)

private lemma prefix_count {m : ℕ} (b : Fin m → Bool) (j : Fin m) :
    (bitPrefix b).count (j, true) = if b j then 1 else 0 := by
  have hmem : (j, true) ∈ bitPrefix b ↔ b j = true := by
    simp [bitPrefix, List.mem_ofFn, Prod.ext_iff]
  have hnodup : (bitPrefix b).Nodup := List.nodup_ofFn_ofInjective fun _ _ h ↦ congrArg Prod.fst h
  by_cases h : b j = true
  · simpa [h] using List.count_eq_one_of_mem hnodup (hmem.mpr h)
  · simpa [h] using List.count_eq_zero.mpr (hmem.not.mpr h)

private lemma query_majority {m : ℕ} (hm : 1 ≤ m) (b : Fin m → Bool) (j : Fin m) :
    let s := bitPrefix b ++ List.replicate (m - 1) (j, true)
    s.length < 2 * s.count (j, true) ↔ b j = true := by
  simp only [List.length_append, List.length_replicate, List.count_append, prefix_count,
    List.count_replicate_self, show (bitPrefix b).length = m by simp [bitPrefix]]
  cases b j <;> simp <;> omega

/-- **State lower bound for exact majority reporting.** Let the item universe consist of the $2m$
pairs $(j,b)$ for $j<m$ and a bit $b$, with $m\ge1$. A deterministic one-pass algorithm with a
finite state set starts at `init`, applies `step` once per insertion, then reads a set of items
from `report`. If on every stream of length at most $2m-1$ this set consists exactly of the
items occurring more than half the time, the state set has at least $2^m$ elements. Thus a
fixed-width state representation requires at least $m$ bits.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.5, Definition 22.5.3 and Theorem 22.5.4, p. 424. The book
states a linear-space lower bound for exact one-pass reporting. Here the unit-insertion case
d=2 is proved by distinguishing at least 2^m states for a universe of 2m items, giving the
explicit m-bit bound. -/
public theorem two_pow_le_card_of_exact_majority {m : ℕ} (hm : 1 ≤ m) {State : Type*}
    [Fintype State] (init : State) (step : State → Fin m × Bool → State)
    (report : State → Finset (Fin m × Bool))
    (hexact : ∀ (s : List (Fin m × Bool)), s.length < 2 * m → ∀ a : Fin m × Bool,
      a ∈ report (s.foldl step init) ↔ s.length < 2 * s.count a) :
    2 ^ m ≤ Fintype.card State := by
  let state (b : Fin m → Bool) := (bitPrefix b).foldl step init
  have hinj : Function.Injective state := by
    intro b c he
    funext j
    let tail := List.replicate (m - 1) (j, true)
    have hlen (d : Fin m → Bool) : (bitPrefix d ++ tail).length < 2 * m := by
      simp only [List.length_append, List.length_replicate, tail,
        show (bitPrefix d).length = m by simp [bitPrefix]]
      omega
    have hstate : (bitPrefix b ++ tail).foldl step init = (bitPrefix c ++ tail).foldl step init :=
      by simpa only [List.foldl_append] using congrArg (tail.foldl step) he
    have hbit : b j = true ↔ c j = true := calc
      b j = true ↔ (j, true) ∈ report ((bitPrefix b ++ tail).foldl step init) :=
        (query_majority hm b j).symm.trans (hexact _ (hlen b) _).symm
      _ ↔ (j, true) ∈ report ((bitPrefix c ++ tail).foldl step init) := by rw [hstate]
      _ ↔ c j = true := (hexact _ (hlen c) _).trans (query_majority hm c j)
    exact Bool.eq_iff_iff.mpr hbit
  simpa using Fintype.card_le_of_injective state hinj

end Cslib.Algorithms.Streaming
