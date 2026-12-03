/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Basic

/-!
# The conjugacy equation `x z = z y`

A word `x` is conjugate to a word `y` when `x = u v` and `y = v u` for some words `u` and `v`.
For a nonempty word `x`, the word equation `x z = z y` describes exactly the conjugates: it holds
if and only if `x = u v`, `y = v u` and `z = (u v)^k u` for some words `u`, `v` and some `k ≥ 0`.
Words are lists, and the `k`-th power of a word `w` is the concatenation
`(List.replicate k w).flatten` of `k` copies of `w`.

## Main results

* `MetaMathlibExt.append_eq_append_iff_conjugate`: for a nonempty word `x`,
  `x ++ z = z ++ y` if and only if `x = u ++ v`, `y = v ++ u` and
  `z = (List.replicate k (u ++ v)).flatten ++ u` for some words `u`, `v` and some `k`. The
  forward direction is Lemma 2 of Lyndon and Schützenberger, and the proof here follows theirs:
  an induction on the length of `z`, splitting with F. W. Levi's lemma, their Lemma 1 (here
  `List.append_eq_append_iff`). The converse is a computation.

Hasan, Wu, Watson and Zhang meet the same equation, `d₁ S = S d₂` for two equivalent indels, and
treat it by three cases on the length of `S` to show that `d₂` is a cyclic permutation of `d₁`
(the proof of their Theorem 1).

## References

* R. C. Lyndon and M.-P. Schützenberger, "The equation `a^M = b^N c^P` in a free group",
  Michigan Mathematical Journal 9 (1962), 289–298, §2, Lemmas 1 and 2 (p. 290).
* M. S. Hasan, X. Wu, L. T. Watson and L. Zhang, "UPS-indel: a Universal Positioning System for
  Indels", Scientific Reports 7 (2017), 14106, proof of Theorem 1.
-/

namespace MetaMathlibExt

public section

variable {α : Type*}

/-- A power of a word commutes with the word. -/
private theorem flatten_replicate_append_self (w : List α) (k : ℕ) :
    (List.replicate k w).flatten ++ w = w ++ (List.replicate k w).flatten := by
  rw [← List.flatten_concat, ← List.replicate_succ', List.replicate_succ, List.flatten_cons]

/-- **The conjugacy equation in a free monoid.** Let `x`, `y` and `z` be words (lists) over a
type `α`, with `x` nonempty. Then `x ++ z = z ++ y` if and only if there are words `u` and `v`
over `α` and a natural number `k` with `x = u ++ v`, `y = v ++ u` and
`z = (List.replicate k (u ++ v)).flatten ++ u`, that is, `z = (u v)^k u`, the concatenation of
`k` copies of `u ++ v` followed by `u`. The words `u` and `v` may be empty, and `k` may be zero.

Source: R. C. Lyndon and M.-P. Schützenberger, "The equation `a^M = b^N c^P` in a free group",
Michigan Mathematical Journal 9 (1962), 289–298, §2, Lemma 2 (p. 290): if `ab = bc` and `a ≠ 1`,
then `a = uv`, `b = (uv)^k u` and `c = vu` for some words `u`, `v` and some `k ≥ 0`, stated there
for the words of their free monoid `F`, with `1` the empty word. With `a = x`, `b = z` and
`c = y` this is the forward direction; the proof here follows theirs, by induction on `|b|` from
Lemma 1 (F. W. Levi's lemma: if `ab = cd` and `|a| ≤ |c|`, then `c = ae` and `b = ed` for some
`e`), and the converse is a computation. -/
theorem append_eq_append_iff_conjugate {x y z : List α} (hx : x ≠ []) :
    x ++ z = z ++ y ↔ ∃ (u v : List α) (k : ℕ),
      x = u ++ v ∧ y = v ++ u ∧ z = (List.replicate k (u ++ v)).flatten ++ u := by
  refine ⟨fun h => ?_, ?_⟩
  · induction hn : z.length using Nat.strongRecOn generalizing z with
    | _ n ih =>
      rcases List.append_eq_append_iff.mp h with ⟨w, hz, hw⟩ | ⟨w, hxz, hy⟩
      · -- `z = x ++ w = w ++ y`: the word `w` is shorter than `z` and solves the same equation.
        have hlt : w.length < n := by
          have hlen := congrArg List.length hz
          have hpos := List.length_pos_iff.mpr hx
          simp only [List.length_append] at hlen
          omega
        obtain ⟨u, v, k, hxu, hyv, hwk⟩ := ih _ hlt (hz.symm.trans hw) rfl
        refine ⟨u, v, k + 1, hxu, hyv, ?_⟩
        rw [hz, hwk, hxu, List.replicate_succ, List.flatten_cons]
        simp only [List.append_assoc]
      · -- `x = z ++ w` and `y = w ++ z`: take `u = z`, `v = w` and `k = 0`.
        exact ⟨z, w, 0, hxz, hy, by simp⟩
  · rintro ⟨u, v, k, rfl, rfl, rfl⟩
    rw [← List.append_assoc, ← flatten_replicate_append_self]
    simp only [List.append_assoc]

end

end MetaMathlibExt
