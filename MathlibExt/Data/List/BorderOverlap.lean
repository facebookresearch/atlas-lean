/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Option.Basic
public import Mathlib.Data.List.TakeDrop

/-!
# Overlapping borders of a list

If a list `l` has a border of length `k` (its length-`k` prefix equals its length-`k` suffix) with
`|l| / 2 < k < |l|`, then it also has a border of length `2k - |l|` (the overlap of the two occurrences).

## Main declarations

* `List.take_eq_drop_of_take_eq_drop_of_half_lt`
-/

@[expose] public section

namespace List

/-- If `l.take k = l.drop (l.length - k)` with `l.length / 2 < k < l.length`, then `l` has a border of length
`2 * k - l.length`. -/
theorem take_eq_drop_of_take_eq_drop_of_half_lt {α : Type*} (l : List α) (k : ℕ)
    (hk_lower : l.length / 2 < k)
    (hk_upper : k < l.length)
    (hborder : l.take k = l.drop (l.length - k)) :
    l.take (2 * k - l.length) = l.drop (l.length - (2 * k - l.length)) := by
  set n := l.length with hn_def
  have hn_le_2k : n ≤ 2 * k := by omega
  have hk_pos : 0 < k := by omega
  have h2kn_lt_k : 2 * k - n < k := by omega
  have h2kn_le_n : 2 * k - n ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have border_eq : ∀ (j : ℕ) (hj : j < k),
      l[j]'(by omega) = l[n - k + j]'(by omega) := by
    intro j hj
    have key : (l.take k)[j]? = (l.drop (n - k))[j]? := by
      simp only [hborder]
    simp only [show j < k from hj, List.getElem?_take_of_lt, List.getElem?_drop] at key
    have hj_lt_n : j < n := by omega
    have hnkj_lt_n : n - k + j < n := by omega
    rw [List.getElem?_eq_getElem hj_lt_n, List.getElem?_eq_getElem hnkj_lt_n] at key
    exact Option.some_injective _ key
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro i hi1 hi2
    simp only [List.getElem_take, List.getElem_drop]
    have hi_bound : i < 2 * k - n := by
      simp [List.length_take] at hi1; omega
    have step1 : l[i]'(by omega) = l[n - k + i]'(by omega) := border_eq i (by omega)
    have step2 : l[n - k + i]'(by omega) = l[n - k + (n - k + i)]'(by omega) :=
      border_eq (n - k + i) (by omega)
    have h_eq : l[i]'(by omega) = l[n - k + (n - k + i)]'(by omega) := step1.trans step2
    convert h_eq using 2
    omega

end List
