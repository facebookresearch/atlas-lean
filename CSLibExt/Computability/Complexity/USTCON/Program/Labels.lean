/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Decide

import Mathlib.Tactic.Linarith

/-!
# Labels as numbers

The labels of the dart graph and of Reingold's family are pairs in `Fin d × Fin d`. The decider
stores a label as the number `a d + b` of the pair `(a, b)` (`labNum`), below `d²`, and a label
sequence of length `M` as a number below `(d²)^M` whose `i`-th digit in base `d²` is the `i`-th
label (`digitLabels`).

## Main definitions

* `Cslib.Complexity.USTCON.Program.labNum`, `labOfNum`: labels and their numbers.
* `Cslib.Complexity.USTCON.Program.digitLabels`: the label sequence of a number.

## Main results

* `labNum_labOfNum`, `labOfNum_labNum`: the two maps are inverse.
* `any_labelLists_iff`: a test holds for some label sequence of length `M` iff it holds for the
  label sequence of some number below `(d²)^M`.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Program

open MathlibExt.Combinatorics

variable {d : ℕ}

/-- **The number of a label.** The pair `(a, b) ∈ Fin d × Fin d` has number `a d + b`. -/
def labNum (d : ℕ) (p : Fin d × Fin d) : ℕ := p.1.val * d + p.2.val

theorem labNum_lt (p : Fin d × Fin d) : labNum d p < d * d := by
  have h1 := p.1.2
  have h2 := p.2.2
  unfold labNum
  nlinarith

/-- **The label of a number.** For `0 < d`, the pair `(⌊r / d⌋ mod d, r mod d)`; for `r < d²` it
is the label with number `r`. -/
def labOfNum (hd : 0 < d) (r : ℕ) : Fin d × Fin d :=
  (⟨r / d % d, Nat.mod_lt _ hd⟩, ⟨r % d, Nat.mod_lt _ hd⟩)

theorem labNum_labOfNum (hd : 0 < d) {r : ℕ} (hr : r < d * d) : labNum d (labOfNum hd r) = r := by
  have hq : r / d < d := Nat.div_lt_of_lt_mul hr
  simp only [labNum, labOfNum, Nat.mod_eq_of_lt hq]
  exact Nat.div_add_mod' r d

theorem labOfNum_labNum (hd : 0 < d) (p : Fin d × Fin d) : labOfNum hd (labNum d p) = p := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
  have h1 : (a * d + b) / d = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hb, zero_add]
  have h2 : (a * d + b) % d = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  simp [labNum, labOfNum, h1, h2, Nat.mod_eq_of_lt ha]

theorem labNum_injective : Function.Injective (labNum d) := by
  intro p q h
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact absurd p.1.2 (Nat.not_lt_zero _)
  · rw [← labOfNum_labNum hd p, ← labOfNum_labNum hd q, h]

/-- **The label sequence of a number.** For `0 < d`, the list of the labels of the digits
`0, …, M - 1` of `u` in base `d²` (least significant first). -/
def digitLabels (hd : 0 < d) (M u : ℕ) : List (Fin d × Fin d) :=
  (List.range M).map fun i => labOfNum hd (u / (d * d) ^ i % (d * d))

@[simp] theorem length_digitLabels (hd : 0 < d) (M u : ℕ) : (digitLabels hd M u).length = M := by
  simp [digitLabels]

/-- **The number of a label sequence.** The number whose digits in base `d²` are the label numbers
of `ls`, least significant first. -/
def labelsNum (d : ℕ) : List (Fin d × Fin d) → ℕ
  | [] => 0
  | p :: ls => labNum d p + d * d * labelsNum d ls

theorem labelsNum_lt (ls : List (Fin d × Fin d)) : labelsNum d ls < (d * d) ^ ls.length := by
  induction ls with
  | nil => simp [labelsNum]
  | cons p ls ih =>
    have := labNum_lt p
    simp only [labelsNum, List.length_cons, pow_succ]
    nlinarith

theorem digitLabels_labelsNum (hd : 0 < d) (ls : List (Fin d × Fin d)) :
    digitLabels hd ls.length (labelsNum d ls) = ls := by
  induction ls with
  | nil => rfl
  | cons p ls ih =>
    have hD : 0 < d * d := Nat.mul_pos hd hd
    have hp := labNum_lt p
    rw [List.length_cons, digitLabels, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [pow_zero, Nat.div_one, labelsNum]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp, labOfNum_labNum]
    congr 1
    conv_rhs => rw [← ih]
    simp only [digitLabels]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, pow_succ']
    rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hp, zero_add]

/-- **Searching label sequences through numbers.** For `0 < d` and a test `P` on label sequences,
some list in `labelLists (allLabels d) M` passes `P` iff the label sequence of some number below
`(d²)^M` does. -/
theorem any_labelLists_iff (hd : 0 < d) (M : ℕ) (P : List (Fin d × Fin d) → Bool) :
    (labelLists (allLabels d) M).any P = true ↔
      ∃ u < (d * d) ^ M, P (digitLabels hd M u) = true := by
  have hlen : ∀ {m : ℕ} {ls : List (Fin d × Fin d)}, ls ∈ labelLists (allLabels d) m →
      ls.length = m := by
    intro m
    induction m with
    | zero => intro ls h; simp [labelLists] at h; simp [h]
    | succ m ih =>
      intro ls h
      simp only [labelLists, List.mem_flatMap, List.mem_map] at h
      obtain ⟨ls', h1, a, -, rfl⟩ := h
      simp [ih h1]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨ls, hls, hP⟩
    have hl := hlen hls
    refine ⟨labelsNum d ls, hl ▸ labelsNum_lt ls, ?_⟩
    rw [← hl, digitLabels_labelsNum]
    exact hP
  · rintro ⟨u, -, hP⟩
    exact ⟨_, mem_labelLists mem_allLabels (length_digitLabels hd M u), hP⟩

end Cslib.Complexity.USTCON.Program
