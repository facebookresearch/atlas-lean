/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Finite-horizon reachability in an input-driven system

Finite reachability uses a word of exactly the specified length. A path of length `m + n` splits
at the state after the first `m` inputs. Finite reachability does not require an inhabited input
type; an extra input value is needed only to extend an arbitrary finite word to a total stream.
-/

@[expose] public section

namespace ControlTheory

variable {X U : Type*}

/-- There is an input word of length exactly `n` whose successive transitions send `x` to `y`. -/
def ReachableIn (S : Cslib.FLTS X U) (n : ℕ) (x y : X) : Prop :=
  ∃ word : List U, word.length = n ∧ word.foldl S.tr x = y

/-- At horizon zero, the final state is the initial state, even when no input exists. -/
theorem reachableIn_zero (S : Cslib.FLTS X U) (x y : X) : ReachableIn S 0 x y ↔ x = y := by
  constructor
  · rintro ⟨word, hlen, h⟩
    obtain rfl := List.length_eq_zero_iff.mp hlen
    exact h
  · intro h
    exact ⟨[], rfl, h⟩

/-- An exact-length run splits into its prefix and suffix, with no restriction on intermediate
states beyond following the given transitions. Conversely, concatenate two such words. -/
theorem reachableIn_add (S : Cslib.FLTS X U) (m n : ℕ) (x z : X) :
    ReachableIn S (m + n) x z ↔ ∃ y, ReachableIn S m x y ∧ ReachableIn S n y z := by
  constructor
  · rintro ⟨word, hlen, hw⟩
    have htake : (word.take m).length = m := by
      rw [List.length_take, hlen, Nat.min_eq_left (Nat.le_add_right _ _)]
    have hdrop : (word.drop m).length = n := by
      simp [List.length_drop, hlen]
    refine ⟨_, ⟨word.take m, htake, rfl⟩, ⟨word.drop m, hdrop, ?_⟩⟩
    rw [← List.foldl_append, List.take_append_drop]
    exact hw
  · rintro ⟨y, ⟨left, hlenL, hL⟩, ⟨right, hlenR, hR⟩⟩
    refine ⟨left ++ right, by simp [hlenL, hlenR], ?_⟩
    rw [List.foldl_append, hL, hR]

/-- Folding the first `n` inputs in order gives the state of the infinite trajectory at time
`n`. In particular the input at time `n` is not yet used. -/
theorem foldl_input_prefix (S : Cslib.FLTS X U) (x : X) (input : ℕ → U) (n : ℕ) :
    ((List.range n).map input).foldl S.tr x = trajectory S x input n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih, trajectory_succ]
    rfl

/-- Every state on a trajectory has a finite witness of the corresponding length. -/
theorem reachableIn_trajectory (S : Cslib.FLTS X U) (x : X) (input : ℕ → U) (n : ℕ) :
    ReachableIn S n x (trajectory S x input n) :=
  ⟨(List.range n).map input, by simp, foldl_input_prefix S x input n⟩

/-- If an input value is available to pad a finite word, finite reachability is equivalent to
being the time-`n` state of some total input stream. -/
theorem reachableIn_iff_exists_trajectory (S : Cslib.FLTS X U) (padding : U) (n : ℕ) (x y : X) :
    ReachableIn S n x y ↔ ∃ input : ℕ → U, trajectory S x input n = y := by
  constructor
  · rintro ⟨word, hlen, hw⟩
    let input (i : ℕ) := word[i]?.getD padding
    have hprefix : (List.range word.length).map input = word := by
      apply List.ext_getElem
      · simp
      · intro i _ hi
        simp [input, List.getElem?_eq_getElem hi]
    refine ⟨input, ?_⟩
    rw [← foldl_input_prefix, ← hlen, hprefix]
    exact hw
  · rintro ⟨input, rfl⟩
    exact reachableIn_trajectory S x input n

end ControlTheory
