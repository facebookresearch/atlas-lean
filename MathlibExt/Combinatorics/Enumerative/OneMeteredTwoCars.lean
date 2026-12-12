/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.MeteredParkingFunctions

/-!
# Two-car 1-metered parking

For two preferences on `n` spots, the first car parks in its preferred spot. The second car
parks in its preferred spot if the preferences differ, and otherwise takes the next spot if it
exists. This gives a criterion for both cars to park with a specified last spot.

## References

* Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking Functions*,
  INTEGERS 25 (2025), Article A73, pp. 1–37, Section 1 (the metered parking scheme).
* The occupied-spot search in the proof adapts the private lemmas `nextSpot_eq_some_iff` and
  `nextSpot_eq_none_iff` in `MathlibExt.Combinatorics.Enumerative.OneMeteredParkingFunctions`.
-/

namespace MetaMathlibExt

/-- For `b < n`, a search through the spots `b, …, n - 1` returns `b` if `p b` holds, and
otherwise continues through the spots `b + 1, …, n - 1`. -/
private theorem find?_range'_sub_of_lt {p : ℕ → Bool} {b n : ℕ} (hb : b < n) :
    (List.range' b (n - b)).find? p =
      if p b then some b else (List.range' (b + 1) (n - (b + 1))).find? p := by
  rw [show n - b = n - (b + 1) + 1 by omega, List.range'_succ, List.find?_cons]
  cases p b <;> simp

/-- **Last spot of a two-car 1-metered parking function.** With preferences in `Fin n`, both
cars park and the second car takes the zero-based spot `q` precisely when the preferences
are distinct and `q` is the second preference, or the preferences agree and `q` is the next
spot, strictly below `n`. -/
public theorem isMeteredParkingFunction_one_two_last_iff {n q : ℕ} (f : Fin 2 → Fin n) :
    (IsMeteredParkingFunction 1 f ∧
      (meteredOutcome 1 n (List.ofFn fun i => (f i : ℕ))).getLast? = some (some q)) ↔
    ((f 0 : ℕ) ≠ (f 1 : ℕ) ∧ (f 1 : ℕ) = q) ∨
      ((f 0 : ℕ) = (f 1 : ℕ) ∧ (f 1 : ℕ) + 1 = q ∧ q < n) := by
  let a := (f 0 : ℕ)
  let b := (f 1 : ℕ)
  have ha : a < n := (f 0).isLt
  have hb : b < n := (f 1).isLt
  have hprefs : (List.ofFn fun i => (f i : ℕ)) = [a, b] := by
    simp [List.ofFn_succ, a, b]
  have hfirst : (List.range' a (n - a)).find? (fun s => decide (s ∉ ([] : List ℕ))) = some a := by
    simp [find?_range'_sub_of_lt ha]
  let next := (List.range' b (n - b)).find? (fun s => decide (s ∉ [a]))
  have hout : meteredOutcome 1 n [a, b] = [some a, next] := by
    simp only [meteredOutcome, List.foldl_cons, List.foldl_nil, List.drop_nil, List.filterMap_nil,
      List.nil_append, hfirst]
    rfl
  rw [IsMeteredParkingFunction, hprefs, hout]
  change _ ↔ (a ≠ b ∧ b = q) ∨ (a = b ∧ b + 1 = q ∧ q < n)
  by_cases hab : a = b
  · by_cases h : b + 1 < n
    · have hq : b + 1 = q ∧ q < n ↔ b + 1 = q :=
        ⟨And.left, fun heq => ⟨heq, heq ▸ h⟩⟩
      simp [next, find?_range'_sub_of_lt hb, find?_range'_sub_of_lt h, hab, hq]
    · have hq : ¬ (b + 1 = q ∧ q < n) := by omega
      simp [next, find?_range'_sub_of_lt hb, hab, hq, show n - (b + 1) = 0 by omega]
  · simp [next, find?_range'_sub_of_lt hb, Ne.symm hab, hab]

end MetaMathlibExt
