/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Destutter

/-!
# Stuttering and prefix comparisons of location traces

Compare two finite or infinite sequences of stores independently at each location. Adjacent
observations in the same value class count once, and a shorter sequence of class observations
need not match any observations beyond its end.

## References

* Steve Zdancewic and Andrew C. Myers, [Observational Determinism for Concurrent Program
  Security][zm2003], *Proceedings of the 16th IEEE Computer Security Foundations Workshop
  (CSFW 2003)*, 2003, pp. 29–43, §2.4 (per-location comparison up to stuttering and prefixing).

[zm2003]: https://www.cis.upenn.edu/~stevez/papers/ZM03.pdf
-/

public section

namespace Cslib.Security.InformationFlow

variable {Loc : Type*} {Val : Loc → Type*}

open Classical in
private noncomputable def collapsed {α : Type*} (s : Setoid α) (u : ℕ → α) (i : ℕ) :
    List (Quotient s) :=
  ((List.range (i + 1)).map fun k => Quotient.mk s (u k)).destutter (· ≠ ·)

/-- **Location traces compatible up to stuttering and prefixing.** A cutoff `some n` keeps
indices `0` through `n` inclusive; `none` allows every index. At each location `x`, project to
classes of `lowValue x` and collapse each block of consecutive equal classes to one class.
The two collapsed sequences must agree at every index they both have, regardless of how
many observations either has left. Equivalently, the collapsed projections of any two finite
prefixes at that location are prefix-comparable. In particular, an infinite constant tail adds
no further observation after its first class. The prefix direction can vary by location.

See Zdancewic and Myers, *Observational Determinism for Concurrent Program Security*, §2.4. -/
def LocationTracesCompatible (lowValue : (x : Loc) → Setoid (Val x))
    (u v : ℕ → (x : Loc) → Val x) (m n : Option ℕ) : Prop :=
  ∀ x i j, i ≤ m.getD i → j ≤ n.getD j →
    let a := collapsed (lowValue x) (fun k => u k x) i
    let b := collapsed (lowValue x) (fun k => v k x) j
    a <+: b ∨ b <+: a

private theorem destutter'_prefix_append {α : Type*} (R : α → α → Prop) [DecidableRel R]
    (a : α) (xs ys : List α) : xs.destutter' R a <+: (xs ++ ys).destutter' R a := by
  induction xs generalizing a with
  | nil =>
    simp only [List.destutter'_nil, List.nil_append]
    induction ys with
    | nil => simp
    | cons b bs ih =>
      rw [List.destutter'_cons]
      split
      · exact List.prefix_append [a] _
      · exact ih
  | cons b bs ih =>
    simp only [List.cons_append, List.destutter'_cons]
    split
    · exact List.cons_prefix_cons.mpr ⟨rfl, ih b⟩
    · exact ih a

private theorem collapsed_prefix {α : Type*} (s : Setoid α) (u : ℕ → α) {i j : ℕ}
    (h : i ≤ j) : collapsed s u i <+: collapsed s u j := by
  classical
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_succ h)
  have hd' : j + 1 = i + 1 + d := hd
  have hr : List.range (j + 1) = List.range (i + 1) ++ (List.range d).map (i + 1 + ·) := by
    rw [hd', List.range_add]
  unfold collapsed
  rw [hr, List.map_append, List.range_succ_eq_map]
  simp only [List.map_cons, List.cons_append, List.destutter_cons']
  exact destutter'_prefix_append _ _ _ _

open Classical in
/-- **Compatibility by full finite projections.** At each location, compare the two lists of
value classes with consecutive equal classes collapsed. For a finite trace only the full
projection needs to be used; for an infinite trace use every finite prefix, including the
initial singleton. For each such pair of lists one must be a prefix of the other. -/
theorem locationTracesCompatible_iff (lowValue : (x : Loc) → Setoid (Val x))
    (u v : ℕ → (x : Loc) → Val x) (m n : Option ℕ) :
    LocationTracesCompatible lowValue u v m n ↔
      ∀ x i j, m.getD i = i → n.getD j = j →
        let a :=
          ((List.range (i + 1)).map fun k => Quotient.mk (lowValue x) (u k x)).destutter (· ≠ ·)
        let b :=
          ((List.range (j + 1)).map fun k => Quotient.mk (lowValue x) (v k x)).destutter (· ≠ ·)
        a <+: b ∨ b <+: a := by
  constructor
  · intro h x i j hi hj
    exact h x i j hi.ge hj.ge
  · intro h x i j hi hj
    have hi' : m.getD (m.getD i) = m.getD i := by cases m <;> rfl
    have hj' : n.getD (n.getD j) = n.getD j := by cases n <;> rfl
    have hu := collapsed_prefix (lowValue x) (fun k => u k x) hi
    have hv := collapsed_prefix (lowValue x) (fun k => v k x) hj
    obtain hpre | hpre := h x (m.getD i) (n.getD j) hi' hj'
    · exact List.prefix_or_prefix_of_prefix (hu.trans hpre) hv
    · exact List.prefix_or_prefix_of_prefix hu (hv.trans hpre)

end Cslib.Security.InformationFlow
