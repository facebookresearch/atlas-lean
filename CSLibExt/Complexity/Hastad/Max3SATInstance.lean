/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Hastad.Max3SATValue
public import CSLibExt.TheoryOfComputation.ThreeXorToExactThreeCNF
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# MAX-3SAT value and optimum of gadget instances

For a system `S` of equations `x ⊕ y ⊕ z = b` with three distinct variables each, the four-clause
gadget CNF `xorSysCNF S` has `4 |S|` clauses, and an assignment satisfies `3 |S|` of them plus one
per satisfied equation. On the encoding of `(true^n, xorSysCNF S)` with all variables below `n`,
the MAX-3SAT value is the number of satisfied clauses, so equation gaps `1 - δ` versus `1/2 + δ`
become clause gaps `1 - δ/4` versus `7/8 + δ/4`.

Source: J. Håstad, "Some optimal inapproximability results", Journal of the ACM 48 (2001),
798-859, Theorem 6.1 and its proof (the four-clause gadget).
-/

@[expose] public section

namespace Cslib.Complexity.Hastad

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.Hastad
open MetaMathlibExt.Complexity.KeyTheorems.ThreeXorToExactThreeCNF

/-- **Size of the gadget CNF.** `|xorSysCNF S| = 4 |S|`.

The file defining `xorSysCNF` proves this fact as a private lemma; it is restated here, under a
distinct name, so that it can be used outside that file. -/
theorem length_xorSysCNF (S : List XorConstraint) : (xorSysCNF S).length = 4 * S.length := by
  induction S with
  | nil => rfl
  | cons c S ih =>
    simp only [xorSysCNF, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih]
    simp only [xorGadget, List.length_cons, List.length_nil]
    omega

/-- Under any assignment `v`, three clauses of the gadget of `c` hold, plus one more exactly when
`v` satisfies the equation `c`. The file defining `xorGadget` has a private version of this
count, stated with `xorConstraintSat`. -/
private theorem length_filter_xorGadget (c : XorConstraint) (v : ℕ → Bool) :
    ((xorGadget c).filter (fun C => C.any (fun l => decide (v l.1 = l.2)))).length =
      3 + if Bool.xor (Bool.xor (v c.x1) (v c.x2)) (v c.x3) = c.rhs then 1 else 0 := by
  cases h1 : v c.x1 <;> cases h2 : v c.x2 <;> cases h3 : v c.x3 <;> cases hb : c.rhs <;>
    simp [xorGadget, h1, h2, h3, hb]

/-- **Clauses satisfied in the gadget CNF.** For every bitstring `a`,
`satisfiedCount (xorSysCNF S) a = 3 |S| + xorSysSatCount S a`.

The file defining `xorSysCNF` has a private version of this identity over `ℚ`, and exports it
only for assignments of length `n` inside its packaged gadget theorem; this version holds for
every bitstring. -/
theorem satisfiedCount_xorSysCNF (S : List XorConstraint) (a : List Bool) :
    satisfiedCount (xorSysCNF S) a = 3 * S.length + xorSysSatCount S a := by
  induction S with
  | nil => rfl
  | cons c S ih =>
    have happ : satisfiedCount (xorSysCNF (c :: S)) a =
        satisfiedCount (xorGadget c) a + satisfiedCount (xorSysCNF S) a := by
      simp [satisfiedCount, xorSysCNF, List.filter_append]
    have hg : satisfiedCount (xorGadget c) a = 3 +
        if Bool.xor (Bool.xor (a.getD c.x1 false) (a.getD c.x2 false)) (a.getD c.x3 false) = c.rhs
        then 1 else 0 := by
      simpa only [satisfiedCount] using length_filter_xorGadget c (fun i => a.getD i false)
    rw [happ, hg, ih]
    simp only [xorSysSatCount, List.filter_cons, List.length_cons]
    split_ifs <;> simp_all <;> omega

/-- **MAX-3SAT value on a gadget instance.** If every equation of `S` has three distinct variables
below `n`, then on the encoding of `(true^n, xorSysCNF S)` the MAX-3SAT value of every assignment
`a` is `satisfiedCount (xorSysCNF S) a`. -/
theorem hastadVal_xorSysCNF (S : List XorConstraint) (n : ℕ)
    (hS : ∀ c ∈ S, c.x1 ≠ c.x2 ∧ c.x1 ≠ c.x3 ∧ c.x2 ≠ c.x3 ∧ c.x1 < n ∧ c.x2 < n ∧ c.x3 < n)
    (a : List Bool) :
    hastadVal (bitEncode (List.replicate n true, xorSysCNF S)) a =
      (satisfiedCount (xorSysCNF S) a : ℚ) := by
  have hcl : ∀ clause ∈ xorSysCNF S, ∃ c ∈ S, clause ∈ xorGadget c :=
    fun cl h => List.mem_flatMap.mp h
  have h1 : ∀ clause ∈ xorSysCNF S, ∀ l ∈ clause, l.1 < (List.replicate n true).length := by
    intro cl hcl' l hl
    obtain ⟨c, hc, hcg⟩ := hcl cl hcl'
    obtain ⟨-, -, -, h1, h2, h3⟩ := hS c hc
    rw [List.length_replicate]
    simp only [xorGadget, List.mem_cons, List.not_mem_nil, or_false] at hcg
    rcases hcg with rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
      rcases hl with rfl | rfl | rfl <;> assumption
  have h2 : ∀ clause ∈ xorSysCNF S, hastadNondegenerate clause = true := by
    intro cl hcl'
    obtain ⟨c, hc, hcg⟩ := hcl cl hcl'
    obtain ⟨h12, h13, h23, -, -, -⟩ := hS c hc
    simp only [xorGadget, List.mem_cons, List.not_mem_nil, or_false] at hcg
    rcases hcg with rfl | rfl | rfl | rfl <;> cases hb : c.rhs <;>
      simp [hastadNondegenerate, h12, h13, h23, h12.symm, h13.symm, h23.symm]
  unfold hastadVal
  rw [bitDecode_bitEncode]
  dsimp only
  split_ifs with hc
  · rfl
  · exact absurd ⟨h1, h2⟩ hc

/-- **The encoding of a pair is longer than its bitstring component.**
`|u| ≤ |bitEncode (u, φ)|`. -/
theorem length_le_bitEncode (u : List Bool) (φ : Cslib.Logic.LegacyPL.CNF) :
    u.length ≤ (bitEncode (u, φ)).length := by
  have h1 : (bitEncode (u, φ)).length = (delimit (bitEncode u)).length + (bitEncode φ).length := by
    change (delimit (bitEncode u) ++ bitEncode φ).length = _
    rw [List.length_append]
  have h2 : u.length ≤ (bitEncode u).length := by
    have := length_le_length_flatten_delimit (u.map bitEncode)
    rw [List.length_map] at this
    exact this
  rw [h1, length_delimit]
  omega

/-- **Lower bound on the optimum of a gadget instance.** If every equation of `S` has three
distinct variables below `n`, then for every bitstring `a`,
`3 |S| + xorSysSatCount S a ≤ hastadOpt (bitEncode (true^n, xorSysCNF S))`. -/
theorem le_hastadOpt_xorSysCNF (S : List XorConstraint) (n : ℕ)
    (hS : ∀ c ∈ S, c.x1 ≠ c.x2 ∧ c.x1 ≠ c.x3 ∧ c.x2 ≠ c.x3 ∧ c.x1 < n ∧ c.x2 < n ∧ c.x3 < n)
    (a : List Bool) :
    ((3 * S.length + xorSysSatCount S a : ℕ) : ℚ) ≤
      hastadOpt (bitEncode (List.replicate n true, xorSysCNF S)) := by
  set y := bitEncode (List.replicate n true, xorSysCNF S)
  have hny : n ≤ y.length := by
    have := length_le_bitEncode (List.replicate n true) (xorSysCNF S)
    rwa [List.length_replicate] at this
  let a' : Fin y.length → Bool := fun i => a.getD i false
  have hget : ∀ v < y.length, (List.ofFn a').getD v false = a.getD v false := by
    intro v hv
    rw [List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_ofFn]
  have hcount : xorSysSatCount S (List.ofFn a') = xorSysSatCount S a := by
    unfold xorSysSatCount
    congr 1
    apply List.filter_congr
    intro c hc
    obtain ⟨-, -, -, h1, h2, h3⟩ := hS c hc
    rw [hget _ (by omega), hget _ (by omega), hget _ (by omega)]
  have hmem : hastadVal y (List.ofFn a') ∈
      Finset.univ.image (fun b : Fin y.length → Bool => hastadVal y (List.ofFn b)) :=
    Finset.mem_image.mpr ⟨a', Finset.mem_univ _, rfl⟩
  calc ((3 * S.length + xorSysSatCount S a : ℕ) : ℚ) = hastadVal y (List.ofFn a') := by
        rw [show hastadVal y (List.ofFn a') = _ from hastadVal_xorSysCNF S n hS (List.ofFn a'),
          satisfiedCount_xorSysCNF, hcount]
    _ ≤ hastadOpt y := Finset.le_max' _ _ hmem

/-- **Upper bound on the optimum of a gadget instance.** If every equation of `S` has three
distinct variables below `n` and every assignment satisfies at most `B` equations of `S`, then
`hastadOpt (bitEncode (true^n, xorSysCNF S)) ≤ 3 |S| + B`. -/
theorem hastadOpt_xorSysCNF_le (S : List XorConstraint) (n : ℕ)
    (hS : ∀ c ∈ S, c.x1 ≠ c.x2 ∧ c.x1 ≠ c.x3 ∧ c.x2 ≠ c.x3 ∧ c.x1 < n ∧ c.x2 < n ∧ c.x3 < n)
    (B : ℚ) (hB : ∀ a : List Bool, (xorSysSatCount S a : ℚ) ≤ B) :
    hastadOpt (bitEncode (List.replicate n true, xorSysCNF S)) ≤ 3 * S.length + B := by
  unfold hastadOpt
  apply Finset.max'_le
  intro r hr
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hr
  rw [hastadVal_xorSysCNF S n hS, satisfiedCount_xorSysCNF]
  push_cast
  linarith [hB (List.ofFn b)]

/-- **From an equation gap to a MAX-3SAT gap.** Let `S` be a nonempty system whose equations have
three distinct variables below `n`, and `y` the encoding of `(true^n, xorSysCNF S)`. Then
`xorSysCNF S` is nonempty, the MAX-3SAT value on `y` is the number of satisfied clauses, if
`yes` gives an assignment satisfying `(1 - δ) |S|` equations then
`hastadOpt y ≥ (1 - δ/4) |xorSysCNF S|`, and if `no` bounds every assignment by `(1/2 + δ) |S|`
equations then `hastadOpt y ≤ (7/8 + δ/4) |xorSysCNF S|`. -/
theorem gap_of_xorSys (S : List XorConstraint) (n : ℕ) (δ : ℚ) (hS0 : 0 < S.length)
    (hS : ∀ c ∈ S, c.x1 ≠ c.x2 ∧ c.x1 ≠ c.x3 ∧ c.x2 ≠ c.x3 ∧ c.x1 < n ∧ c.x2 < n ∧ c.x3 < n)
    (yes no : Prop)
    (hyes : yes → ∃ a : List Bool, (1 - (δ : ℝ)) * (S.length : ℝ) ≤ xorSysSatCount S a)
    (hno : no → ∀ a : List Bool, (xorSysSatCount S a : ℝ) ≤ (1 / 2 + (δ : ℝ)) * S.length) :
    0 < (xorSysCNF S).length ∧
    (∀ a, hastadVal (bitEncode (List.replicate n true, xorSysCNF S)) a =
      satisfiedCount (xorSysCNF S) a) ∧
    (yes → (1 - δ / 4) * ((xorSysCNF S).length : ℚ) ≤
      hastadOpt (bitEncode (List.replicate n true, xorSysCNF S))) ∧
    (no → hastadOpt (bitEncode (List.replicate n true, xorSysCNF S)) ≤
      (7 / 8 + δ / 4) * (xorSysCNF S).length) := by
  refine ⟨by rw [length_xorSysCNF]; omega, hastadVal_xorSysCNF S n hS, ?_, ?_⟩
  · intro hy
    obtain ⟨a, ha⟩ := hyes hy
    have haQ : (1 - δ) * (S.length : ℚ) ≤ xorSysSatCount S a := by exact_mod_cast ha
    have h := le_hastadOpt_xorSysCNF S n hS a
    rw [length_xorSysCNF]
    push_cast at h ⊢
    linarith
  · intro hn
    have h := hastadOpt_xorSysCNF_le S n hS ((1 / 2 + δ) * S.length)
      (fun a => (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hno hn a))
    rw [length_xorSysCNF]
    push_cast
    linarith

end Cslib.Complexity.Hastad
