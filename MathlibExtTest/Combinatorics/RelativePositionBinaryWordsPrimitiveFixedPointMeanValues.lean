/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RelativePositionBinaryWordsPrimitiveFixedPointMeanValues
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Words.GoldenEigenvector

/-!
# Tests for primitive fixed-point frequencies and mean positions

The periodic fixed points `aab` and `baa` have unequal letter frequencies and a nonzero
relative-position limit. Both initial letters are tested, and both infinitude and the
fixed-point condition are proved. A Fibonacci-substitution corollary also tests a primitive
matrix whose second power is positive and whose Perron eigenvalue is irrational.

Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Lemma 32
(`jis-2025-25.1.5-lem-32`).
-/

namespace MathlibExtTest.Combinatorics.RelativePositionBinaryWordsPrimitiveFixedPointMeanValues

open Filter Topology MetaMathlibExt

private def word (start : Bool) (n : ℕ) : Bool :=
  decide (n % 3 ≠ if start then 2 else 0)

private def substitution (start : Bool) (_ : Bool) : List Bool :=
  if start then [true, true, false] else [false, true, true]

private theorem word_infinite (start : Bool) : BothLettersInfinite (word start) := by
  constructor
  · apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 3 * n + 1)
    · intro n m h; dsimp only at h; omega
    · intro n
      cases start <;> simp [word, Nat.add_mod]
  · apply Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => 3 * n + if start then 2 else 0)
    · intro n m h; dsimp only at h; omega
    · intro n
      cases start <;> simp [word, Nat.add_mod]

private theorem word_fixed (start : Bool) :
    IsSubstitutionImage (substitution start) (word start) (word start) := by
  have hperiod (n i : ℕ) : word start (3 * n + i) = word start i := by
    simp [word, Nat.add_mod]
  have hblock : (List.ofFn fun i : Fin 3 => word start i) = substitution start true := by
    cases start <;> decide
  have hprefix (n : ℕ) :
      (List.ofFn fun i : Fin n => word start i).flatMap (substitution start) =
        List.ofFn fun i : Fin (3 * n) => word start i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ']
      simp only [List.concat_eq_append, List.flatMap_append, List.flatMap_singleton,
        Fin.val_castSucc, Fin.val_last]
      rw [ih, Nat.mul_succ, List.ofFn_add]
      simp only [Fin.val_castLE, Fin.val_natAdd, hperiod, hblock]
      rfl
  constructor
  · intro N
    refine ⟨N, ?_⟩
    rw [hprefix, List.length_ofFn]
    omega
  · intro n i hi
    rw [hprefix, List.length_ofFn] at hi
    rw [hprefix, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]

example (start : Bool) :
    Tendsto (fun n : ℕ => (letterCount (word start) true n : ℝ) / n) atTop (𝓝 (2 / 3)) ∧
      Tendsto (fun n : ℕ => (letterCount (word start) false n : ℝ) / n) atTop (𝓝 (1 / 3)) ∧
      Tendsto (fun n : ℕ => (letterPosition (word start) true n : ℝ) / n) atTop (𝓝 (3 / 2)) ∧
      Tendsto (fun n : ℕ => (letterPosition (word start) false n : ℝ) / n) atTop (𝓝 3) ∧
      Tendsto (fun n : ℕ => (relativePosition (word start) n : ℝ) / n) atTop (𝓝 (3 / 2)) ∧
      ∀ x ∈ ({2 / 3, 1 / 3, 3 / 2, 3, 3 / 2} : Set ℝ),
        x ∈ IntermediateField.adjoin ℚ {(3 : ℝ)} := by
  have hprim : ∃ p, ∀ i j, 0 <
      ((!![(substitution start true).count true, (substitution start false).count true;
          (substitution start true).count false, (substitution start false).count false] :
            Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j := by
    refine ⟨1, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> cases start <;> norm_num [substitution]
  have heig :
      ((!![(substitution start true).count true, (substitution start false).count true;
          (substitution start true).count false, (substitution start false).count false] :
            Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℝ)).mulVec ![2, 1] =
        (3 : ℝ) • ![2, 1] := by
    ext i
    fin_cases i <;> cases start <;>
      norm_num [substitution, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h := primitive_fixed_point_mean_values (substitution start) hprim (by norm_num : (0 : ℝ) < 2)
    heig (word_infinite start) (word_fixed start)
  convert h using 1 <;> norm_num

private def fibonacciSubstitution (x : Bool) : List Bool :=
  if x then [true, false] else [true]

example {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (hfix : IsSubstitutionImage fibonacciSubstitution w w) :
    Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 1) := by
  have hprim : ∃ p, ∀ i j, 0 <
      ((!![(fibonacciSubstitution true).count true, (fibonacciSubstitution false).count true;
          (fibonacciSubstitution true).count false, (fibonacciSubstitution false).count false] :
            Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j := by
    refine ⟨2, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [fibonacciSubstitution, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have heig :
      ((!![(fibonacciSubstitution true).count true, (fibonacciSubstitution false).count true;
          (fibonacciSubstitution true).count false, (fibonacciSubstitution false).count false] :
            Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℝ)).mulVec ![Real.goldenRatio, 1] =
        Real.goldenRatio • ![Real.goldenRatio, 1] := by
    ext i
    fin_cases i
    · norm_num [fibonacciSubstitution, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simpa only [pow_two] using Real.goldenRatio_sq.symm
    · simp [fibonacciSubstitution, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h := primitive_fixed_point_mean_values fibonacciSubstitution hprim Real.goldenRatio_pos
    heig hw hfix
  simpa only [one_div, Real.inv_goldenRatio, sub_neg_eq_add, Real.goldenRatio_add_goldenConj] using
    h.2.2.2.2.1

-- These two silver-mean substitutions have respectively matrices [2 1; 1 0] and
-- [0 1; 1 2]. Neither matrix is strictly positive, but its square is.
private def silver (reflected x : Bool) : List Bool :=
  if reflected then (if x then [false] else [false, false, true])
  else (if x then [true, true, false] else [true])

example (reflected : Bool) {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (fixed : IsSubstitutionImage (silver reflected) w w) :
    Tendsto (fun n : ℕ ↦ (relativePosition w n : ℝ) / n) atTop
      (𝓝 (if reflected then (-2 : ℝ) else 2)) := by
  have hp : ∃ p, ∀ i j, 0 < ((!![(silver reflected true).count true,
      (silver reflected false).count true; (silver reflected true).count false,
      (silver reflected false).count false] : Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j := by
    refine ⟨2, ?_⟩; intro i j; fin_cases i <;> fin_cases j <;> cases reflected <;> decide
  have h := primitive_asymptotically_linear_classification _ hp hw fixed 2 (by decide)
  cases reflected
  · apply (h.1.out 3 1).mp
    exact ⟨1, 0, by decide, rfl⟩
  · apply (h.2.1.out 3 1).mp
    exact ⟨1, 0, by decide, rfl⟩

-- A genuine periodic fixed point with unequal row sums and unequal off-diagonal entries:
-- it has the nonintegral slope 3/2, and cannot realize any of the three integral cases.
example (start : Bool) (k : ℕ) (hk : 0 < k) :
    let seq := fun n : ℕ ↦ (relativePosition (word start) n : ℝ) / n
    ¬ Tendsto seq atTop (𝓝 (k : ℝ)) ∧ ¬ Tendsto seq atTop (𝓝 (-(k : ℝ))) ∧
      ¬ Tendsto seq atTop (𝓝 0) := by
  have hp : ∃ p, ∀ i j, 0 < ((!![(substitution start true).count true,
      (substitution start false).count true; (substitution start true).count false,
      (substitution start false).count false] : Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j := by
    refine ⟨1, ?_⟩; intro i j; fin_cases i <;> fin_cases j <;> cases start <;> decide
  have h := primitive_asymptotically_linear_classification _ hp (word_infinite start)
    (word_fixed start) k hk
  constructor
  · intro lim
    obtain ⟨m,t,_,eq⟩ := (h.1.out 1 3).mp lim
    have h₁ := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℕ ↦ N 0 1) eq
    have h₂ := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℕ ↦ N 1 0) eq
    cases start <;> simp [substitution] at h₁ h₂ <;> omega
  constructor
  · intro lim
    obtain ⟨m,t,_,eq⟩ := (h.2.1.out 1 3).mp lim
    have h₁ := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℕ ↦ N 0 1) eq
    have h₂ := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℕ ↦ N 1 0) eq
    cases start <;> simp [substitution] at h₁ h₂ <;> omega
  · intro lim
    have bad := (h.2.2.out 1 3).mp lim
    cases start <;> norm_num [substitution] at bad

-- A balanced example with *unequal column sums*: a → abab, b → ab fixes abab... .
private def alternating (n : ℕ) := decide (n % 2 = 0)
private def blocks (x : Bool) : List Bool := if x then [true,false,true,false] else [true,false]

example : Tendsto (fun n : ℕ ↦ (relativePosition alternating n : ℝ) / n) atTop (𝓝 0) := by
  let pre (m : ℕ) := List.ofFn (fun i : Fin m ↦ alternating i)
  have append (s t : ℕ) : pre (2 * (s+t)) = pre (2*s) ++ pre (2*t) := by
    simp [pre, Nat.mul_add, List.ofFn_add, alternating, Nat.add_mod]
  have imagePrefix (m : ℕ) : ∃ t ≥ m, (pre m).flatMap blocks = pre (2*t) := by
    induction m with
    | zero => exact ⟨0, le_rfl, rfl⟩
    | succ m ih =>
      obtain ⟨t, ht, eq⟩ := ih
      have step : pre (m+1) = pre m ++ [alternating m] := by
        dsimp only [pre]; rw [List.ofFn_succ']; simp only [List.concat_eq_append, Fin.val_castSucc,
          Fin.val_last]
      rw [step, List.flatMap_append, eq, List.flatMap_singleton]
      cases x : alternating m
      · exact ⟨t+1, by omega, by rw [append]; rfl⟩
      · exact ⟨t+2, by omega, by rw [append]; rfl⟩
  have fixed : IsSubstitutionImage blocks alternating alternating := by
    constructor
    · intro N; obtain ⟨t, ht, eq⟩ := imagePrefix N
      exact ⟨N, by change N ≤ ((pre N).flatMap blocks).length; rw [eq]; simp [pre]; omega⟩
    · intro m i hi; obtain ⟨t, _, eq⟩ := imagePrefix m
      change i < ((pre m).flatMap blocks).length at hi
      change alternating i = ((pre m).flatMap blocks).getD i false
      rw [eq] at hi ⊢
      rw [List.getD_eq_getElem _ _ hi]; simp only [pre, List.getElem_ofFn]
  have inf : BothLettersInfinite alternating := by
    constructor
    · exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ 2*n)
        (by intro i j h; dsimp at h; omega) (by intro i; simp [alternating])
    · exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ 2*n+1)
        (by intro i j h; dsimp at h; omega) (by intro i; simp [alternating, Nat.add_mod])
  have hp : ∃ p, ∀ i j, 0 < ((!![(blocks true).count true, (blocks false).count true;
      (blocks true).count false, (blocks false).count false] : Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j :=
    ⟨1, by intro i j; fin_cases i <;> fin_cases j <;> decide⟩
  have h := primitive_asymptotically_linear_classification blocks hp inf fixed 1 le_rfl
  apply (h.2.2.out 3 1).mp
  decide

end MathlibExtTest.Combinatorics.RelativePositionBinaryWordsPrimitiveFixedPointMeanValues
