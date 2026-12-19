/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.ClassRefuters
import CSLibExt.Computability.Complexity.PairProjection

/-! # Tests for refuters against a class of probabilistic algorithms -/

namespace Cslib.Complexity.ClassRefuters

open MathlibExt.Probability.Streaming (StreamingAlgorithm)
open Cslib.Complexity.Refuters (unary)

/-! ### Inputs on which an algorithm fails -/

/-- One coin on one-bit inputs: the input bit XOR the coin. -/
private def noisyCopy : ProbAlgorithm 1 where
  desc := [true]
  coins := 1
  run x r := [xor (x 0) (r 0)]

-- It outputs its input for one of its two coin strings, with probability `1/2 < 2/3`, so it fails
-- to compute the identity on each input.
example (x : Fin 1 → Bool) : noisyCopy.FailsAt id x := by
  show 3 * Set.ncard {r : Fin 1 → Bool | [xor (x 0) (r 0)] = List.ofFn x} < 2 * 2 ^ 1
  have h : {r : Fin 1 → Bool | [xor (x 0) (r 0)] = List.ofFn x} = {fun _ => false} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, List.ofFn_succ, List.ofFn_zero,
      List.cons.injEq, and_true]
    constructor
    · intro hr
      funext i
      rw [Fin.fin_one_eq_zero i]
      cases hx : x 0 <;> cases hr0 : r 0 <;> simp_all
    · rintro rfl
      simp
  rw [h, Set.ncard_singleton]
  decide

/-- No coins: the input itself. -/
private def copy (n : ℕ) : ProbAlgorithm n where
  desc := []
  coins := 0
  run x _ := List.ofFn x

-- A coinless algorithm computing the identity outputs it with probability `1`: it fails nowhere.
private theorem not_copy_failsAt (n : ℕ) (x : Fin n → Bool) : ¬ (copy n).FailsAt id x := by
  simp [ProbAlgorithm.FailsAt, copy]

/-- No coins: the empty string, with description `0ⁿ`. -/
private def silent (n : ℕ) : ProbAlgorithm n where
  desc := List.replicate n false
  coins := 0
  run _ _ := []

-- `x ↦ 1x` never takes the empty value, so `silent n` fails to compute it on every input.
private theorem silent_failsAt (n : ℕ) (x : Fin n → Bool) :
    (silent n).FailsAt (true :: ·) x := by
  simp [ProbAlgorithm.FailsAt, silent]

/-! ### Refuters -/

-- Printing `1ⁿ`, the first component of the input, refutes `x ↦ 1x` against `{silent n}`.
example : IsRefuter (fun n => {silent n}) (true :: ·) (fun p => Part.some p.1) := by
  refine ⟨Computable.fst.partrec, fun n C hC => ?_⟩
  rw [Set.mem_singleton_iff] at hC
  subst hC
  exact ⟨fun _ => true, by simp [unary, List.ofFn_const], silent_failsAt n _⟩

-- The same map is polynomial-time computable, so it is an FP-refuter.
example : IsFPRefuter (fun n => {silent n}) (true :: ·) Prod.fst := by
  refine ⟨Cslib.Complexity.isPolyTime_fst, fun n C hC => ?_⟩
  rw [Set.mem_singleton_iff] at hC
  subst hC
  exact ⟨fun _ => true, by simp [unary, List.ofFn_const], silent_failsAt n _⟩

-- Against a class holding an algorithm that computes `f` everywhere, there is no refuter, no
-- FP-refuter and no BPP-refuter for `f`.
example (A : List Bool × List Bool →. List Bool) : ¬ IsRefuter (fun n => {copy n}) id A := by
  rintro ⟨-, h⟩
  obtain ⟨x, -, hx⟩ := h 0 (copy 0) rfl
  exact not_copy_failsAt 0 x hx

example (A : List Bool × List Bool → List Bool) : ¬ IsFPRefuter (fun n => {copy n}) id A := by
  rintro ⟨-, h⟩
  obtain ⟨x, -, hx⟩ := h 0 (copy 0) rfl
  exact not_copy_failsAt 0 x hx

example (q : Polynomial ℕ) (A : List Bool × List Bool × List Bool → List Bool) :
    ¬ IsBPPRefuter (fun n => {copy n}) id q A := by
  rintro ⟨-, h⟩
  have hcount := h 0 (copy 0) rfl
  have hempty : {r : Fin (q.eval (0 + (copy 0).desc.length)) → Bool | ∃ x : Fin 0 → Bool,
      A (unary 0, (copy 0).desc, List.ofFn r) = List.ofFn x ∧ (copy 0).FailsAt id x} = ∅ :=
    Set.eq_empty_of_forall_notMem fun r ⟨x, _, hx⟩ => not_copy_failsAt 0 x hx
  rw [hempty, Set.ncard_empty] at hcount
  have : 0 < 2 ^ q.eval (0 + (copy 0).desc.length) := Nat.two_pow_pos _
  omega

/-! ### The class `str-TISP[t(n), s(n)]` -/

/-- One bit of memory and no coins: whether a `1` has been read. -/
private def orStream : StreamingAlgorithm Bool (Fin 0 → Bool) 1 where
  init _ := 0
  step _ q b := if b then 1 else q
  out _ q := (Encodable.encode [decide (q = 1)] : ℝ)

private theorem foldl_or (l : List Bool) (q : Fin (2 ^ 1)) :
    l.foldl (fun q b => if b then 1 else q) q = if true ∈ l then 1 else q := by
  induction l generalizing q with
  | nil => simp
  | cons b l ih =>
    cases b
    · simpa using ih q
    · simpa using ih 1

private theorem orStream_output (r : Fin 0 → Bool) (l : List Bool) :
    orStream.output r l = (Encodable.encode [decide (true ∈ l)] : ℝ) := by
  simp only [StreamingAlgorithm.output, orStream, foldl_or]
  by_cases h : true ∈ l <;> simp [h]

/-- No coins: whether the input contains a `1`, with description `0ⁿ`. -/
private def orAlg (n : ℕ) : ProbAlgorithm n where
  desc := List.replicate n false
  coins := 0
  run x _ := [decide (true ∈ List.ofFn x)]

-- In a model where every program halts within `n` steps on `n`-bit inputs, `orAlg n` is in
-- `str-TISP[n, 1]`: one bit of memory suffices.
example (n : ℕ) : orAlg n ∈ strTISP (fun _ n _ _ _ T => n ≤ T) id (fun _ => 1) n :=
  ⟨by simp [orAlg], 1, le_rfl, orStream, le_rfl, fun x r => orStream_output r _⟩

-- With no memory a streaming algorithm has one state, so its output does not depend on the
-- stream, and `orAlg 1` is not in `str-TISP[n, 0]` of that model.
example : orAlg 1 ∉ strTISP (fun _ n _ _ _ T => n ≤ T) id (fun _ => 0) 1 := by
  rintro ⟨-, s', hs', S, -, hS⟩
  obtain rfl : s' = 0 := Nat.le_zero.mp hs'
  let r : Fin (orAlg 1).coins → Bool := fun i => i.elim0
  have hconst : S.output r (List.ofFn ![false]) = S.output r (List.ofFn ![true]) := by
    simp only [StreamingAlgorithm.output]
    congr 1
    exact (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm
  rw [hS, hS] at hconst
  simp [orAlg] at hconst

/-- If descriptions and running times range freely, then at every length `n` the class contains
the algorithm with description `0ⁿ` and constant output `f(A(1ⁿ, 0ⁿ))`, which `A` does not
refute. -/
private theorem not_refutes_free (t s : ℕ → ℕ) (f : List Bool → List Bool)
    (A : List Bool × List Bool →. List Bool) (n : ℕ) :
    ¬ ∀ C ∈ strTISP (fun _ _ _ _ _ _ => True) t s n, ∃ x : Fin n → Bool,
      List.ofFn x ∈ A (unary n, C.desc) ∧ C.FailsAt f x := by
  classical
  intro h
  let d : List Bool := List.replicate n false
  let y : List Bool := (A (unary n, d)).getOrElse []
  let C : ProbAlgorithm n := ⟨d, 0, fun _ _ => f y⟩
  let S : StreamingAlgorithm Bool (Fin 0 → Bool) 0 :=
    ⟨fun _ => 0, fun _ q _ => q, fun _ _ => (Encodable.encode (f y) : ℝ)⟩
  obtain ⟨x, hx, hfail⟩ :=
    h C ⟨by simp [C, d], 0, Nat.zero_le _, S, trivial, fun _ _ => rfl⟩
  have hy : y = List.ofFn x :=
    (Part.getOrElse_of_dom _ hx.fst []).trans (Part.get_eq_of_mem hx hx.fst)
  have hset : {r : Fin C.coins → Bool | C.run x r = f (List.ofFn x)} = Set.univ := by
    ext r
    simp [C, hy]
  rw [ProbAlgorithm.FailsAt, hset, Set.ncard_univ] at hfail
  simp [C] at hfail

-- So the machine model cannot be dropped: with free descriptions and times there is no refuter,
-- and no FP-refuter, for any `f`.
example (t s : ℕ → ℕ) (f : List Bool → List Bool) (A : List Bool × List Bool →. List Bool) :
    ¬ IsRefuter (strTISP (fun _ _ _ _ _ _ => True) t s) f A :=
  fun h => not_refutes_free t s f A 1 (h.2 1)

example (t s : ℕ → ℕ) (f : List Bool → List Bool) (A : List Bool × List Bool → List Bool) :
    ¬ IsFPRefuter (strTISP (fun _ _ _ _ _ _ => True) t s) f A := by
  refine fun h => not_refutes_free t s f (fun p => Part.some (A p)) 1 fun C hC => ?_
  obtain ⟨x, hx, hfail⟩ := h.2 1 C hC
  exact ⟨x, Part.mem_some_iff.mpr hx.symm, hfail⟩

-- In a model where the program `d` outputs the bitstring `d` itself, whatever the input and the
-- seed, each member of the class on `n`-bit inputs outputs its description, of length `n`.
-- Printing `1ⁿ` then refutes `x ↦ x1`, whose values on `n`-bit inputs have length `n + 1`: this
-- class, unlike the one with free descriptions, has an FP-refuter.
example (t s : ℕ → ℕ) :
    IsFPRefuter (strTISP (fun d _ _ _ S _ => ∀ r l, S.output r l = (Encodable.encode d : ℝ)) t s)
      (· ++ [true]) Prod.fst := by
  refine ⟨Cslib.Complexity.isPolyTime_fst, fun n C hC => ?_⟩
  obtain ⟨hlen, s', -, S, hRuns, hS⟩ := hC
  have hrun (x : Fin n → Bool) (r : Fin C.coins → Bool) : C.run x r = C.desc :=
    Encodable.encode_injective (Nat.cast_injective ((hS x r).symm.trans (hRuns r _)))
  refine ⟨fun _ => true, by simp [unary, List.ofFn_const], ?_⟩
  have hempty : {r : Fin C.coins → Bool |
      C.run (fun _ => true) r = List.ofFn (fun _ : Fin n => true) ++ [true]} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun r hr => ?_
    have hlen' := congrArg List.length ((hrun _ r).symm.trans hr)
    simp [hlen] at hlen'
  rw [ProbAlgorithm.FailsAt, hempty, Set.ncard_empty, Nat.mul_zero]
  exact Nat.mul_pos two_pos (Nat.two_pow_pos _)

end Cslib.Complexity.ClassRefuters
