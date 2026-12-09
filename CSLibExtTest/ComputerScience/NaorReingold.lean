/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.NaorReingold
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for Naor–Reingold evaluation cost and hashing

These tests apply `Cslib.Crypto.NaorReingold.evaluation` in the group
`Multiplicative (ZMod 5)` to all four two-bit inputs and to hashing with two output
bits at distinct group elements. They reuse `Cslib.Crypto.NaorReingold.eval_eq_pow`.

The private fixtures `CSLibExtTest.ComputerScience.NaorReingold.generator` and
`CSLibExtTest.ComputerScience.NaorReingold.key` give a generator and modular key;
`CSLibExtTest.ComputerScience.NaorReingold.generator_generates` verifies generation.

## References

* M. Naor and O. Reingold, *Number-Theoretic Constructions of Efficient Pseudo-Random
  Functions*, Journal of the ACM 51(2):231–262 (2004), https://doi.org/10.1145/972639.972643;
  D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
  Exercise 10.4 (evaluation formula) and Chapter 7 (universal hashing).
-/

namespace CSLibExtTest.ComputerScience.NaorReingold

open Cslib.Crypto.NaorReingold
open Multiplicative (ofAdd)

private def generator : Multiplicative (ZMod 5) := ofAdd 1

private def key : Fin 3 → ZMod 5 := ![2, 3, 4]

private theorem generator_generates (y : Multiplicative (ZMod 5)) :
    y ∈ Subgroup.zpowers generator := by
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨(y.toAdd.val : ℤ), ?_⟩
  change ofAdd ((y.toAdd.val : ℤ) • (1 : ZMod 5)) = y
  simp

example :
    (evalWithCost generator key ![false, false]).1 = ofAdd 2 ∧
    (evalWithCost generator key ![false, false]).2.1 = 0 ∧
    (evalWithCost generator key ![false, false]).2.1 ≤ 2 ∧
    (evalWithCost generator key ![false, false]).2.2 = 1 := by
  have h := (evaluation (q := 5) (by decide) generator generator_generates
    (by simp) 2 2).1 key ![false, false]
  rw [eval_eq_pow] at h
  convert h using 1 <;>
    simp only [Fin.isValue, Finset.univ_fin2, and_congr_left_iff, and_imp] <;> decide

example :
    (evalWithCost generator key ![true, false]).1 = ofAdd 1 ∧
    (evalWithCost generator key ![true, false]).2.1 = 1 ∧
    (evalWithCost generator key ![true, false]).2.1 ≤ 2 ∧
    (evalWithCost generator key ![true, false]).2.2 = 1 := by
  have h := (evaluation (q := 5) (by decide) generator generator_generates
    (by simp) 2 2).1 key ![true, false]
  rw [eval_eq_pow] at h
  convert h using 1 <;>
    simp only [Fin.isValue, Finset.univ_fin2, and_congr_left_iff, and_imp] <;> decide

example :
    (evalWithCost generator key ![false, true]).1 = ofAdd 3 ∧
    (evalWithCost generator key ![false, true]).2.1 = 1 ∧
    (evalWithCost generator key ![false, true]).2.1 ≤ 2 ∧
    (evalWithCost generator key ![false, true]).2.2 = 1 := by
  have h := (evaluation (q := 5) (by decide) generator generator_generates
    (by simp) 2 2).1 key ![false, true]
  rw [eval_eq_pow] at h
  convert h using 1 <;>
    simp only [Fin.isValue, Finset.univ_fin2, and_congr_left_iff, and_imp] <;> decide

example :
    (evalWithCost generator key ![true, true]).1 = ofAdd 4 ∧
    (evalWithCost generator key ![true, true]).2.1 = 2 ∧
    (evalWithCost generator key ![true, true]).2.1 ≤ 2 ∧
    (evalWithCost generator key ![true, true]).2.2 = 1 := by
  have h := (evaluation (q := 5) (by decide) generator generator_generates
    (by simp) 2 2).1 key ![true, true]
  rw [eval_eq_pow] at h
  convert h using 1 <;>
    simp only [Fin.isValue, Finset.univ_fin2, and_congr_left_iff, and_imp] <;> decide

open Classical in
example :
    let : DecidableEq (Multiplicative (ZMod 5)) := Classical.decEq _
    Cslib.Crypto.BoundedUniversalHashing.collisionProbability
      (fun (h : Multiplicative (ZMod 5) → Fin 2 → Bool) y => h y)
      (ofAdd 1) (ofAdd 2) ≤ 1 / (2 : ℝ) ^ 2 := by
  let : DecidableEq (Multiplicative (ZMod 5)) := Classical.decEq _
  apply (evaluation (q := 5) (by decide) generator generator_generates
    (by simp) 2 2).2.2.2 (ofAdd 1) (ofAdd 2)
  change (1 : ZMod 5) ≠ 2
  decide

end CSLibExtTest.ComputerScience.NaorReingold
