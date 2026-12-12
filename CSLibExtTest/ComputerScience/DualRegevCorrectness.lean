/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.DualRegevCorrectness
import Mathlib.Tactic.NormNum

/-!
# Dual-Regev correctness tests

The four theorem projections are exercised on a two-dimensional key with nonzero
randomness, both messages, and signed noise. The general-secret noise bound is attained.

## References

* C. Gentry, C. Peikert and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*, STOC 2008.
* C. Peikert, *A Decade of Lattice Cryptography*,
  Foundations and Trends in Theoretical Computer Science 10(4) (2016).
-/

namespace CSLibExtTest.ComputerScience.DualRegevCorrectness

open Cslib.Crypto.PublicKey.DualRegev Cslib.Crypto.PublicKey.MLKEM
open scoped Matrix

private def matrix : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ 5)) :=
  fun i j => (1 + 2 * i.val + j.val : ℕ)

private def randomness : Fin 2 → ZMod (2 ^ 5) :=
  fun i => if i = 0 then 5 else 6

example (μ : Bool) :
    dotProduct ((fun _ : Fin 2 => (2 : ZMod (2 ^ 5))) ᵥ* matrix) randomness +
        (1 : ZMod (2 ^ 5)) + ((μ.toNat * 2 ^ 4 : ℕ) : ZMod (2 ^ 5)) -
        dotProduct (fun _ : Fin 2 => (2 : ZMod (2 ^ 5)))
          (matrix *ᵥ randomness + fun _ => (-1 : ZMod (2 ^ 5))) =
      ((μ.toNat * 2 ^ 4 : ℕ) : ZMod (2 ^ 5)) + 5 := by
  have h := (decryption_correctness 5 2 2 2 1 (by decide) (by decide) (by decide)).1
    matrix (fun _ => 2) randomness (fun _ => -1) 1 μ
  simpa [dotProduct, Fin.sum_univ_two] using h

example : |(1 : ℤ) - dotProduct (fun _ : Fin 2 => (2 : ℤ)) (fun _ => -1)| = 5 ∧
    |(1 : ℤ) - dotProduct (fun _ : Fin 2 => (2 : ℤ)) (fun _ => -1)| ≤ 5 := by
  constructor
  · decide
  · exact (decryption_correctness 5 2 2 2 1 (by decide) (by decide) (by decide)).2.1
      (fun _ => 2) (fun _ => -1) 1 (by decide) (by decide) (by decide)

example (μ : Bool) :
    (coefficientCompression (2 ^ 5) 1).1
      (dotProduct ((fun _ : Fin 2 => (2 : ZMod (2 ^ 5))) ᵥ* matrix) randomness +
        (1 : ZMod (2 ^ 5)) + ((μ.toNat * 2 ^ 4 : ℕ) : ZMod (2 ^ 5)) -
        dotProduct (fun _ : Fin 2 => (2 : ZMod (2 ^ 5)))
          (matrix *ᵥ randomness + fun _ => (-1 : ZMod (2 ^ 5)))) =
      (μ.toNat : ZMod 2) := by
  simpa using
    (decryption_correctness 5 2 2 2 1 (by decide) (by decide) (by decide)).2.2.1
      matrix (fun _ => 2) randomness (fun _ => -1) 1 μ
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example (μ : Bool) :
    (coefficientCompression (2 ^ 5) 1).1
      (dotProduct ((fun _ : Fin 2 => (2 : ZMod (2 ^ 5))) ᵥ* matrix) randomness +
        (-1 : ZMod (2 ^ 5)) + ((μ.toNat * 2 ^ 4 : ℕ) : ZMod (2 ^ 5)) -
        dotProduct (fun _ : Fin 2 => (2 : ZMod (2 ^ 5)))
          (matrix *ᵥ randomness + fun _ => (1 : ZMod (2 ^ 5)))) =
      (μ.toNat : ZMod 2) := by
  simpa using
    (decryption_correctness 5 2 2 2 1 (by decide) (by decide) (by decide)).2.2.1
      matrix (fun _ => 2) randomness (fun _ => 1) (-1) μ
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example (μ : Bool) :
    let e : Fin 2 → Bool := fun i => i == 0
    let u := (fun i => (e i).toNat : Fin 2 → ZMod (2 ^ 5)) ᵥ* matrix
    let b := matrix *ᵥ randomness + fun _ => (-1 : ZMod (2 ^ 5))
    let c₀ := dotProduct u randomness + (1 : ZMod (2 ^ 5)) +
      ((μ.toNat * 2 ^ 4 : ℕ) : ZMod (2 ^ 5))
    (coefficientCompression (2 ^ 5) 1).1
      (c₀ - dotProduct (fun i => (e i).toNat : Fin 2 → ZMod (2 ^ 5)) b) =
      (μ.toNat : ZMod 2) := by
  simpa using
    (decryption_correctness 5 2 2 2 1 (by decide) (by decide) (by decide)).2.2.2
      matrix (fun i => i == 0) randomness (fun _ => -1) 1 μ
      (by norm_num) (by norm_num) (by norm_num)

example (μ : Bool) :
    let e : Fin 2 → Bool := fun i => i == 0
    let u := (fun i => (e i).toNat : Fin 2 → ZMod (2 ^ 5)) ᵥ* matrix
    let b := matrix *ᵥ randomness + fun _ => (1 : ZMod (2 ^ 5))
    let c₀ := dotProduct u randomness + (-1 : ZMod (2 ^ 5)) +
      ((μ.toNat * 2 ^ 4 : ℕ) : ZMod (2 ^ 5))
    (coefficientCompression (2 ^ 5) 1).1
      (c₀ - dotProduct (fun i => (e i).toNat : Fin 2 → ZMod (2 ^ 5)) b) =
      (μ.toNat : ZMod 2) := by
  simpa using
    (decryption_correctness 5 2 2 2 1 (by decide) (by decide) (by decide)).2.2.2
      matrix (fun i => i == 0) randomness (fun _ => 1) (-1) μ
      (by norm_num) (by norm_num) (by norm_num)

end CSLibExtTest.ComputerScience.DualRegevCorrectness
