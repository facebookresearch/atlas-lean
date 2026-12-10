/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.ReedSolomonErrorsErasures
public import CSLibExt.Computability.Decidability.RAMMachines
import Batteries.Util.ProofWanted

/-! # Cubic-time Reed–Solomon decoding with errors and erasures -/

open Cslib.Decidability Finset Polynomial

namespace Cslib.CodingTheory.ReedSolomon

-- Finite field elements have arbitrary distinct labels below q; q labels an erasure.
-- The field tables model unit-cost arithmetic, not part of the received-word preprocessing:
-- a pointer per left operand allows constant-time access without address multiplication.
private def decoderInput {F : Type*} [Field F] {n q : ℕ} (label : F ≃ Fin q) (k : ℕ)
    (a : Fin n → F) (S : Finset (Fin n)) (w : Fin n → F) : List ℕ :=
  let header := [n, k, q, (label 0).val, (label 1).val] ++ List.ofFn (fun i ↦ (label (a i)).val) ++
    List.ofFn (fun i ↦ if i ∈ S then (label (w i)).val else q)
  let rowStart := header.length + q
  let offsets := List.ofFn (fun i : Fin q ↦ rowStart + i.val * (2 + 2 * q))
  let rows := (List.finRange q).flatMap fun i ↦
    let x := label.symm i
    [(label (-x)).val, (label x⁻¹).val] ++ List.ofFn (fun j ↦ (label (x + label.symm j)).val) ++
      List.ofFn (fun j ↦ (label (x * label.symm j)).val)
  header ++ offsets ++ rows

/-- **Cubic-time correction of Reed–Solomon errors and erasures.** A length-$n$, dimension-$k$
Reed–Solomon code over a finite field admits a decoder running in $O(n^3)$ time with unit-cost
field arithmetic. On distinct evaluation points and any received word with $s$ marked erasures,
it recovers the coefficients of every message polynomial of degree less than $k$ having $e$
disagreements outside the erasures whenever $2e+s<n-k+1$. This includes pure errors and pure
erasures. The time bound is uniform in the word, points and field: a fixed random-access program
uses labels for field symbols, a separate erasure label, and constant-time field-operation tables.
The tables represent the given field, not a precomputed decoding table.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), draft dated August 26, 2025, §14.2, Theorems 14.2.1–14.2.2, p. 292; the uniform random-access-machine formulation with field-operation tables is this statement's. -/
theorem_wanted cubicTimeErrorsErasures :
    ∃ (program : List RAMInstr) (C : ℕ), ∀ {F : Type} [Field F] [DecidableEq F] {q n k : ℕ},
      ∀ (label : F ≃ Fin q) (a : Fin n ↪ F), k ≤ n → ∀ (S : Finset (Fin n)) (w : Fin n → F),
        let out := ramExecN program (C * (n + 1) ^ 3) (ramInit (decoderInput label k a S w))
        program.length ≤ out.pc ∧ ∀ p : F[X], p.degree < k →
          2 * (S.filter fun i ↦ w i ≠ encode a p i).card + (n - S.card) < n - k + 1 →
            ∀ j : Fin k, out.regs j = (label (p.coeff j)).val

end Cslib.CodingTheory.ReedSolomon
