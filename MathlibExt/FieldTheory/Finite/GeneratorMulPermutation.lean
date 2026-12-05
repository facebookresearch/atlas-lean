/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`AxQM/ToMathlib/FieldTheory/Finite/GeneratorMulPermutation.lean` (Axiomatic-AI/AxQM, branch
`independent`, commit 2ccf167efca86eb5164f1df8cedb72b84626b479):
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Winston Yin, Frank Koppens

The adapted portions are the statement of `exists_linear_isCycle_perm_transvecCount` and its
docstring, which AxQM states, without proof, as
`GaloisField.exists_linear_isCycle_perm_transvecCount`, and the description of Problem 7.1 in the
module docstring of AxQM's file, which the theorem's docstring and the overview below follow.
Changes made: the theorem is renamed into this file's namespace; its docstring now says how the
transvections form a circuit, gives Problem 7.1 as AxQM describes it and ends with a `Source:`
paragraph; the proof is new. The attribution notices of AxQM's NOTICE file that pertain to this
statement are reproduced in `WantedExt/Sources/AxQM.md`.
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.IntegralDomain
import MathlibExt.LinearAlgebra.Matrix.TransvectionLength

/-!
# A cyclic `𝔽₂`-linear permutation of `GF(2ⁿ)` made of few transvections

Problem 7.1 of Nielsen and Chuang, *Quantum Computation and Quantum Information* (Efficient
temporal labeling), as Axiomatic AI's AxQM describes it, asks for circuits of polynomially many
gates in `n` that cyclically permute the populations of a diagonal `n`-qubit density matrix, other
than that of `|0…0⟩`, which they leave fixed. Labelling the `2ⁿ` basis states by the elements of
the finite field `GF(2ⁿ)`, this file gives such a circuit, made of controlled-NOT gates.

The multiplicative group of `GF(2ⁿ)` is cyclic of order `2ⁿ − 1`. Multiplication by a generator
`g` is `𝔽₂`-linear and fixes `0`, and for `n ≥ 2` it permutes the `2ⁿ − 1 ≥ 3` nonzero elements in
one cycle, since for nonzero `x` and `y` some power `gᵏ` maps `x` to `y`. Its matrix in any basis
over `𝔽₂` has nonzero determinant, so it is a product of at most `n²` transvections
(`TransvectionLength.exists_list_transvec_prod_eq_length_le_of_det_ne_zero`), and a transvection
over `𝔽₂` acts on coordinate vectors as the identity or as a controlled-NOT gate. The theorem
keeps the bound `2n²` of AxQM's statement.

## Main results

* `exists_linear_isCycle_perm_transvecCount`: for `n ≥ 2`, an `𝔽₂`-linear permutation of `GF(2ⁿ)`
  that fixes `0`, permutes the nonzero elements in one cycle and, in some basis, has as its matrix
  a product of at most `2n²` transvections.
-/

public section

open Equiv
open GaloisField

namespace MathlibExt.FieldTheory.Finite.GeneratorMulPermutation

open Matrix Matrix.TransvectionStruct in
/-- **N&C Problem 7.1 (Efficient temporal labeling), affirmative answer with the efficiency bound.**
For `n ≥ 2` there is an `𝔽₂`-linear permutation `L` of `GF(2ⁿ)`, a basis `b` of `GF(2ⁿ)` over `𝔽₂`
(indexed by `Fin n`, since `GF(2ⁿ)` is `n`-dimensional), and a list `T` of transvections with

* `L` **fixes `0`** and **cyclically permutes the `2ⁿ − 1` non-zero elements** (`IsCycle`,
  transitive on the non-zeros), and
* the matrix of `L` in the basis `b` equal to the product of the transvections in `T`, with
  `T.length ≤ 2n²`.

A transvection over `𝔽₂` acts on coordinate vectors as the identity or as a controlled-NOT gate, so
the transvections of `T`, applied from the last to the first, form a circuit of at most `2n²`
controlled-NOT gates that maps the coordinates of each `x` in the basis `b` to those of `L x`.

Nielsen and Chuang's Problem 7.1, as Axiomatic AI describes it, asks for circuits of polynomially
many gates in `n` that cyclically permute the populations `p₁, …, p_{2ⁿ−1}` of a diagonal `n`-qubit
density matrix `diag(p₀, p₁, …, p_{2ⁿ−1})` and leave the population `p₀` of `|0…0⟩` fixed.

Source: M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
University Press, Problem 7.1, in the numbering of Axiomatic AI's formalization
`GaloisField.exists_linear_isCycle_perm_transvecCount` in
`AxQM/ToMathlib/FieldTheory/Finite/GeneratorMulPermutation.lean` (Axiomatic-AI/AxQM, branch
`independent`, 2ccf167), which cites the book by item and page (p. 346).
-/
theorem exists_linear_isCycle_perm_transvecCount (n : ℕ) (hn : 2 ≤ n) :
    ∃ (L : GaloisField 2 n ≃ₗ[ZMod 2] GaloisField 2 n)
      (b : Module.Basis (Fin n) (ZMod 2) (GaloisField 2 n))
      (T : List (TransvectionStruct (Fin n) (ZMod 2))),
      L 0 = 0 ∧ Equiv.Perm.IsCycle L.toEquiv ∧
        (∀ x y : GaloisField 2 n, x ≠ 0 → y ≠ 0 → ∃ k : ℕ, (L.toEquiv ^ k) x = y) ∧
        LinearMap.toMatrix b b L.toLinearMap = (T.map toMatrix).prod ∧ T.length ≤ 2 * n ^ 2 := by
  have hn0 : n ≠ 0 := by omega
  -- `L` is the multiplication by a generator `g` of the cyclic group of units.
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 n)ˣ)
  set L := Units.mulLeftLinearEquiv (ZMod 2) (GaloisField 2 n) g with hL
  have hpow (k : ℕ) (x : GaloisField 2 n) :
      (L.toEquiv ^ k) x = (g : GaloisField 2 n) ^ k * x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', mul_assoc]
      simp [L]
  -- Every nonzero `y` is `gᵏ x` for any nonzero `x`, as `y * x⁻¹` is a power of `g`.
  have htrans (x y : GaloisField 2 n) (hx : x ≠ 0) (hy : y ≠ 0) :
      ∃ k : ℕ, (L.toEquiv ^ k) x = y := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, g ^ k = Units.mk0 (y * x⁻¹) (mul_ne_zero hy (inv_ne_zero hx)) :=
      mem_powers_iff_mem_zpowers.mpr (hg _)
    refine ⟨k, ?_⟩
    rw [hpow, ← Units.val_pow_eq_pow_val, hk, Units.val_mk0, mul_assoc, inv_mul_cancel₀ hx,
      mul_one]
  -- `g ≠ 1`, as `g` has order `2ⁿ − 1 ≥ 3`.
  have hg1 : (g : GaloisField 2 n) ≠ 1 := by
    intro h
    have hord := orderOf_eq_card_of_forall_mem_zpowers hg
    rw [Units.ext (h.trans Units.val_one.symm), orderOf_one, Nat.card_units,
      GaloisField.card 2 n hn0] at hord
    have : 4 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) hn
    omega
  have hcycle : Equiv.Perm.IsCycle L.toEquiv := by
    refine ⟨1, ?_, fun y hy => ?_⟩
    · simpa [L] using hg1
    · have hy0 : y ≠ 0 := by
        rintro rfl
        exact hy (by simp [L])
      obtain ⟨k, hk⟩ := htrans 1 y one_ne_zero hy0
      exact ⟨k, by rw [zpow_natCast]; exact hk⟩
  -- In any basis, the matrix of `L` has nonzero determinant.
  let b : Module.Basis (Fin n) (ZMod 2) (GaloisField 2 n) :=
    Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 n) (GaloisField.finrank 2 hn0)
  have hdet : (LinearMap.toMatrix b b L.toLinearMap).det ≠ 0 := by
    rw [LinearMap.det_toMatrix]
    exact (LinearEquiv.isUnit_det' L).ne_zero
  obtain ⟨T, hT, hlen⟩ := open MathlibExt.LinearAlgebra.Matrix.TransvectionLength in
    exists_list_transvec_prod_eq_length_le_of_det_ne_zero _ hdet
  refine ⟨L, b, T, map_zero L, hcycle, htrans, hT, ?_⟩
  rw [Fintype.card_fin] at hlen
  rw [two_mul]
  exact hlen.trans (Nat.le_add_right _ _)

end MathlibExt.FieldTheory.Finite.GeneratorMulPermutation
