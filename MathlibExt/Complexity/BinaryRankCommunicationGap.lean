/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Discrepancy
import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Protocol Discrepancy Matrix

/-- **Binary rank can grow linearly with communication.** On two $n$-bit strings take the
inner product modulo two. Its zero-one matrix over the two-element field has rank exactly
$n$. For $n\ge8$, every public-coin two-party protocol for this function with error at most
one third on each input has worst-case bit cost at least $n/4$. The shared seed is uniform
on a finite nonempty set. Thus a logarithmic bound in the binary rank cannot hold even with
bounded error, let alone for exact deterministic computation.

Source: A. Rao and A. Yehudayoff, [*Communication
Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf), 2016-02-22 author
draft, Exercise 2.5, p. 44, asks for a deterministic separation using binary rank. Theorem
5.6, p. 66, gives an inner-product communication lower bound under uniform inputs. The exact
binary rank and the explicit $n/4$ public-coin bound at error $1/3$ for $n\ge8$ are proved
here. -/
theorem binary_rank_communication_gap (n : ℕ) :
    (commMatrix (ZMod 2) (innerProduct n)).rank = n ∧
      ∀ {R : Type*} [Fintype R] [Nonempty R] (P : PublicCoinProtocol (Bits n) (Bits n) R),
        8 ≤ n → (∀ x y, (P.errorProb (innerProduct n) x y : ℝ) ≤ 1/3) → (n:ℝ)/4 ≤ P.cost := by
  classical
  let M := commMatrix (ZMod 2) (innerProduct n)
  let X : Matrix (Bits n) (Fin n) (ZMod 2) := of fun x i => x i
  have entry (x y : Bits n) : M x y = x ⬝ᵥ y := by
    change (if decide (x ⬝ᵥ y = 1) then (1:ZMod 2) else 0) = _
    rcases (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) (x ⬝ᵥ y) with h|h <;> simp [h]
  have fac : M = X * X.transpose := by ext x y; rw [entry]; rfl
  have up : M.rank ≤ n := by
    rw [fac]; exact (rank_mul_le_left ..).trans (by simpa using X.rank_le_card_width)
  let e (i : Fin n) : Bits n := Pi.single i 1
  have ident : M.submatrix e e = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) := by
    ext i j; change M (e i) (e j) = _; rw [entry,Matrix.one_apply]
    simp [e,Pi.single_apply,eq_comm]
  have low := M.rank_submatrix_le e e; rw [ident,rank_one,Fintype.card_fin] at low
  exact ⟨le_antisymm up low,fun P hn err => innerProduct_publicCoin_linear_lower_bound n P hn err⟩

end MathlibExt.Computability.CommunicationComplexity
