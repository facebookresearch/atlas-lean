/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Matrix

/-- **One-way cost of membership in graph subspaces.**
One player holds an $h$ by $w$ matrix over the two-element field. The receiver holds a pair
of binary vectors $x,y$ of lengths $w,h$ and must decide whether $y=Mx$, that is, whether
the pair lies in the graph of the linear map. A single deterministic fixed-length message
of $b$ bits, sent by the matrix holder, suffices for all inputs exactly when $hw\le b$.
The receiver need not report the answer back. Zero input or output dimension is allowed.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 1, span problem, Claim 1.21 and Theorem 1.22, pp. 24–25.
This is the one-way graph-subspace family; the source considers general subspaces and
two-way asymmetric protocols. -/
theorem one_way_subspace_graphs (h w b : ℕ) :
    (∃ (send : Matrix (Fin h) (Fin w) (ZMod 2) → Fin b → Bool)
      (recv : (Fin b → Bool) → (Fin w → ZMod 2) → (Fin h → ZMod 2) → Bool),
      ∀ M x y, recv (send M) x y = decide (M.mulVec x = y)) ↔ h*w ≤ b := by
  classical
  let T := Matrix (Fin h) (Fin w) (ZMod 2)
  have size : Fintype.card T = 2^(h*w) := by
    change Fintype.card (Fin h → Fin w → ZMod 2) = _
    simp [← pow_mul,Nat.mul_comm]
  constructor
  · rintro ⟨send,recv,correct⟩
    have inj : Function.Injective send := by
      intro M N eq; apply Matrix.ext_of_mulVec_single; intro j
      let x : Fin w → ZMod 2 := Pi.single j 1
      have e := correct M x (M.mulVec x); rw [eq,correct N] at e
      exact Eq.symm (show N.mulVec x = M.mulVec x by simpa using e)
    have le := Fintype.card_le_of_injective send inj; change Fintype.card T ≤ _ at le
    rw [size,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at le
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le
  · intro enough
    obtain ⟨e⟩ : Nonempty (T ↪ (Fin b → Bool)) := Function.Embedding.nonempty_of_card_le
      (by rw [size,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
          exact Nat.pow_le_pow_right (by decide) enough)
    let dec := Function.invFun e
    refine ⟨e,fun m x y => decide ((dec m).mulVec x = y),?_⟩
    intro M x y; change decide ((dec (e M)).mulVec x = y) = _
    rw [show dec (e M) = M from Function.leftInverse_invFun e.injective _]

end MathlibExt.Computability.CommunicationComplexity
