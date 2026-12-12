/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Tauto

/-!
# Off-diagonal commutators with a fixed block idempotent

The first matrix in the commutator is fixed: it is the identity on the first summand and
zero on the second. The off-diagonal blocks of the other idempotent are therefore forced.
Completing the squares in its two diagonal blocks yields compatible square roots.
-/

open Matrix

namespace Matrix.FixedIdempotent

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

private noncomputable def half (n : Type*) [DecidableEq n] : Matrix n n ℂ := (1 / 2 : ℂ) • 1
private noncomputable def quarter (n : Type*) [DecidableEq n] : Matrix n n ℂ := (1 / 4 : ℂ) • 1
private noncomputable def fixed (a b : Type*) [DecidableEq a] : Matrix (a ⊕ b) (a ⊕ b) ℂ :=
  fromBlocks (1 : Matrix a a ℂ) 0 0 (0 : Matrix b b ℂ)
private noncomputable def off (B : Matrix a b ℂ) (C : Matrix b a ℂ) : Matrix (a ⊕ b) (a ⊕ b) ℂ :=
  fromBlocks 0 B C 0
private noncomputable def witness (B : Matrix a b ℂ) (C : Matrix b a ℂ)
    (S : Matrix a a ℂ) (T : Matrix b b ℂ) : Matrix (a ⊕ b) (a ⊕ b) ℂ :=
  fromBlocks (half a + S) B (-C) (half b - T)
private def Roots (B : Matrix a b ℂ) (C : Matrix b a ℂ)
    (S : Matrix a a ℂ) (T : Matrix b b ℂ) : Prop :=
  S * S = B * C + quarter a ∧ T * T = C * B + quarter b ∧ S * B = B * T ∧ T * C = C * S

private theorem eq_iff_of_same_defect {M : Type*} [AddGroup M] {x y u v : M}
    (h : x - y = u - v) : x = y ↔ u = v := by
  calc
    x = y ↔ x - y = 0 := sub_eq_zero.symm
    _ ↔ u - v = 0 := by rw [h]
    _ ↔ u = v := sub_eq_zero

/- The block witness is idempotent exactly when its parameters satisfy the two square
identities and the two intertwining identities. -/
private theorem witness_idempotent_iff (B : Matrix a b ℂ) (C : Matrix b a ℂ)
    (S : Matrix a a ℂ) (T : Matrix b b ℂ) :
    witness B C S T * witness B C S T = witness B C S T ↔ Roots B C S T := by
  unfold witness
  rw [fromBlocks_multiply, fromBlocks_inj]
  calc
    _ ↔ S * S = B * C + quarter a ∧ S * B = B * T ∧
        T * C = C * S ∧ T * T = C * B + quarter b := by
      refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
      all_goals
        apply eq_iff_of_same_defect
        simp only [half, quarter, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one]
        module
    _ ↔ Roots B C S T := by unfold Roots; tauto

omit [DecidableEq b] in
private lemma fixed_comm_blocks (X : Matrix a a ℂ) (Y : Matrix a b ℂ)
    (Z : Matrix b a ℂ) (W : Matrix b b ℂ) :
    fixed a b * fromBlocks X Y Z W - fromBlocks X Y Z W * fixed a b = off Y (-Z) := by
  simp only [fixed, off, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, add_zero]
  ext (i | i) (j | j) <;> simp

private lemma witness_comm (B : Matrix a b ℂ) (C : Matrix b a ℂ)
    (S : Matrix a a ℂ) (T : Matrix b b ℂ) :
    fixed a b * witness B C S T - witness B C S T * fixed a b = off B C := by
  rw [witness, fixed_comm_blocks, neg_neg]

private lemma recover_witness (B : Matrix a b ℂ) (C : Matrix b a ℂ)
    (Q : Matrix (a ⊕ b) (a ⊕ b) ℂ) (hc : fixed a b * Q - Q * fixed a b = off B C) :
    witness B C (Q.toBlocks₁₁ - half a) (half b - Q.toBlocks₂₂) = Q := by
  have h := fixed_comm_blocks Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₂₁ Q.toBlocks₂₂
  rw [fromBlocks_toBlocks] at h
  have h' := h.symm.trans hc
  have hb : Q.toBlocks₁₂ = B := congrArg Matrix.toBlocks₁₂ h'
  have hz : -Q.toBlocks₂₁ = C := congrArg Matrix.toBlocks₂₁ h'
  have hd₁ : half a + (Q.toBlocks₁₁ - half a) = Q.toBlocks₁₁ := by abel
  have hd₂ : half b - (half b - Q.toBlocks₂₂) = Q.toBlocks₂₂ := by abel
  rw [witness, hd₁, hd₂, ← hb, ← hz, neg_neg, fromBlocks_toBlocks]

/-- **An explicit idempotent realizing a prescribed off-diagonal commutator.**

Let $B,C$ be complex rectangular matrices of opposite shapes. Suppose $S^2=BC+I/4$,
$T^2=CB+I/4$, $SB=BT$ and $TC=CS$, where each identity matrix has the indicated block size.
Put $P=\operatorname{diag}(I,0)$ and define
$Q=\left(\begin{smallmatrix}I/2+S&B\\-C&I/2-T\end{smallmatrix}\right)$.
Then $Q^2=Q$ and the commutator $PQ-QP$ has zero diagonal blocks, upper-right block $B$ and
lower-left block $C$. No Hermitian structure is assumed of the idempotent or the square roots.

Source: The explicit finite-dimensional block witness from compatible square roots is proved
here. -/
public theorem blockWitness_spec (B : Matrix a b ℂ) (C : Matrix b a ℂ)
    (S : Matrix a a ℂ) (T : Matrix b b ℂ)
    (hS : S * S = B * C + (1 / 4 : ℂ) • 1) (hT : T * T = C * B + (1 / 4 : ℂ) • 1)
    (hB : S * B = B * T) (hC : T * C = C * S) :
    let P := fromBlocks (1 : Matrix a a ℂ) 0 0 (0 : Matrix b b ℂ)
    let Q := fromBlocks ((1 / 2 : ℂ) • 1 + S) B (-C) ((1 / 2 : ℂ) • 1 - T)
    Q * Q = Q ∧ P * Q - Q * P = fromBlocks 0 B C 0 := by
  exact ⟨(witness_idempotent_iff B C S T).2 ⟨hS, hT, hB, hC⟩, witness_comm B C S T⟩

/-- **Drnovšek’s fixed-idempotent commutator criterion for an off-diagonal complex matrix.**

Let $B$ and $C$ be arbitrary $m\times n$ and $n\times m$ complex matrices. The block matrix
with upper-right block $B$, lower-left block $C$ and zero diagonal blocks equals $PQ-QP$ for
$P=\operatorname{diag}(I_m,0_n)$ and some idempotent $Q$ if and only if there are square
matrices $S,T$ of sizes $m,n$ such that $S^2=BC+I_m/4$, $T^2=CB+I_n/4$, $SB=BT$ and
$TC=CS$. The last two conditions must hold for the same pair of roots. No self-adjointness
or invertibility assumption is made.

Source: R. Drnovšek, *On commutators of idempotents*, Linear and Multilinear Algebra (2024),
1–6, [DOI](https://doi.org/10.1080/03081087.2024.2368734), read in
[arXiv:2311.16724v1, Theorem 2.2, pp. 3–4](https://arxiv.org/pdf/2311.16724v1#page=3).
The source states the criterion for operators on a decomposed complex Banach space; this is
the finite-dimensional matrix specialization. -/
public theorem exists_commutator_iff (B : Matrix a b ℂ) (C : Matrix b a ℂ) :
    let P := fromBlocks (1 : Matrix a a ℂ) 0 0 (0 : Matrix b b ℂ)
    (∃ Q : Matrix (a ⊕ b) (a ⊕ b) ℂ, Q * Q = Q ∧ P * Q - Q * P = fromBlocks 0 B C 0) ↔
      ∃ (S : Matrix a a ℂ) (T : Matrix b b ℂ),
        S * S = B * C + (1 / 4 : ℂ) • 1 ∧ T * T = C * B + (1 / 4 : ℂ) • 1 ∧
          S * B = B * T ∧ T * C = C * S := by
  constructor
  · rintro ⟨Q, hQ, hc⟩
    let S := Q.toBlocks₁₁ - half a
    let T := half b - Q.toBlocks₂₂
    have he : witness B C S T = Q := recover_witness B C Q hc
    exact ⟨S, T, (witness_idempotent_iff B C S T).mp (by rwa [he])⟩
  · rintro ⟨S, T, hS, hT, hB, hC⟩
    exact ⟨witness B C S T, blockWitness_spec B C S T hS hT hB hC⟩

end Matrix.FixedIdempotent
