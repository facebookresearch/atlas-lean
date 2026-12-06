/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.ReedSolomon
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Folded Reed–Solomon codes

A word is `n` blocks of `s` field elements. Block `i` records evaluations at
`α i, γ * α i, …, γ^(s-1) * α i`, not derivatives at `α i`. Folding reindexes the ordinary
Reed–Solomon evaluation word without changing its dimension over the ground field. When the
`n * s` evaluation points are distinct and `k ≤ n * s`, the code of polynomials of degree
less than `k` has dimension `k` and rate `k / (n * s)` in scalar symbols. Geometric block
starts `α i = γ^(s * i)` give distinct points if `n * s ≤ orderOf γ`.

## References

* V. Guruswami and A. Rudra, *Explicit codes achieving list decoding capacity:
  error-correction with optimal redundancy*, IEEE Transactions on Information Theory 54 (2008).
* Y. Chen and Z. Zhang, *Explicit folded Reed–Solomon and multiplicity codes achieve relaxed
  generalized Singleton bounds*, STOC 2025, Definition 1.2 (arXiv:2408.15925).
-/

@[expose] public section

namespace Cslib.CodingTheory.FoldedReedSolomon

open Polynomial Module

variable {F : Type*} [Field F] {n s k : ℕ}

/-- The evaluation points of a folded Reed–Solomon code, ordered by block and then by
position: the point in position `j` of block `i` is `γ ^ j * α i`. -/
def foldedPoints (γ : Fˣ) (α : Fin n → Fˣ) (t : Fin (n * s)) : F :=
  let ij := (finProdFinEquiv : Fin n × Fin s ≃ Fin (n * s)).symm t
  ((γ ^ (ij.2 : ℕ) * α ij.1 : Fˣ) : F)

/-- Reindex a scalar word of length `n * s` as `n` consecutive blocks of length `s`.
The within-block index varies fastest. -/
def foldWord : (Fin (n * s) → F) ≃ₗ[F] (Fin n → Fin s → F) where
  toFun f i j := f (finProdFinEquiv (i, j))
  invFun w t := w ((finProdFinEquiv : Fin n × Fin s ≃ Fin (n * s)).symm t).1
    ((finProdFinEquiv : Fin n × Fin s ≃ Fin (n * s)).symm t).2
  left_inv f := by
    funext t
    change f (finProdFinEquiv ((finProdFinEquiv : Fin n × Fin s ≃ Fin (n * s)).symm t)) = f t
    rw [Equiv.apply_symm_apply]
  right_inv w := by
    funext i j
    change w ((finProdFinEquiv : Fin n × Fin s ≃ Fin (n * s)).symm
      (finProdFinEquiv (i, j))).1 ((finProdFinEquiv : Fin n × Fin s ≃ Fin (n * s)).symm
      (finProdFinEquiv (i, j))).2 = w i j
    simp only [Equiv.symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The folded Reed–Solomon encoding of a polynomial evaluates it on the multiplicative
orbit of each block start, and groups the evaluations into blocks of length `s`. -/
noncomputable def foldedEncode (γ : Fˣ) (α : Fin n → Fˣ) (p : F[X]) : Fin n → Fin s → F :=
  foldWord (ReedSolomon.encode (foldedPoints γ α) p)

/-- The entry `j` of block `i` in the folded encoding of `p` is its evaluation at `γ ^ j * α i`. -/
theorem foldedEncode_apply (γ : Fˣ) (α : Fin n → Fˣ) (p : F[X]) (i : Fin n) (j : Fin s) :
    foldedEncode γ α p i j = p.eval ((γ ^ (j : ℕ) * α i : Fˣ) : F) := by
  change p.eval (foldedPoints γ α (finProdFinEquiv (i, j))) = _
  simp only [foldedPoints, Equiv.symm_apply_apply]

/-- The folded Reed–Solomon code of starts `α`, multiplier `γ` and degree bound `k` consists
of the folded evaluations of polynomials of degree less than `k`. A codeword has `n` blocks of
`s` field elements, and the code is a linear subspace over `F`. -/
noncomputable def foldedLinearCode (γ : Fˣ) (α : Fin n → Fˣ) (s k : ℕ) :
    Submodule F (Fin n → Fin s → F) :=
  (ReedSolomon.code (foldedPoints γ α) k).map foldWord.toLinearMap

/-- Membership in a folded Reed–Solomon code is exactly representability as a folded evaluation
of a polynomial of degree less than `k`. -/
theorem mem_foldedLinearCode {γ : Fˣ} {α : Fin n → Fˣ} {w : Fin n → Fin s → F} :
    w ∈ foldedLinearCode γ α s k ↔ ∃ p : F[X], p.degree < k ∧ foldedEncode γ α p = w := by
  rw [foldedLinearCode, Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨p, hp, rfl⟩ := ReedSolomon.mem_code.mp hv
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ReedSolomon.encode_mem_code _ hp, rfl⟩

/-- Distinct folded evaluation points give dimension `k` for `k ≤ n * s`, since folding
reindexes the ordinary Reed–Solomon code by a linear equivalence. -/
theorem finrank_foldedLinearCode {γ : Fˣ} {α : Fin n → Fˣ}
    (hα : Function.Injective (foldedPoints (s := s) γ α)) (hk : k ≤ n * s) :
    finrank F (foldedLinearCode γ α s k) = k := by
  rw [foldedLinearCode, LinearEquiv.finrank_map_eq]
  exact ReedSolomon.finrank_code hα hk

/-- The dimension of a folded Reed–Solomon code divided by the scalar block length is
`k / (n * s)` when the evaluation points are distinct and `k ≤ n * s`. For positive scalar
length this is the rate; at zero length both ratios are zero by rational division. -/
theorem foldedRate_eq {γ : Fˣ} {α : Fin n → Fˣ}
    (hα : Function.Injective (foldedPoints (s := s) γ α)) (hk : k ≤ n * s) :
    (finrank F (foldedLinearCode γ α s k) : ℚ) / (n * s : ℕ) = (k : ℚ) / (n * s : ℕ) := by
  rw [finrank_foldedLinearCode hα hk]

/-- The geometric block starts `α i = γ ^ (s * i)` give distinct folded evaluation points
provided there are at most `orderOf γ` scalar positions. In particular, a primitive multiplier
in a finite field permits the usual `n * s ≤ q - 1` choice. -/
theorem foldedPoints_geometric_injective (γ : Fˣ) (h : n * s ≤ orderOf γ) :
    Function.Injective (foldedPoints (s := s) γ (fun i : Fin n => γ ^ (s * (i : ℕ)))) := by
  have atIndex (t : Fin (n * s)) :
      foldedPoints γ (fun i : Fin n => γ ^ (s * (i : ℕ))) t = ((γ ^ (t : ℕ) : Fˣ) : F) := by
    let ij := (finProdFinEquiv : Fin n × Fin s ≃ Fin (n * s)).symm t
    have ht : (t : ℕ) = (ij.2 : ℕ) + s * (ij.1 : ℕ) :=
      congrArg Fin.val ((finProdFinEquiv : Fin n × Fin s ≃ Fin (n * s)).apply_symm_apply t).symm
    change ((γ ^ (ij.2 : ℕ) * γ ^ (s * (ij.1 : ℕ)) : Fˣ) : F) = _
    rw [← pow_add, ← ht]
  intro t u htu
  rw [atIndex, atIndex] at htu
  apply Fin.ext
  exact (pow_injOn_Iio_orderOf (x := γ)) (lt_of_lt_of_le t.isLt h)
    (lt_of_lt_of_le u.isLt h) (Units.ext htu)

end Cslib.CodingTheory.FoldedReedSolomon
