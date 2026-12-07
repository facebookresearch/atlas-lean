/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorPower.ShuffleCuts
import Mathlib.Tactic

/-!
# The original signed shuffle in bidegree (1,1)

The canonical signed shuffle has the two actual block permutations: identity
and transposition. Its value is the ordered word minus the reversed word,
over every commutative ground ring.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped TensorProduct BigOperators

namespace TensorPower

private def forwardShuffle : AlgebraicTopology.EilenbergZilber.Shuffle 1 1 where
  perm := Equiv.refl _
  isShuffle := by
    constructor <;> intro i j h <;> fin_cases i <;> fin_cases j <;> simp at h

private def reverseShuffle : AlgebraicTopology.EilenbergZilber.Shuffle 1 1 where
  perm := Equiv.swap 0 1
  isShuffle := by
    constructor <;> intro i j h <;> fin_cases i <;> fin_cases j <;> simp at h

private theorem shuffle_cases (s : AlgebraicTopology.EilenbergZilber.Shuffle 1 1) :
    s = forwardShuffle ∨ s = reverseShuffle := by
  have hinj := s.perm.injective
  by_cases h0 : s.perm 0 = 0
  · left
    apply AlgebraicTopology.EilenbergZilber.Shuffle.ext
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h0
    · have h1 : s.perm 1 ≠ 0 := by
        intro h
        have he : (1 : Fin 2) = 0 := hinj (h.trans h0.symm)
        exact (by decide : (1 : Fin 2) ≠ 0) he
      have hval : (s.perm 1).val = 1 := by
        have hb := (s.perm 1).isLt
        have hn : (s.perm 1).val ≠ 0 := by intro h; exact h1 (Fin.ext h)
        omega
      exact Fin.ext hval
  · right
    have h01 : s.perm 0 = 1 := by
      apply Fin.ext
      have hb := (s.perm 0).isLt
      have hn : (s.perm 0).val ≠ 0 := by intro h; exact h0 (Fin.ext h)
      omega
    have h10 : s.perm 1 = 0 := by
      have hn : s.perm 1 ≠ 1 := by
        intro h
        have he : (1 : Fin 2) = 0 := hinj (h.trans h01.symm)
        exact (by decide : (1 : Fin 2) ≠ 0) he
      apply Fin.ext
      have hb := (s.perm 1).isLt
      have hnv : (s.perm 1).val ≠ 1 := by intro h; exact hn (Fin.ext h)
      omega
    apply AlgebraicTopology.EilenbergZilber.Shuffle.ext
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa [reverseShuffle] using h01
    · simpa [reverseShuffle] using h10

/-- The actual canonical (1,1) signed shuffle is the ordered word minus
the reversed word, with its original integer permutation signs. -/
theorem signedShuffleProduct_one_one_tprod
    {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V] (a b : V) :
    signedShuffleProduct (k := k) (V := V) 1 1
      (PiTensorProduct.tprod k (fun _ : Fin 1 => a) ⊗ₜ[k]
        PiTensorProduct.tprod k (fun _ : Fin 1 => b)) =
      PiTensorProduct.tprod k (Fin.cons a (fun _ : Fin 1 => b)) -
        PiTensorProduct.tprod k (Fin.cons b (fun _ : Fin 1 => a)) := by
  classical
  have hu : (Finset.univ : Finset (AlgebraicTopology.EilenbergZilber.Shuffle 1 1)) =
      {forwardShuffle, reverseShuffle} := by
    ext s
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    exact shuffle_cases s
  have hne : forwardShuffle ≠ reverseShuffle := by
    intro h
    have e := congrArg (fun s : AlgebraicTopology.EilenbergZilber.Shuffle 1 1 => s.perm 0) h
    norm_num [forwardShuffle, reverseShuffle] at e
  rw [signedShuffleProduct_tprod, hu]
  simp only [Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
  have hf : (fun i : Fin 2 => Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)
      (forwardShuffle.perm.symm i)) = Fin.cons a (fun _ : Fin 1 => b) := by
    funext i
    fin_cases i <;> rfl
  have hr : (fun i : Fin 2 => Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)
      (reverseShuffle.perm.symm i)) = Fin.cons b (fun _ : Fin 1 => a) := by
    funext i
    fin_cases i <;> rfl
  rw [hf, hr]
  norm_num [AlgebraicTopology.EilenbergZilber.shuffleSignZ,
    forwardShuffle, reverseShuffle, sub_eq_add_neg]

end TensorPower
