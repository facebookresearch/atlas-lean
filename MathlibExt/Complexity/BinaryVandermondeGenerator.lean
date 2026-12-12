/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

namespace MathlibExt.Complexity.SmallBias

open Finset
open scoped BigOperators

open Matrix

/-- **A binary Vandermonde generator.** For $\ell>0$ and $1\le k\le2^\ell$, there exists a
binary matrix with $2^\ell$ columns and $(k-1)\ell+1$ rows in which no nonempty collection of
at most $k$ columns has zero sum. The parameter $r=k-1$ ranges from zero to $2^\ell-1$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §6.3, Theorem 6.32, p. 154. -/
theorem exists_binary_column_generator (l : ℕ) (hl : 0 < l) (r : Fin (2 ^ l)) :
    ∃ H : Matrix (Fin (r.val * l + 1)) (Fin (2 ^ l)) (ZMod 2),
      ∀ S : Finset (Fin (2 ^ l)), S.Nonempty → S.card ≤ r.val + 1 → (∑ j ∈ S, H.col j) ≠ 0 := by
  classical
  let K := GaloisField 2 l
  let _ := Fintype.ofFinite K
  let pts : Fin (2^l) ≃ K := (Fintype.equivFinOfCardEq
    (show Fintype.card K = 2 ^ l by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 l hl.ne')).symm
  let B := Module.finBasisOfFinrankEq (ZMod 2) K (GaloisField.finrank 2 hl.ne')
  let co := B.equivFun
  let R := Option (Fin r.val × Fin l)
  let idx : R ≃ Fin (r.val*l+1) := Fintype.equivFinOfCardEq (by simp [R, Fintype.card_prod])
  let row : R → Fin (2^l) → ZMod 2 := fun i j => match i with
    | none => 1
    | some (e, b) => co (pts j ^ (e.val+1)) b
  let H : Matrix (Fin (r.val*l+1)) (Fin (2^l)) (ZMod 2) := fun i j => row (idx.symm i) j
  refine ⟨H, fun S hn hk zero => ?_⟩
  have van (i : R) : ∑ j ∈ S, row i j = 0 := by
    have := congrFun zero (idx i)
    rw [Finset.sum_apply] at this
    change (∑ j ∈ S, row (idx.symm (idx i)) j) = 0 at this
    simpa using this
  have moment (d : ℕ) (hd : d ≤ r.val) : (∑ j ∈ S, pts j ^ d) = 0 := by
    cases d with
    | zero =>
      have z : (∑ _j ∈ S, (1 : ZMod 2)) = 0 := van none
      simpa only [map_sum, map_one, map_zero, pow_zero] using congrArg (algebraMap (ZMod 2) K) z
    | succ d =>
      apply co.injective
      ext b
      have := van (some (⟨d, by omega⟩, b))
      simpa [co, map_sum, row, Finset.sum_apply] using this
  let e := (S.equivFinOfCardEq (rfl : S.card = S.card)).symm
  let x (j : Fin S.card) := pts (e j).val
  have inj : Function.Injective x := pts.injective.comp (Subtype.val_injective.comp e.injective)
  have z := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := fun _ => (1 : K)) inj
    (fun i => by
      simp only [one_mul]
      calc (∑ j : Fin S.card, x j ^ i.val) = ∑ j : S, pts j.val ^ i.val :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = ∑ j ∈ S, pts j ^ i.val := sum_coe_sort S (fun j => pts j ^ i.val)
        _ = 0 := moment _ (by have := i.isLt; omega))
  exact one_ne_zero (congrFun z ⟨0, card_pos.mpr hn⟩)

end MathlibExt.Complexity.SmallBias
