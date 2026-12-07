/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FenceTilingSum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Fence tiling weight normalization

For weights in a commutative semiring, each fence in a legal tiling covers one half-cell of
weight $a$ and one of weight $b$. Multiplying the tiling weight by $ab$ per fence restores
the weight of the board tiled entirely with half-squares.

## References

* Nassima Belaggoun and Hacène Belbachir, *Combinatorial Identities for the Bi-Periodic Fibonacci
  Numbers Squared*, The Fibonacci Quarterly 62(2) (2024), 136–146, Section 2, for the tiling model.
-/

namespace MetaMathlibExt

open Finset

/-- **Restore the all-half-square weight.** For weights $a$ and $b$ in a commutative semiring
and a legal set $F$ of fence starts on an $n$-board, multiplying the tiling weight by
$(ab)^{|F|}$ gives the weight of the tiling with no fences. -/
public theorem fenceTilingWeight_mul_pow_card_eq_empty {R : Type*} [CommSemiring R] (a b : R)
    {n : ℕ} {F : Finset ℕ} (hF : F ∈ fenceTilings n) :
    fenceTilingWeight a b n F * (a * b) ^ F.card = fenceTilingWeight a b n ∅ := by
  simp only [fenceTilings, mem_filter, mem_powerset] at hF
  let w (k : ℕ) : R := if k / 2 % 2 = 0 then a else b
  have hsub : F ∪ F.image (· + 2) ⊆ range (2 * n) := by
    intro k hk
    rw [mem_range]
    rcases mem_union.mp hk with hk | hk
    · have := mem_range.mp (hF.1 hk)
      omega
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      have := mem_range.mp (hF.1 hj)
      omega
  have hdisj : Disjoint F (F.image (· + 2)) := by
    rw [disjoint_left]
    intro k hk h
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    exact hF.2 j hj hk
  have hprod : ∏ k ∈ F ∪ F.image (· + 2), w k = (a * b) ^ F.card := by
    rw [prod_union hdisj, prod_image (fun j _ k _ h => by omega), ← prod_mul_distrib]
    have hpair (k : ℕ) : w k * w (k + 2) = a * b := by
      dsimp [w]
      by_cases h : k / 2 % 2 = 0
      · rw [ite_eq_left h, ite_eq_right (by omega)]
      · rw [ite_eq_right h, ite_eq_left (by omega), mul_comm]
    simp only [hpair, prod_const]
  simpa only [fenceTilingWeight, image_empty, union_empty, sdiff_empty, hprod] using
    prod_sdiff (f := w) hsub

end MetaMathlibExt
