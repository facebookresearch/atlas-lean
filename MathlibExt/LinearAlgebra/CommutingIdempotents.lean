/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Kernels of products of complementary commuting idempotents

Let `q i` (for `i` in a list `l`) be pairwise commuting idempotent endomorphisms of a
module over a ring. The kernel of the product of the endomorphisms `1 - q i` is the sum
of the ranges of the `q i`. For two commuting idempotents this says
`ker ((1 - α) * (1 - β)) = range α ⊔ range β`.

This is the inclusion-exclusion step in Carlton's proof of the Atkin-Lehner main lemma:
a form all of whose `q`-coefficients prime to `N` vanish is killed by the product of
the operators `1 - π_p` over the primes `p ∣ N`, and so lies in the sum of the ranges
of the averaging projections `π_p`.

## Main statement

* `LinearMap.ker_list_prod_one_sub_eq_iSup_range_of_isIdempotentElem_of_commute`: for
  pairwise commuting idempotents `q i`,
  `ker (l.map fun i => 1 - q i).prod = ⨆ i ∈ l, range (q i)`.

## References

* D. Carlton, *On a Result of Atkin and Lehner*, arXiv:math/9903131, proof of Theorem 1.
* M. Corato Zanarella, *Atkin-Lehner theory* (2018), Lemma 4.3.
-/

@[expose] public section

namespace LinearMap

variable {R V ι : Type*} [Ring R] [AddCommGroup V] [Module R V]

-- If `q` is idempotent and commutes with `P`, then `ker ((1 - q) * P)` is
-- `range q ⊔ ker P`.
theorem ker_one_sub_mul_eq_range_sup_ker_of_isIdempotentElem_of_commute {q P : Module.End R V}
    (hq : IsIdempotentElem q) (hqP : Commute q P) :
    ker ((1 - q) * P) = range q ⊔ ker P := by
  apply le_antisymm
  · intro x hx
    rw [mem_ker, mul_apply_eq_comp] at hx
    have hPx : P (x - q x) = 0 := by
      have hc : P (q x) = q (P x) := by
        rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, hqP.eq]
      rw [map_sub, hc]
      simpa [one_apply_eq_self, sub_apply] using hx
    have hx' : x = q x + (x - q x) := by rw [add_sub_cancel]
    rw [hx']
    exact Submodule.add_mem_sup (mem_range_self q x) (mem_ker.mpr hPx)
  · rw [sup_le_iff]
    constructor
    · rintro _ ⟨y, rfl⟩
      rw [mem_ker, mul_apply_eq_comp, ← mul_apply_eq_comp P q, ← hqP.eq,
        ← mul_apply_eq_comp, ← mul_assoc, sub_mul, one_mul, hq.eq, sub_self,
        zero_mul, LinearMap.zero_apply]
    · intro x hx
      rw [mem_ker] at hx ⊢
      rw [mul_apply_eq_comp, hx, map_zero]

-- For pairwise commuting idempotents `q i`, the kernel of the product of the
-- `1 - q i` is the sum of the ranges of the `q i`.
theorem ker_list_prod_one_sub_eq_iSup_range_of_isIdempotentElem_of_commute (l : List ι)
    (q : ι → Module.End R V)
    (hq : ∀ i ∈ l, IsIdempotentElem (q i))
    (hc : ∀ i ∈ l, ∀ j ∈ l, Commute (q i) (q j)) :
    ker (l.map fun i => 1 - q i).prod = ⨆ i ∈ l, range (q i) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.not_mem_nil, iSup_false, iSup_bot]
    exact ker_id
  | cons i t ih =>
    have ih' := ih (fun j hj => hq j (List.mem_cons_of_mem _ hj))
      (fun j hj k hk => hc j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk))
    have hqP : Commute (q i) (t.map fun j => 1 - q j).prod := by
      apply Commute.list_prod_right
      intro b hb
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      exact (Commute.one_right _).sub_right
        (hc i List.mem_cons_self j (List.mem_cons_of_mem _ hj))
    rw [List.map_cons, List.prod_cons,
      ker_one_sub_mul_eq_range_sup_ker_of_isIdempotentElem_of_commute (hq i List.mem_cons_self)
        hqP, ih']
    simp only [List.mem_cons, iSup_or]
    rw [iSup_sup_eq, iSup_iSup_eq_left]

end LinearMap
