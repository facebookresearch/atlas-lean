/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.MethodOfTypes
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset MathlibExt.InformationTheory.MethodOfTypes

/-- **Type-dependent reference outputs limit a code's average success.**
Encode one of $M>0$ equiprobable messages by a length-$n$ word over a finite nonempty alphabet.
Suppose a reference channel chooses its law on a finite output alphabet using only the word's
type (its letter counts). Under any randomized decoder, $M$ times average success is at most
the number of different types actually used by the encoder. In particular this is at most
$(n+1)^{\max\{k-1,0\}}$ for an input alphabet of size $k\ge1$. A fixed-composition code has only one
possible reference law, giving success at most $1/M$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §22.3, p. 429, bounds success by counting output laws for a particular
type-dependent product reference and gives the single-law case. This formalization proves the
bound in terms of the number of types actually used, for any type-dependent reference and
randomized decoder.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem type_class_reference_converse {A Y : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype Y] {m n : ℕ} (hm : 0 < m) (enc : Fin m → Fin n → A) (K : Sym A n → Y → ℝ)
    (hK : ∀ s y, 0 ≤ K s y) (kn : ∀ s, ∑ y, K s y = 1) (D : Y → Fin m → ℝ)
    (hD : ∀ y i, 0 ≤ D y i) (dn : ∀ y, ∑ i, D y i = 1) :
    let type := fun i => seqType (enc i)
    let T := univ.image type
    let success := (∑ i, ∑ y, K (type i) y*D y i)/m
    m*success ≤ (T.card:ℝ) ∧ T.card ≤ (n+1)^(Fintype.card A-1) := by
  classical
  intro type T success
  have contribution (s : Sym A n) :
      (∑ i ∈ univ.filter (fun i => type i=s), ∑ y, K s y*D y i) ≤ 1 := by
    rw [sum_comm,← kn s]; apply sum_le_sum; intro y _; rw [← mul_sum]
    calc _ ≤ K s y*∑ i, D y i := mul_le_mul_of_nonneg_left
           (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun i _ _ => hD y i)) (hK s y)
         _ = _ := by rw [dn,mul_one]
  have eq : ∑ i, ∑ y, K (type i) y*D y i =
      ∑ s ∈ T, ∑ i ∈ univ.filter (fun i => type i=s), ∑ y, K s y*D y i := by
    have rep := sum_fiberwise_of_maps_to (s := univ) (t := T) (g := type)
      (fun i hi => mem_image_of_mem type hi) (fun i => ∑ y, K (type i) y*D y i)
    rw [← rep]; apply sum_congr rfl; intro s _; apply sum_congr rfl; intro i hi
    rw [(mem_filter.mp hi).2]
  constructor
  · dsimp only [success]; rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne'),eq]
    simpa using sum_le_sum (s := T) (fun s _ => contribution s)
  · let a := Classical.arbitrary A
    let key := fun (s : Sym A n) (x : {i : A // i ≠ a}) =>
      (⟨(s : Multiset A).count (x : A),Nat.lt_succ_of_le (count_le s (x : A))⟩ : Fin (n+1))
    have inject : Function.Injective key := by
      intro s t h; have counts i (hi : i≠a) : (s : Multiset A).count i = (t : Multiset A).count i :=
        congrArg Fin.val (congrFun h ⟨i,hi⟩)
      apply Subtype.ext; apply Multiset.ext.mpr; intro i; by_cases e : i=a
      · subst i; have S := sum_count s; have U := sum_count t
        have same := sum_congr (s₁ := univ.erase a) rfl fun j hj => counts j (ne_of_mem_erase hj)
        have hs := sum_erase_add (s := univ) (fun i => (s : Multiset A).count i) (mem_univ a)
        have ht := sum_erase_add (s := univ) (fun i => (t : Multiset A).count i) (mem_univ a)
        exact Nat.add_left_cancel (same ▸ (hs.trans (S.trans (U.symm.trans ht.symm))))
      · exact counts i e
    refine (card_le_univ T).trans ((Fintype.card_le_of_injective key inject).trans_eq ?_)
    simp [Fintype.card_subtype_compl]

end InformationTheory
