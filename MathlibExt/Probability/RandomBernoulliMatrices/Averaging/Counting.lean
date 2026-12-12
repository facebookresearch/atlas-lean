/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Slice
import Mathlib.Data.Fintype.BigOperators

/-!
# Sequential counting over product sets

The uniform measure on `Fintype.piFinset A` replaces independent uniform random variables in
Section 4 of the paper. `card_filter_forall_le` is the counting form of "if, given any prefix,
each event `E i` has conditional probability at most `q`, then all of them hold with
probability at most `q ^ |I|`"; `card_filter_many_le` is the binomial-tail corollary, and
`card_filter_append` splits a product set at a coordinate.

## References

* K. Tikhomirov, *Singularity of random Bernoulli matrices*, Ann. of Math. 191 (2020),
  arXiv:1812.09016.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomBernoulliMatrices

open Finset

variable {n : ℕ}

/-- `E` depends only on the coordinates `j ≤ i`. -/
def DependsOnPrefix (i : ℕ) (E : (Fin n → ℤ) → Prop) : Prop :=
  ∀ x y : Fin n → ℤ, (∀ j : Fin n, (j : ℕ) ≤ i → x j = y j) → (E x ↔ E y)

open Classical in
/-- Double counting at one coordinate: if `S ⊆ Fintype.piFinset A` is stable under changing
coordinate `m` within `A m`, and for every `x` at most a `q`-fraction of the values `a ∈ A m`
make `P (Function.update x m a)` hold, then at most a `q`-fraction of `S` satisfies `P`. -/
theorem card_filter_le_of_update_mem (A : Fin n → Finset ℤ) (S : Finset (Fin n → ℤ))
    (hS : S ⊆ Fintype.piFinset A) (m : Fin n)
    (hinv : ∀ x ∈ S, ∀ a ∈ A m, Function.update x m a ∈ S)
    (P : (Fin n → ℤ) → Prop) {q : ℝ}
    (h : ∀ x ∈ Fintype.piFinset A, (#{a ∈ A m | P (Function.update x m a)} : ℝ) ≤ q * #(A m)) :
    (#{x ∈ S | P x} : ℝ) ≤ q * #S := by
  have key : #{xa ∈ S ×ˢ A m | P (Function.update xa.1 m xa.2)} = #({x ∈ S | P x} ×ˢ A m) := by
    refine card_nbij' (fun xa => (Function.update xa.1 m xa.2, xa.1 m))
      (fun yb => (Function.update yb.1 m yb.2, yb.1 m)) ?_ ?_ ?_ ?_
    · rintro ⟨x, a⟩ hx
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq, coe_product, Set.mem_prod,
        mem_coe] at hx ⊢
      exact ⟨⟨hinv x hx.1.1 a hx.1.2, hx.2⟩, Fintype.mem_piFinset.1 (hS hx.1.1) m⟩
    · rintro ⟨y, b⟩ hy
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq, coe_product, Set.mem_prod,
        mem_coe] at hy ⊢
      refine ⟨⟨hinv y hy.1.1 b hy.2, Fintype.mem_piFinset.1 (hS hy.1.1) m⟩, ?_⟩
      simpa [Function.update_idem, Function.update_eq_self] using hy.1.2
    · rintro ⟨x, a⟩ _
      simp [Function.update_idem, Function.update_eq_self]
    · rintro ⟨y, b⟩ _
      simp [Function.update_idem, Function.update_eq_self]
  have hsum : (#{xa ∈ S ×ˢ A m | P (Function.update xa.1 m xa.2)} : ℝ) =
      ∑ x ∈ S, (#{a ∈ A m | P (Function.update x m a)} : ℝ) := by
    have hN : #{xa ∈ S ×ˢ A m | P (Function.update xa.1 m xa.2)} =
        ∑ x ∈ S, #{a ∈ A m | P (Function.update x m a)} := by
      rw [card_filter, sum_product]
      exact sum_congr rfl fun x _ => (card_filter _ _).symm
    rw [hN]
    push_cast
    rfl
  have hle : (#{x ∈ S | P x} : ℝ) * #(A m) ≤ q * #S * #(A m) := by
    have : (#{x ∈ S | P x} : ℝ) * #(A m) =
        ∑ x ∈ S, (#{a ∈ A m | P (Function.update x m a)} : ℝ) := by
      rw [← hsum, key, card_product]; push_cast; ring
    rw [this]
    calc ∑ x ∈ S, (#{a ∈ A m | P (Function.update x m a)} : ℝ)
        ≤ ∑ _x ∈ S, q * #(A m) := sum_le_sum fun x hx => h x (hS hx)
      _ = q * #S * #(A m) := by rw [sum_const, nsmul_eq_mul]; ring
  rcases Nat.eq_zero_or_pos #(A m) with h0 | h0
  · have hempty : S = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have := Fintype.mem_piFinset.1 (hS hx) m
      rw [card_eq_zero] at h0
      simp [h0] at this
    simp [hempty]
  · exact le_of_mul_le_mul_right hle (by exact_mod_cast h0)

open Classical in
/-- **Sequential counting.** If each event `E i` depends only on the coordinates `j ≤ i` and,
whatever the other coordinates are, at most a `q`-fraction of the values of coordinate `i`
satisfy it, then at most `q ^ |I| · |Fintype.piFinset A|` points satisfy all events `E i`,
`i ∈ I`. -/
theorem card_filter_forall_le (A : Fin n → Finset ℤ) (E : Fin n → (Fin n → ℤ) → Prop)
    (hE : ∀ i : Fin n, DependsOnPrefix i (E i)) (I : Finset (Fin n)) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ i ∈ I, ∀ x ∈ Fintype.piFinset A,
      (#{a ∈ A i | E i (Function.update x i a)} : ℝ) ≤ q * #(A i)) :
    (#{x ∈ Fintype.piFinset A | ∀ i ∈ I, E i x} : ℝ) ≤
      q ^ I.card * #(Fintype.piFinset A) := by
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert m s hlt ih =>
    have hm : m ∉ s := fun hm => lt_irrefl _ (hlt m hm)
    have ih' := ih (fun i hi => h i (mem_insert_of_mem hi))
    set S := {x ∈ Fintype.piFinset A | ∀ i ∈ s, E i x} with hSdef
    have hS : S ⊆ Fintype.piFinset A := filter_subset _ _
    have hinv : ∀ x ∈ S, ∀ a ∈ A m, Function.update x m a ∈ S := by
      intro x hx a ha
      simp only [hSdef, mem_filter, Fintype.mem_piFinset] at hx ⊢
      refine ⟨fun j => ?_, fun i hi => ?_⟩
      · by_cases hj : j = m
        · subst hj; simpa using ha
        · rw [Function.update_of_ne hj]; exact hx.1 j
      · refine (hE i (Function.update x m a) x fun j hj => ?_).2 (hx.2 i hi)
        have hji : j ≠ m := by
          rintro rfl
          have := hlt i hi
          rw [Fin.lt_def] at this
          omega
        exact Function.update_of_ne hji _ _
    have hcount := card_filter_le_of_update_mem A S hS m hinv (E m) (h m (mem_insert_self _ _))
    have hfilt : {x ∈ Fintype.piFinset A | ∀ i ∈ insert m s, E i x} = {x ∈ S | E m x} := by
      ext x
      simp only [hSdef, mem_filter, forall_mem_insert]
      tauto
    rw [hfilt, card_insert_of_notMem hm, pow_succ]
    calc (#{x ∈ S | E m x} : ℝ) ≤ q * #S := hcount
      _ ≤ q * (q ^ s.card * #(Fintype.piFinset A)) := mul_le_mul_of_nonneg_left ih' hq
      _ = q ^ s.card * q * #(Fintype.piFinset A) := by ring

open Classical in
/-- **Binomial tail.** At most `C(|I|, r) q^r |A|` points satisfy at least `r` of the events. -/
theorem card_filter_many_le (A : Fin n → Finset ℤ) (E : Fin n → (Fin n → ℤ) → Prop)
    (hE : ∀ i : Fin n, DependsOnPrefix i (E i)) (I : Finset (Fin n)) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ i ∈ I, ∀ x ∈ Fintype.piFinset A,
      (#{a ∈ A i | E i (Function.update x i a)} : ℝ) ≤ q * #(A i)) (r : ℕ) :
    (#{x ∈ Fintype.piFinset A | r ≤ #{i ∈ I | E i x}} : ℝ) ≤
      (I.card.choose r : ℝ) * q ^ r * #(Fintype.piFinset A) := by
  have hsub : {x ∈ Fintype.piFinset A | r ≤ #{i ∈ I | E i x}} ⊆
      (I.powersetCard r).biUnion fun J => {x ∈ Fintype.piFinset A | ∀ i ∈ J, E i x} := by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨J, hJ, hcard⟩ := exists_subset_card_eq hx.2
    simp only [mem_biUnion, mem_powersetCard, mem_filter]
    exact ⟨J, ⟨hJ.trans (filter_subset _ _), hcard⟩, hx.1, fun i hi => (mem_filter.1 (hJ hi)).2⟩
  calc (#{x ∈ Fintype.piFinset A | r ≤ #{i ∈ I | E i x}} : ℝ)
      ≤ #((I.powersetCard r).biUnion fun J => {x ∈ Fintype.piFinset A | ∀ i ∈ J, E i x}) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ J ∈ I.powersetCard r, (#{x ∈ Fintype.piFinset A | ∀ i ∈ J, E i x} : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _J ∈ I.powersetCard r, q ^ r * #(Fintype.piFinset A) := by
        refine sum_le_sum fun J hJ => ?_
        obtain ⟨hJI, hJr⟩ := mem_powersetCard.1 hJ
        rw [← hJr]
        exact card_filter_forall_le A E hE J hq fun i hi => h i (hJI hi)
    _ = (I.card.choose r : ℝ) * q ^ r * #(Fintype.piFinset A) := by
        rw [sum_const, card_powersetCard, nsmul_eq_mul]; ring

open Classical in
/-- Splitting a product set into a prefix block and a suffix block. -/
theorem card_filter_append {a b : ℕ} (A : Fin (a + b) → Finset ℤ)
    (E : (Fin (a + b) → ℤ) → Prop) :
    #{x ∈ Fintype.piFinset A | E x} =
      ∑ y ∈ Fintype.piFinset (fun i => A (Fin.castAdd b i)),
        #{z ∈ Fintype.piFinset (fun j => A (Fin.natAdd a j)) | E (Fin.append y z)} := by
  have hbij : #{x ∈ Fintype.piFinset A | E x} =
      #{yz ∈ Fintype.piFinset (fun i => A (Fin.castAdd b i)) ×ˢ
        Fintype.piFinset (fun j => A (Fin.natAdd a j)) | E (Fin.append yz.1 yz.2)} := by
    refine card_nbij' (fun x => (fun i => x (Fin.castAdd b i), fun j => x (Fin.natAdd a j)))
      (fun yz => Fin.append yz.1 yz.2) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq, Fintype.mem_piFinset] at hx ⊢
      exact ⟨⟨fun i => hx.1 _, fun j => hx.1 _⟩, by rw [Fin.append_castAdd_natAdd]; exact hx.2⟩
    · rintro ⟨y, z⟩ hyz
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq, Fintype.mem_piFinset] at hyz ⊢
      refine ⟨fun i => ?_, hyz.2⟩
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simpa using hyz.1.1 i
      · simpa using hyz.1.2 j
    · intro x _
      simp [Fin.append_castAdd_natAdd]
    · rintro ⟨y, z⟩ _
      simp
  rw [hbij, card_filter, sum_product]
  exact sum_congr rfl fun y _ => (card_filter _ _).symm

end MathlibExt.Probability.RandomBernoulliMatrices
