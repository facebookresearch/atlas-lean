/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.CardEmbedding
import MathlibExt.Combinatorics.Finpartition.Card

/-!
# The Möbius number of the partition lattice

A coloring constant on the blocks of a partition factors uniquely through its set of blocks.
Summing over refinements with Möbius weights singles out injective colorings, giving a falling
factorial. Only the one-block partition contributes to the linear coefficient.

## Reference

R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed.,
[Example 3.10.4, pp. 318–319](https://math.mit.edu/~rstan/ec/ec1.pdf#page=318).
-/

@[expose] public section

open Finset Polynomial IncidenceAlgebra

namespace Finpartition

variable {α : Type*} [Fintype α] [DecidableEq α]

private abbrev Parts := Finpartition (univ : Finset α)

private def blockMap (P : Parts (α := α)) (a : α) : P.parts :=
  ⟨P.part a, P.part_mem.mpr (mem_univ a)⟩

open Classical in
private noncomputable abbrev colorPartition {k : ℕ} (f : α → Fin k) : Parts (α := α) :=
  ofSetoid (Setoid.ker f)

private lemma le_colorPartition {k : ℕ} (P : Parts (α := α)) (f : α → Fin k) :
    P ≤ colorPartition f ↔ Setoid.ker (blockMap P) ≤ Setoid.ker f := by
  classical
  constructor
  · intro h a b hab
    obtain ⟨B, hB, hsub⟩ := h (P.part_mem.mpr (mem_univ a))
    have he : P.part a = P.part b := congrArg Subtype.val hab
    apply (mem_part_ofSetoid_iff_rel (s := Setoid.ker f)).mp
    apply (colorPartition f).mem_part_iff_exists.mpr
    exact ⟨B, hB, hsub (he ▸ P.mem_part (mem_univ b)), hsub (P.mem_part (mem_univ a))⟩
  · intro h B hB
    obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hB
    refine ⟨(colorPartition f).part a, (colorPartition f).part_mem.mpr (mem_univ a), fun b hb => ?_⟩
    apply (mem_part_ofSetoid_iff_rel (s := Setoid.ker f)).mpr
    exact h (Subtype.ext ((P.part_eq_of_mem hB ha).trans (P.part_eq_of_mem hB hb).symm) :
      blockMap P a = blockMap P b)

open Classical in
private lemma card_compatible (P : Parts (α := α)) (k : ℕ) :
    (univ.filter fun f : α → Fin k => P ≤ colorPartition f).card = k ^ P.parts.card := by
  classical
  have hs : Function.Surjective (blockMap P) := by
    intro B
    obtain ⟨a, -, ha⟩ := P.part_surjOn B.property
    exact ⟨a, Subtype.ext ha⟩
  let e := (Equiv.subtypeEquivRight (le_colorPartition P (k := k))).trans <|
    ((Setoid.ker (blockMap P)).liftEquiv).trans <|
      (Setoid.quotientKerEquivOfSurjective (blockMap P) hs).arrowCongr (Equiv.refl (Fin k))
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe]

private lemma colorPartition_eq_bot_iff {k : ℕ} (f : α → Fin k) :
    colorPartition f = ⊥ ↔ Function.Injective f := by
  classical
  constructor
  · intro h a b hab
    have hb : b ∈ (colorPartition f).part a := mem_part_ofSetoid_iff_rel.mpr hab
    rw [h] at hb
    have hs : (⊥ : Parts (α := α)).part a = {a} :=
      part_eq_of_mem _ (mem_bot_iff.mpr ⟨a, mem_univ _, rfl⟩) (mem_singleton_self _)
    exact (mem_singleton.mp (hs ▸ hb)).symm
  · intro h
    apply le_antisymm _ bot_le
    intro B hB
    obtain ⟨a, ha⟩ := (colorPartition f).nonempty_of_mem_parts hB
    refine ⟨{a}, mem_bot_iff.mpr ⟨a, mem_univ _, rfl⟩, fun b hb => mem_singleton.mpr ?_⟩
    have hm := (colorPartition f).mem_part_iff_exists.mpr ⟨B, hB, hb, ha⟩
    exact (h (mem_part_ofSetoid_iff_rel.mp hm)).symm

attribute [local instance] Fintype.toLocallyFiniteOrder

open Classical in
private lemma weighted_count (n k : ℕ) :
    ∑ P : Finpartition (univ : Finset (Fin n)), mu ℤ ⊥ P * (k : ℤ) ^ P.parts.card =
      (k.descFactorial n : ℤ) := by
  classical
  let F := Fin n → Fin k
  have hsum (P : Finpartition (univ : Finset (Fin n))) :
      (k : ℤ) ^ P.parts.card = ∑ f : F, if P ≤ colorPartition f then (1 : ℤ) else 0 := by
    rw [sum_boole, card_compatible, Nat.cast_pow]
  simp_rw [hsum, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  have inner (f : F) : (∑ P : Finpartition (univ : Finset (Fin n)),
      if P ≤ colorPartition f then mu ℤ ⊥ P else 0) = if Function.Injective f then 1 else 0 := by
    rw [← sum_filter]
    have hi : (univ.filter fun P => P ≤ colorPartition f) = Icc ⊥ (colorPartition f) := by
      ext; simp
    rw [hi, sum_Icc_mu_right]
    simp only [eq_comm (a := ⊥), colorPartition_eq_bot_iff]
  simp_rw [inner]
  rw [sum_boole, ← Fintype.card_subtype,
    Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _), Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin]

open Classical in
/-- **Möbius-weighted enumeration by number of blocks.** For the lattice $\Pi_n$ of partitions of
$[n]$ ordered by refinement, $\sum_{\pi\in\Pi_n}\mu(\hat 0,\pi)X^{\#\pi}$ is the falling
factorial $X(X-1)\cdots(X-n+1)$, where $\#\pi$ is the number of blocks.

Source: Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed.,
[Example 3.10.4, equation (3.38), p. 319](https://math.mit.edu/~rstan/ec/ec1.pdf#page=319); see also
[Example 3.11.11, p. 330](https://math.mit.edu/~rstan/ec/ec1.pdf#page=330). -/
theorem sum_mu_bot_mul_X_pow_card_parts (n : ℕ) :
    ∑ P : Finpartition (univ : Finset (Fin n)), C (mu ℤ ⊥ P) * X ^ P.parts.card =
      descPochhammer ℤ n := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono
  rintro _ ⟨k, rfl⟩
  simpa only [Set.mem_ofPred_eq, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    descPochhammer_eval_eq_descFactorial] using weighted_count n k

open Classical in
/-- **Möbius number of the partition lattice.** For $n\ge 1$, in the lattice of set partitions of
$[n]$ ordered by refinement, the Möbius function from the discrete partition to the one-block
partition is $\mu(\hat 0,\hat 1)=(-1)^{n-1}(n-1)!$.

Source: Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed.,
[Example 3.10.4, equation (3.37), p. 319](https://math.mit.edu/~rstan/ec/ec1.pdf#page=319). -/
theorem mu_bot_top_univ (n : ℕ) (hn : 0 < n) :
    mu ℤ (⊥ : Finpartition (univ : Finset (Fin n))) ⊤ = (-1 : ℤ) ^ (n - 1) * (n - 1).factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hc := congrArg (fun p : ℤ[X] => p.coeff 1) (sum_mu_bot_mul_X_pow_card_parts (m + 1))
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, eq_comm (a := 1),
    ← eq_top_iff_card_parts_eq_one _ univ_nonempty, sum_ite_eq', mem_univ, ite_true] at hc
  rw [hc, descPochhammer_succ_left, coeff_X_mul, coeff_zero_eq_eval_zero, eval_comp, eval_sub,
    eval_X, eval_one, zero_sub, Nat.succ_sub_one]
  have h := ascPochhammer_eval_neg_eq_descPochhammer ℤ (-1) m
  rw [neg_neg, ascPochhammer_eval_one] at h
  rw [h, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

end Finpartition
