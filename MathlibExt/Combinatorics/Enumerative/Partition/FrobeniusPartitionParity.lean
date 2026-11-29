/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import MathlibExt.Combinatorics.Enumerative.Partition.FrobeniusPartitions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic

/-!
# Odd-part counts for Frobenius partitions

For natural numbers `k` and `n`, the number of generalized Frobenius partitions of `n` with
at most `k` repetitions of any integer per row has the same parity as the number of partitions
of `n` into odd parts with at most `k` repetitions of each part. Swapping the rows pairs off
all arrays except those with identical rows, where each column `(i, i)` contributes `2i + 1`.

## References

* The row-swap argument and its finite-set lemmas are extracted from
  `FrobeniusPartitionsFourRepetitionsFrobeniusPartitionRepCountFourFourMulAddThreeModTwo`,
  where they were used in `frobeniusPartitionRepCount_four_four_mul_add_three_mod_two`.
-/

namespace MetaMathlibExt

@[expose] public section

private abbrev Pair (k N : ℕ) :=
  (Fin (N + 1) → Fin (k + 1)) × (Fin (N + 1) → Fin (k + 1))

private def frobSet (k N : ℕ) : Finset (Pair k N) :=
  Finset.univ.filter fun p =>
    ∑ i : Fin (N + 1), (p.1 i : ℕ) = ∑ i : Fin (N + 1), (p.2 i : ℕ) ∧
      ∑ i : Fin (N + 1), (p.1 i : ℕ) * ((i : ℕ) + 1) +
        ∑ i : Fin (N + 1), (p.2 i : ℕ) * (i : ℕ) = N

private lemma swap_mem {k N : ℕ} {p : Pair k N} (hp : p ∈ frobSet k N) :
    p.swap ∈ frobSet k N := by
  simp only [frobSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  obtain ⟨h1, h2⟩ := hp
  refine ⟨h1.symm, ?_⟩
  simp only [Prod.fst_swap, Prod.snd_swap, mul_add, mul_one, Finset.sum_add_distrib] at h2 ⊢
  omega

private lemma even_card_of_swap {α : Type*} (σ : α → α)
    (T : Finset α) (hmem : ∀ x ∈ T, σ x ∈ T) (hinv : ∀ x ∈ T, σ (σ x) = x)
    (hfree : ∀ x ∈ T, σ x ≠ x) : Even T.card := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  have h := Finset.sum_involution (s := T) (f := fun _ => (1 : ZMod 2))
    (fun x _ => σ x) (fun _ _ => by decide) (fun x hx _ => hfree x hx) hmem hinv
  simpa using h

private lemma diag_weight {k N : ℕ} (m : Fin (N + 1) → Fin (k + 1)) :
    ∑ i : Fin (N + 1), (m i : ℕ) * ((i : ℕ) + 1) +
        ∑ i : Fin (N + 1), (m i : ℕ) * (i : ℕ) =
      ∑ i : Fin (N + 1), (m i : ℕ) * (2 * (i : ℕ) + 1) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add]
  congr 1
  omega

private def diagSet (k N : ℕ) : Finset (Fin (N + 1) → Fin (k + 1)) :=
  Finset.univ.filter fun m =>
    ∑ i : Fin (N + 1), (m i : ℕ) * (2 * (i : ℕ) + 1) = N

private lemma card_filter_swap_eq_diag (k N : ℕ) :
    ((frobSet k N).filter (fun p => p.swap = p)).card = (diagSet k N).card := by
  have hset : (frobSet k N).filter (fun p => p.swap = p)
      = (diagSet k N).image (fun m => (m, m)) := by
    ext ⟨a, b⟩
    simp only [frobSet, diagSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, hwt⟩, hba, hab⟩
      refine ⟨b, ?_, hba, rfl⟩
      simpa only [hab, diag_weight] using hwt
    · rintro ⟨m, hWm, hma, hmb⟩
      subst a b
      exact ⟨⟨rfl, by rwa [diag_weight]⟩, rfl, rfl⟩
  rw [hset]
  exact Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h

/-- **Counting Frobenius partitions modulo two by odd parts.** For natural numbers `k` and `n`,
the number of generalized Frobenius partitions of `n` with at most `k` repetitions of any integer
in each row is congruent modulo two to the number of partitions of `n` into odd parts with at
most `k` repetitions of each part. Here `m i` is the multiplicity of the part `2i + 1`. -/
public theorem frobeniusPartitionRepCount_mod_two (k n : ℕ) :
    frobeniusPartitionRepCount k n ≡
      (Finset.univ.filter fun m : Fin (n + 1) → Fin (k + 1) =>
        ∑ i : Fin (n + 1), (m i : ℕ) * (2 * (i : ℕ) + 1) = n).card [MOD 2] := by
  change (frobSet k n).card % 2 = (diagSet k n).card % 2
  have hsplit := Finset.card_filter_add_card_filter_not (s := frobSet k n)
    (fun p => p.swap = p)
  have hfree : Even (((frobSet k n).filter (fun p => ¬ p.swap = p))).card := by
    apply even_card_of_swap Prod.swap
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨swap_mem hx.1, ?_⟩
      simpa only [Prod.swap_swap, ne_eq, eq_comm] using hx.2
    · intro x _
      exact Prod.swap_swap x
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
  rw [card_filter_swap_eq_diag] at hsplit
  obtain ⟨b, hb⟩ := hfree
  omega

end

end MetaMathlibExt
