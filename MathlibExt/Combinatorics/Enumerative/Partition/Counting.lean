/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

/-
Modifications (c) 2026 Meta Platforms, Inc. and affiliates:
replace the source-specific partition-count alias with canonical cardinalities, narrow imports,
add importing-client tests, and prove the initial-repetitions counting identity.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Data.Finsupp.Multiset

/-!
# Counting integer partitions

This file gives a part-removal bijection and consequences for the number of integer partitions.
The part-removal proofs are adapted from `eth/proof/rates/ClauseBound/Part/Rec.lean` in
https://github.com/anthropics/formal-math/tree/16a5ce41304fcdaea4e0be7c132e1c361dc26da5.

It also proves Andrews’ identity for the number of partitions of $n$ with initial $k$-repetitions,
for $n \ge 0$ and $k \ge 1$. Split each multiplicity into a quotient and remainder modulo $k$.
Conjugating the quotient exchanges a gapless set of parts with distinct parts and leaves the
remainder unchanged. Glaisher’s theorem then supplies the count with parts not divisible by $2k$.

## References

* John Greene and James A. Sellers, *Extending Recent Parity Results of Nyirenda and
  Mugwangwavari for Partitions with Initial Repetitions*, INTEGERS 25 (2025), Article A32,
  Theorem 1 (p. 2). https://math.colgate.edu/~integers/z32/z32.pdf
* George E. Andrews, *Partitions with initial repetitions*, Acta Mathematica Sinica,
  English Series 25 (2009), no. 9, pp. 1437–1442.
* William J. Keith, *A bijection for partitions with initial repetitions*, The Ramanujan Journal
  27 (2012), pp. 163–167, §2.1 (the quotient-conjugation bijection).
  https://arxiv.org/abs/1010.2653
-/

@[expose] public section

namespace Nat.Partition

open Finset

/-- Removing `k` copies of the positive part `v` gives a bijection from partitions of `E`
containing at least `k` copies of `v` to partitions of `E - k * v`. -/
theorem card_count_ge {E v k : ℕ} (hv : 1 ≤ v) (hkv : k * v ≤ E) :
    Fintype.card {p : Partition E // k ≤ p.parts.count v} =
      Fintype.card (Partition (E - k * v)) := by
  classical
  have hsum : (Multiset.replicate k v).sum = k * v := by
    rw [Multiset.sum_replicate, smul_eq_mul]
  let e : {p : Partition E // k ≤ p.parts.count v} ≃ Partition (E - k * v) :=
    { toFun := fun p =>
        ⟨p.1.parts - Multiset.replicate k v,
          fun hi => p.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi),
          by
            have hle : Multiset.replicate k v ≤ p.1.parts :=
              Multiset.le_count_iff_replicate_le.mp p.2
            have hsum' := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
            rw [Multiset.sum_add, hsum, p.1.parts_sum] at hsum'
            omega⟩
      invFun := fun p =>
        ⟨⟨p.parts + Multiset.replicate k v,
            fun hi => by
              rcases Multiset.mem_add.mp hi with hi | hi
              · exact p.parts_pos hi
              · rw [Multiset.eq_of_mem_replicate hi]
                exact hv,
            by
              rw [Multiset.sum_add, hsum, p.parts_sum]
              omega⟩,
          by simp⟩
      left_inv := fun p => by
        apply Subtype.ext
        exact Partition.ext
          (Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp p.2))
      right_inv := fun p => Partition.ext Multiset.add_sub_cancel_right }
  exact Fintype.card_congr e

/-- The number of integer partitions is monotone in the integer being partitioned. -/
theorem card_monotone : Monotone fun E => Fintype.card (Partition E) := by
  intro E E' hEE'
  have hcount := card_count_ge (E := E') (v := 1) (k := E' - E) (by omega) (by omega)
  rw [show E' - (E' - E) * 1 = E by omega] at hcount
  change Fintype.card (Partition E) ≤ Fintype.card (Partition E')
  rw [← hcount]
  exact Fintype.card_subtype_le _

private theorem sum_count_mul_eq {E : ℕ} (p : Partition E) :
    ∑ v ∈ Icc 1 E, p.parts.count v * v = E := by
  have hsub : p.parts.toFinset ⊆ Icc 1 E := fun v hv =>
    mem_Icc.mpr ⟨p.parts_pos (Multiset.mem_toFinset.mp hv),
      p.le_of_mem_parts (Multiset.mem_toFinset.mp hv)⟩
  have hsum := Finset.sum_multiset_count_of_subset p.parts (Icc 1 E) hsub
  rw [p.parts_sum] at hsum
  simpa only [smul_eq_mul] using hsum.symm

private theorem card_filter_Icc_le_count {E : ℕ} (p : Partition E) {v : ℕ}
    (hv : v ∈ Icc 1 E) :
    ({k ∈ Icc 1 (E / v) | k ≤ p.parts.count v}).card = p.parts.count v := by
  have hle : p.parts.count v * v ≤ E :=
    (single_le_sum (f := fun w => p.parts.count w * w) (fun _ _ => Nat.zero_le _) hv).trans
      (sum_count_mul_eq p).le
  have hle' : p.parts.count v ≤ E / v :=
    (Nat.le_div_iff_mul_le (mem_Icc.mp hv).1).mpr hle
  have heq : {k ∈ Icc 1 (E / v) | k ≤ p.parts.count v} =
      Icc 1 (p.parts.count v) := by
    ext k
    simp only [mem_filter, mem_Icc]
    omega
  rw [heq, Nat.card_Icc, Nat.add_sub_cancel]

/-- A recurrence obtained by summing all parts of all partitions of `E`, first by partition
and then by part value and multiplicity threshold. -/
theorem mul_card_eq_sum (E : ℕ) :
    E * Fintype.card (Partition E) =
      ∑ v ∈ Icc 1 E, ∑ k ∈ Icc 1 (E / v),
        v * Fintype.card (Partition (E - k * v)) := by
  calc
    E * Fintype.card (Partition E) = ∑ _p : Partition E, E := by
      rw [sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ = ∑ p : Partition E, ∑ v ∈ Icc 1 E, ∑ k ∈ Icc 1 (E / v),
          if k ≤ p.parts.count v then v else 0 := by
      refine sum_congr rfl fun p _ => (sum_count_mul_eq p).symm.trans ?_
      refine sum_congr rfl fun v hv => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, card_filter_Icc_le_count p hv]
    _ = ∑ v ∈ Icc 1 E, ∑ k ∈ Icc 1 (E / v), ∑ p : Partition E,
          if k ≤ p.parts.count v then v else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_comm
    _ = ∑ v ∈ Icc 1 E, ∑ k ∈ Icc 1 (E / v),
          v * Fintype.card (Partition (E - k * v)) := by
      refine sum_congr rfl fun v hv => sum_congr rfl fun k hk => ?_
      have hv1 : 1 ≤ v := (mem_Icc.mp hv).1
      rw [← sum_filter, sum_const, smul_eq_mul,
        ← Fintype.card_subtype (fun p : Partition E => k ≤ p.parts.count v),
        card_count_ge hv1 ((Nat.le_div_iff_mul_le hv1).mp (mem_Icc.mp hk).2), mul_comm]

end Nat.Partition

namespace MetaMathlibExt

open Finset Nat.Partition

-- Length j + 1 occurs exactly when column j is strictly longer than column j + 1.
private theorem succ_mem_rowLens_iff (μ : YoungDiagram) (j : ℕ) :
    j + 1 ∈ μ.rowLens ↔ μ.colLen (j + 1) < μ.colLen j := by
  constructor
  · intro hj
    obtain ⟨i, hi, hij⟩ := List.mem_iff_getElem.mp hj
    rw [YoungDiagram.get_rowLens] at hij
    have ha : (i, j) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have hb : (i, j + 1) ∉ μ := fun h => by
      have := YoungDiagram.mem_iff_lt_rowLen.mp h
      omega
    have ha' := YoungDiagram.mem_iff_lt_colLen.mp ha
    have hb' : ¬ i < μ.colLen (j + 1) := fun h => hb (YoungDiagram.mem_iff_lt_colLen.mpr h)
    omega
  · intro hj
    let i := μ.colLen (j + 1)
    have hi : i < μ.rowLens.length := by
      rw [YoungDiagram.length_rowLens]
      exact hj.trans_le (μ.colLen_anti 0 j (Nat.zero_le _))
    have ha : (i, j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hj
    have hb : (i, j + 1) ∉ μ := fun h => (lt_irrefl i) (YoungDiagram.mem_iff_lt_colLen.mp h)
    have ha' := YoungDiagram.mem_iff_lt_rowLen.mp ha
    have hb' : ¬ j + 1 < μ.rowLen i := fun h => hb (YoungDiagram.mem_iff_lt_rowLen.mpr h)
    exact List.mem_iff_getElem.mpr ⟨i, hi, by rw [YoungDiagram.get_rowLens]; omega⟩

private theorem transpose_rowLens_nodup_iff (μ : YoungDiagram) :
    μ.transpose.rowLens.Nodup ↔ ∀ j, 0 < μ.colLen j → j + 1 ∈ μ.rowLens := by
  have hlen (j : ℕ) : j < μ.transpose.rowLens.length ↔ 0 < μ.colLen j := by
    rw [YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose,
      ← YoungDiagram.mem_iff_lt_rowLen (μ := μ) (i := 0), YoungDiagram.mem_iff_lt_colLen]
  simp only [succ_mem_rowLens_iff, List.nodup_iff_injective_getElem]
  constructor
  · intro hinj j hj
    by_contra! h
    have heq := (μ.colLen_anti j (j + 1) (by omega)).antisymm h
    have h₀ := (hlen j).mpr hj
    have h₁ := (hlen (j + 1)).mpr (heq ▸ hj)
    have hij : (⟨j, h₀⟩ : Fin μ.transpose.rowLens.length) = ⟨j + 1, h₁⟩ := by
      apply hinj
      simpa only [YoungDiagram.get_rowLens, YoungDiagram.rowLen_transpose] using heq.symm
    exact Nat.ne_of_lt (Nat.lt_succ_self j) (congrArg Fin.val hij)
  · intro h i j hij
    have heq : μ.colLen (i : ℕ) = μ.colLen (j : ℕ) := by
      simpa only [YoungDiagram.get_rowLens, YoungDiagram.rowLen_transpose] using hij
    have hlt (a b : Fin μ.transpose.rowLens.length) (hab : (a : ℕ) < b) :
        μ.colLen (b : ℕ) < μ.colLen (a : ℕ) :=
      (μ.colLen_anti _ _ hab).trans_lt (h a ((hlen a).mp a.isLt))
    apply Fin.ext
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with h₁ | h₁ | h₁
    · exact ((hlt i j h₁).ne heq.symm).elim
    · exact h₁
    · exact ((hlt j i h₁).ne heq).elim

private def Gapless {n : ℕ} (q : Nat.Partition n) : Prop :=
  ∀ j ∈ q.parts, ∀ i ∈ Ico 1 j, i ∈ q.parts

private theorem gapless_iff_conjugate_nodup {n : ℕ} (q : Nat.Partition n) :
    Gapless q ↔ q.conjugate.parts.Nodup := by
  let μ := YoungDiagram.ofPartition q
  have hm (j : ℕ) : j ∈ μ.rowLens ↔ j ∈ q.parts := by simp [μ]
  change Gapless q ↔ μ.transpose.rowLens.Nodup
  rw [transpose_rowLens_nodup_iff]
  constructor
  · intro h j hj
    have hc : (0, j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hj
    have hjr := YoungDiagram.mem_iff_lt_rowLen.mp hc
    have h₀ : 0 < μ.rowLens.length := by
      rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen (μ := μ) (j := 0)]
      exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have hr : μ.rowLen 0 ∈ q.parts := (hm _).mp (by
      simpa only [YoungDiagram.get_rowLens] using List.getElem_mem h₀)
    apply (hm _).mpr
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hjr) with hlt | heq
    · exact h _ hr _ (mem_Ico.mpr ⟨by omega, hlt⟩)
    · change j + 1 = μ.rowLen 0 at heq
      rwa [heq]
  · intro h j hj i hi
    obtain ⟨t, ht, hrow⟩ := List.mem_iff_getElem.mp ((hm _).mpr hj)
    rw [YoungDiagram.get_rowLens] at hrow
    have hc : (t, i - 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by
      have := (mem_Ico.mp hi).2
      omega)
    have hpos : 0 < μ.colLen (i - 1) := (Nat.zero_le t).trans_lt
      (YoungDiagram.mem_iff_lt_colLen.mp hc)
    simpa only [Nat.sub_add_cancel (mem_Ico.mp hi).1] using (hm _).mp (h (i - 1) hpos)

-- Record the multiplicities of the quotient and the remainder as partitions of their own weights.
private noncomputable def adjustParts {n : ℕ} (p : Nat.Partition n) (f : ℕ → ℕ) (hf : f 0 = 0) :
    Σ w, Nat.Partition w :=
  let s := (Finsupp.onFinset p.parts.toFinset (fun i => f (p.parts.count i)) (by
    intro i hi
    by_contra h
    exact hi (by rw [Multiset.count_eq_zero_of_notMem (by simpa using h), hf]))).toMultiset
  ⟨s.sum, Nat.Partition.ofMultiset s⟩

private theorem partition_count_zero {n : ℕ} (p : Nat.Partition n) : p.parts.count 0 = 0 :=
  Multiset.count_eq_zero_of_notMem fun h => (Nat.lt_irrefl 0) (p.parts_pos h)

private theorem adjustParts_count {n : ℕ} (p : Nat.Partition n) (f : ℕ → ℕ) (hf : f 0 = 0)
    (i : ℕ) : (adjustParts p f hf).2.parts.count i = f (p.parts.count i) := by
  by_cases hi : i = 0
  · subst i
    rw [partition_count_zero p, hf, partition_count_zero]
  · simp only [adjustParts, Nat.Partition.ofMultiset, count_ofSums_of_ne_zero _ hi,
      Finsupp.count_toMultiset, Finsupp.onFinset_apply]

@[ext] private structure SplitParts (n k : ℕ) where
  quotient : Σ w, Nat.Partition w
  remainder : Σ w, Nat.Partition w
  remainder_lt : ∀ i, remainder.2.parts.count i < k
  weight_eq : k * quotient.1 + remainder.1 = n

private def recombine {n k : ℕ} (s : SplitParts n k) : Nat.Partition n where
  parts := k • s.quotient.2.parts + s.remainder.2.parts
  parts_pos {i} hi := by
    have hp := Multiset.count_pos.mpr hi
    rw [Multiset.count_add, Multiset.count_nsmul] at hp
    by_contra h
    have hz : i = 0 := by omega
    subst i
    simp [partition_count_zero] at hp
  parts_sum := by
    simpa only [Multiset.sum_add, Multiset.sum_nsmul, smul_eq_mul,
      Nat.Partition.parts_sum] using s.weight_eq

private theorem recombine_div {n k : ℕ} (hk : 0 < k) (s : SplitParts n k) (i : ℕ) :
    (recombine s).parts.count i / k = s.quotient.2.parts.count i := by
  simp [recombine, Multiset.count_nsmul, Nat.mul_add_div hk, Nat.div_eq_of_lt (s.remainder_lt i)]

private theorem recombine_mod {n k : ℕ} (s : SplitParts n k) (i : ℕ) :
    (recombine s).parts.count i % k = s.remainder.2.parts.count i := by
  simp [recombine, Multiset.count_nsmul, Nat.mod_eq_of_lt (s.remainder_lt i)]

private theorem sigma_parts_injective :
    Function.Injective (fun p : Σ w, Nat.Partition w => p.2.parts) := by
  rintro ⟨m, p⟩ ⟨n, q⟩ h
  have hm : m = n := p.parts_sum.symm.trans ((congrArg Multiset.sum h).trans q.parts_sum)
  subst n
  exact congrArg (Sigma.mk m) (Nat.Partition.ext h)

private theorem recombine_bijective {n k : ℕ} (hk : 0 < k) :
    Function.Bijective (recombine : SplitParts n k → Nat.Partition n) := by
  constructor
  · intro s t h
    apply SplitParts.ext <;> apply sigma_parts_injective <;> apply Multiset.ext.mpr <;> intro i
    · simpa only [recombine_div hk] using
        congrArg (fun p : Nat.Partition n => p.parts.count i / k) h
    · simpa only [recombine_mod] using
        congrArg (fun p : Nat.Partition n => p.parts.count i % k) h
  · intro p
    let q := adjustParts p (· / k) (Nat.zero_div k)
    let r := adjustParts p (· % k) (Nat.zero_mod k)
    have hr (i : ℕ) : r.2.parts.count i < k := by
      simpa only [r, adjustParts_count] using Nat.mod_lt (p.parts.count i) hk
    have hparts : k • q.2.parts + r.2.parts = p.parts := by
      apply Multiset.ext.mpr
      intro i
      simpa only [Multiset.count_add, Multiset.count_nsmul, q, r, adjustParts_count] using
        Nat.div_add_mod (p.parts.count i) k
    have hw : k * q.1 + r.1 = n := by
      simpa only [Multiset.sum_add, Multiset.sum_nsmul, smul_eq_mul, Nat.Partition.parts_sum] using
        congrArg Multiset.sum hparts
    exact ⟨⟨q, r, hr, hw⟩, Nat.Partition.ext hparts⟩

private def conjugateQuotient {n k : ℕ} (s : SplitParts n k) : SplitParts n k :=
  { s with quotient := ⟨s.quotient.1, s.quotient.2.conjugate⟩ }

private theorem conjugateQuotient_involutive {n k : ℕ} :
    Function.Involutive (conjugateQuotient : SplitParts n k → SplitParts n k) := by
  intro s
  exact SplitParts.ext (congrArg (Sigma.mk s.quotient.1) (conjugate_conjugate s.quotient.2)) rfl

private def InitialRepeats {n : ℕ} (k : ℕ) (p : Nat.Partition n) : Prop :=
  ∀ j ∈ p.parts, k ≤ p.parts.count j → ∀ i ∈ Ico 1 j, k ≤ p.parts.count i

private def BoundedCounts {n : ℕ} (k : ℕ) (p : Nat.Partition n) : Prop :=
  ∀ a ∈ p.parts, p.parts.count a ≤ 2 * k - 1

private instance {n k : ℕ} (p : Nat.Partition n) : Decidable (InitialRepeats k p) := by
  unfold InitialRepeats
  infer_instance

private instance {n k : ℕ} (p : Nat.Partition n) : Decidable (BoundedCounts k p) := by
  unfold BoundedCounts
  infer_instance

private theorem initialRepeats_recombine_iff {n k : ℕ} (hk : 0 < k) (s : SplitParts n k) :
    InitialRepeats k (recombine s) ↔ Gapless s.quotient.2 := by
  have hcount (i : ℕ) : i ∈ s.quotient.2.parts ↔ k ≤ (recombine s).parts.count i := by
    rw [← Multiset.count_pos, ← recombine_div hk]
    change 1 ≤ (recombine s).parts.count i / k ↔ _
    rw [Nat.le_div_iff_mul_le hk, one_mul]
  constructor
  · intro h j hj i hi
    have hj' := (hcount j).mp hj
    exact (hcount i).mpr (h j (Multiset.count_pos.mp (hk.trans_le hj')) hj' i hi)
  · intro h j _ hj i hi
    exact (hcount i).mp (h j ((hcount j).mpr hj) i hi)

private theorem boundedCounts_recombine_iff {n k : ℕ} (hk : 0 < k) (s : SplitParts n k) :
    BoundedCounts k (recombine s) ↔ s.quotient.2.parts.Nodup := by
  have hcount (i : ℕ) : s.quotient.2.parts.count i ≤ 1 ↔
      (recombine s).parts.count i ≤ 2 * k - 1 := by
    rw [← recombine_div hk, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hk]
    omega
  rw [Multiset.nodup_iff_count_le_one]
  constructor
  · intro h i
    apply (hcount i).mpr
    by_cases hi : i ∈ (recombine s).parts
    · exact h i hi
    · simp [Multiset.count_eq_zero_of_notMem hi]
  · intro h i _
    exact (hcount i).mp (h i)

private theorem card_initialRepeats_eq_card_boundedCounts (n k : ℕ) (hk : 0 < k) :
    Fintype.card {p : Nat.Partition n // InitialRepeats k p} =
      Fintype.card {p : Nat.Partition n // BoundedCounts k p} := by
  classical
  let e := Equiv.ofBijective _ (recombine_bijective (n := n) hk)
  let c := (conjugateQuotient_involutive (n := n) (k := k)).toPerm
  let f := e.symm.trans (c.trans e)
  apply Fintype.card_congr (f.subtypeEquiv ?_)
  intro p
  let s := e.symm p
  have hp : recombine s = p := e.apply_symm_apply p
  have hf : f p = recombine (conjugateQuotient s) := rfl
  rw [hf, ← hp, initialRepeats_recombine_iff hk, boundedCounts_recombine_iff hk]
  exact gapless_iff_conjugate_nodup _

/-- **Andrews' theorem on partitions with initial repetitions.** Let $k \ge 1$ and $n \ge 0$ be
integers. Say that a partition has initial $k$-repetitions if, whenever a part $j$ appears at
least $k$ times, every integer $i$ with $1 \le i < j$ appears at least $k$ times. Then the number
of partitions of $n$ with initial $k$-repetitions equals the number of partitions of $n$ into parts
not divisible by $2k$, and this number equals the number of partitions of $n$ in which no part
appears more than $2k - 1$ times.

Source: John Greene and James A. Sellers, *Extending Recent Parity Results of Nyirenda and
Mugwangwavari for Partitions with Initial Repetitions*, INTEGERS 25 (2025), Article A32,
Theorem 1 (`integers-2025-A32-thm-1`), quoting Andrews. -/
public theorem card_initialRepetitions_eq_card_not_dvd_eq_card_count_le (n k : ℕ)
    (hk : 1 ≤ k) :
    ((Finset.univ : Finset (Nat.Partition n)).filter fun p =>
        ∀ j ∈ p.parts, k ≤ p.parts.count j → ∀ i ∈ Finset.Ico 1 j, k ≤ p.parts.count i).card =
      ((Finset.univ : Finset (Nat.Partition n)).filter fun p =>
        ∀ a ∈ p.parts, ¬ 2 * k ∣ a).card ∧
    ((Finset.univ : Finset (Nat.Partition n)).filter fun p =>
        ∀ a ∈ p.parts, ¬ 2 * k ∣ a).card =
      ((Finset.univ : Finset (Nat.Partition n)).filter fun p =>
        ∀ a ∈ p.parts, p.parts.count a ≤ 2 * k - 1).card := by
  have hlt : countRestricted n (2 * k) = (univ.filter (BoundedCounts (n := n) k)) := by
    ext p
    simp only [countRestricted, mem_filter, mem_univ, true_and, BoundedCounts]
    constructor <;> intro h a ha <;> have := h a ha <;> omega
  have h₂ := card_restricted_eq_card_countRestricted n (m := 2 * k) (by omega)
  rw [hlt] at h₂
  have h₁ := card_initialRepeats_eq_card_boundedCounts n k hk
  simp only [Fintype.card_subtype] at h₁
  exact ⟨h₁.trans h₂.symm, h₂⟩

end MetaMathlibExt
