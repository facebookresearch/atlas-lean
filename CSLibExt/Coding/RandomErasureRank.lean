/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic

/-!
# Erasure decoding for a uniform random generator

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.7(1)–(2), pp. 129–130, asks for rank and
conditional codeword-failure bounds averaged over generators. Here a fixed-mask message decoder
is analyzed as well, distinguishing message ambiguity from distinct full codewords.
-/

namespace Cslib.CodingTheory.ErasureRank

open Finset Matrix
open scoped Matrix

variable {F : Type*} [Field F] {k n : ℕ}

/-- **Visible symbols.** Let $F$ be a field, $G$ a $k$-row, $n$-column matrix over $F$ and
$S$ a set of visible column indices. Restrict the row encoding $mG$ to the positions in $S$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.7(2), pp. 129–130 (fixed erasure pattern). -/
@[expose] public def observed (G : Matrix (Fin k) (Fin n) F) (S : Finset (Fin n)) :
    (Fin k → F) →ₗ[F] (S → F) := (G.submatrix id Subtype.val).vecMulLinear

variable [Fintype F] [DecidableEq F]

/-- **Unique-message decoder.** For a generator matrix $G$ over a finite field with decidable
equality, visible coordinates $S$ and received symbols $y$ on $S$, enumerate all $k$-symbol
messages agreeing with $y$. Return the sole match when one exists and `none` otherwise. This
recovers messages rather than codewords: distinct messages may encode to the same word when
$G$ is rank deficient.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.7(2), pp. 129–130 (unique agreement, formulated
for messages). -/
@[expose] public def decode (G : Matrix (Fin k) (Fin n) F) (S : Finset (Fin n))
    (y : S → F) : Option (Fin k → F) :=
  let A := univ.filter fun u ↦ observed G S u = y
  if A.card = 1 then some (∑ u ∈ A, u) else none

omit [Fintype F] [DecidableEq F] in
private lemma inj_iff {G : Matrix (Fin k) (Fin n) F} {S : Finset (Fin n)} :
    Function.Injective (observed G S) ↔ (G.submatrix id (Subtype.val : S → Fin n)).rank = k := by
  change Function.Injective (fun m ↦ m ᵥ* G.submatrix id (Subtype.val : S → Fin n)) ↔ _
  rw [vecMul_injective_iff, linearIndependent_iff_card_eq_finrank_span, rank_eq_finrank_span_row,
    Fintype.card_fin, Set.finrank, eq_comm]

/-- **The rank test for message recovery.** Over a finite field with decidable equality,
fix a $k$-by-$n$ matrix $G$, visible columns $S$ and any transmitted message $m$. On its
visible symbols the decoder returns $m$ if the restricted matrix has rank $k$, and fails
otherwise. In particular failure for fixed $G,S$ does not depend on $m$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.7(1)–(2), pp. 129–130, uses a decoder testing
uniqueness of the full codeword. Here recovery of a particular message is equivalent to full
row rank on the visible columns, including generators with repeated images. -/
public theorem decode_observed (G : Matrix (Fin k) (Fin n) F) (S : Finset (Fin n)) (m : Fin k → F) :
    decode G S (observed G S m) =
      if (G.submatrix id (Subtype.val : S → Fin n)).rank = k then some m else none := by
  classical
  let L := observed G S
  let A := univ.filter fun u ↦ L u = L m
  have hm : m ∈ A := mem_filter.mpr ⟨mem_univ _, rfl⟩
  by_cases h : Function.Injective L
  · have hA : A = {m} := by ext u; simp [A, h.eq_iff]
    rw [ite_eq_left (inj_iff.mp h)]
    change (if A.card = 1 then some (∑ u ∈ A, u) else none) = some m
    simp [hA]
  · have hA : A.card ≠ 1 := by
      intro h1
      obtain ⟨a, ha⟩ := card_eq_one.mp h1
      have ham : m = a := mem_singleton.mp (ha ▸ hm)
      apply h
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have hw : v + m ∈ A := mem_filter.mpr ⟨mem_univ _, by rw [map_add, hv, zero_add]⟩
      have he : v + m = m := (mem_singleton.mp (ha ▸ hw)).trans ham.symm
      simpa using he
    rw [ite_eq_right (mt inj_iff.mpr h)]
    change (if A.card = 1 then some (∑ u ∈ A, u) else none) = none
    rw [ite_eq_right hA]

private def matEval (S : Finset (Fin n)) (v : Fin k → F) :
    Matrix (Fin k) (Fin n) F →+ (S → F) where
  toFun G := observed G S v
  map_zero' := by funext j; exact congrFun (vecMul_zero v) (j : Fin n)
  map_add' G H := by funext j; exact congrFun (vecMul_add G H v) (j : Fin n)

omit [Fintype F] [DecidableEq F] in
private lemma matEval_surj (S : Finset (Fin n)) {v : Fin k → F} (hv : v ≠ 0) :
    Function.Surjective (matEval S v) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  intro y
  let G : Matrix (Fin k) (Fin n) F := Matrix.of fun l j ↦
    if l = i then (v i)⁻¹ * (if hj : j ∈ S then y ⟨j, hj⟩ else 0) else 0
  refine ⟨G, funext fun j ↦ ?_⟩
  change (∑ l, v l * (if l = i then (v i)⁻¹ * _ else 0)) = y j
  simp [mul_ite, j.property, ← mul_assoc, hi]

private lemma kernel_count (S : Finset (Fin n)) {v : Fin k → F} (hv : v ≠ 0) :
    (univ.filter (fun G : Matrix (Fin k) (Fin n) F ↦ observed G S v = 0)).card *
      Fintype.card F ^ S.card = Fintype.card (Matrix (Fin k) (Fin n) F) := by
  classical
  let f := matEval S v
  have h := AddSubgroup.card_ker_mul_card_of_surjective (matEval_surj S hv)
  have he : {G : Matrix (Fin k) (Fin n) F // observed G S v = 0} ≃ f.ker :=
    Equiv.subtypeEquivRight (fun _ ↦ Iff.rfl)
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr he]
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe] using h

/-- **Conditional erasure failure for a uniform generator.** Work over $F$, a field with $q$
elements and decidable equality. Fix any $s$ visible positions $S$ among $n$ columns and any
length-$k$ message $m$. Choose a $k$-by-$n$ matrix $G$ uniformly from all such matrices,
including rank-deficient ones. The fraction on which unique-message decoding fails is at most
$(q^k-1)/q^s$, hence strictly less than $q^k/q^s$. This conditions on the visible coordinates;
it makes no distributional assumption about which coordinates are erased.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.7(2), pp. 129–130, asks for average
codeword-decoding failure below $q^{k-s}$ conditional on $s$ visible columns. Here the
message-ambiguity fraction for each transmitted message is at most $(q^k-1)/q^s$. -/
public theorem uniform_failure_le (S : Finset (Fin n)) (m : Fin k → F) :
    let q := (Fintype.card F : ℚ)
    let bad := univ.filter fun G : Matrix (Fin k) (Fin n) F ↦ decode G S (observed G S m) = none
    let prob := (bad.card : ℚ) / Fintype.card (Matrix (Fin k) (Fin n) F)
    prob ≤ (q ^ k - 1) / q ^ S.card ∧ prob < q ^ k / q ^ S.card := by
  classical
  intro q bad prob
  let V := (univ : Finset (Fin k → F)).erase 0
  let K (v : Fin k → F) := univ.filter fun G : Matrix (Fin k) (Fin n) F ↦ observed G S v = 0
  have hsub : bad ⊆ V.biUnion K := by
    intro G hG
    have hfail := (mem_filter.mp hG).2
    rw [decode_observed] at hfail
    have hni : ¬ Function.Injective (observed G S) := fun hinj ↦ by
      simp [inj_iff.mp hinj] at hfail
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at hni
    push Not at hni
    obtain ⟨v, hv, hn⟩ := hni
    exact mem_biUnion.mpr ⟨v, mem_erase.mpr ⟨hn, mem_univ _⟩, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  have hnat : bad.card * Fintype.card F ^ S.card ≤
      (Fintype.card F ^ k - 1) * Fintype.card (Matrix (Fin k) (Fin n) F) := calc
    _ ≤ (∑ v ∈ V, (K v).card) * _ :=
      Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ v ∈ V, ((K v).card * Fintype.card F ^ S.card) := sum_mul ..
    _ = ∑ _v ∈ V, Fintype.card (Matrix (Fin k) (Fin n) F) :=
      sum_congr rfl fun v hv ↦ kernel_count S (mem_erase.mp hv).1
    _ = _ := by simp [V, card_erase_of_mem]
  have hq : 0 < q := by dsimp [q]; exact_mod_cast (Fintype.card_pos (α := F))
  have htot : (0 : ℚ) < Fintype.card (Matrix (Fin k) (Fin n) F) := by positivity
  have hle : prob ≤ (q ^ k - 1) / q ^ S.card := by
    apply (div_le_div_iff₀ htot (pow_pos hq _)).mpr
    have hone : 1 ≤ Fintype.card F ^ k := Nat.one_le_pow _ _ Fintype.card_pos
    simpa only [q, Nat.cast_mul, Nat.cast_sub hone, Nat.cast_pow, Nat.cast_one] using
      (Nat.cast_le (α := ℚ)).mpr hnat
  exact ⟨hle, hle.trans_lt ((div_lt_div_iff_of_pos_right (pow_pos hq _)).mpr (by linarith))⟩

/-- **Bound for ambiguous codewords.** Over a finite field of size $q$ with decidable equality,
transmit a fixed message $m$ using a uniform $k$-by-$n$ generator matrix $G$. Fix the set $S$
of $s$ visible columns. The probability that a *different full codeword* agrees with $mG$ on
$S$ is at most $(q^k-1)/q^s$. Two messages encoding to the same full word do not witness this
event. No full-rank assumption on the generator is needed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.7(2), pp. 129–130, asks for a conditional average
below $q^{k-s}$. Here the explicit bound $(q^k-1)/q^s$ applies at each fixed message to
competitors giving distinct full codewords. -/
public theorem uniform_codeword_ambiguity_le (S : Finset (Fin n)) (m : Fin k → F) :
    let q := (Fintype.card F : ℚ)
    let amb := univ.filter fun G : Matrix (Fin k) (Fin n) F ↦
      ∃ u, u ᵥ* G ≠ m ᵥ* G ∧ observed G S u = observed G S m
    (amb.card : ℚ) / Fintype.card (Matrix (Fin k) (Fin n) F) ≤ (q ^ k - 1) / q ^ S.card := by
  intro q amb
  apply le_trans _ (uniform_failure_le S m).1
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro G hG
  obtain ⟨u, hu, he⟩ := (mem_filter.mp hG).2
  have hn : ¬Function.Injective (observed G S) := fun h ↦ hu (congrArg (· ᵥ* G) (h he))
  exact mem_filter.mpr ⟨mem_univ _, by rw [decode_observed, ite_eq_right (mt inj_iff.mpr hn)]⟩

omit [DecidableEq F] in
/-- **Probability of deficient generator rank.** For a uniformly chosen $k$-by-$n$ matrix over
a finite field of size $q$, the fraction with rank strictly below $k$ is less than $q^k/q^n$.
For $k≤n$ this bounds the probability of failing to generate a code of dimension $k$; the
inequality is valid also when there are more rows than columns.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.7(1), p. 129, asks for the strict rank-deficiency
bound for positive $k\le n$. Here the count also covers zero dimensions and $k>n$, where the
inequality need not be informative. -/
public theorem uniform_deficient_rank_lt (F : Type*) [Field F] [Fintype F] (k n : ℕ) :
    let q := (Fintype.card F : ℚ)
    ((univ.filter fun G : Matrix (Fin k) (Fin n) F ↦ G.rank < k).card : ℚ) /
      Fintype.card (Matrix (Fin k) (Fin n) F) < q ^ k / q ^ n := by
  classical
  intro q
  let S := (univ : Finset (Fin n))
  have h := (uniform_failure_le S (0 : Fin k → F)).2
  rw [show S.card = n by simp [S]] at h
  apply lt_of_le_of_lt _ h
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro G hG
  have hlt := (G.rank_submatrix_le id (Subtype.val : S → Fin n)).trans_lt (mem_filter.mp hG).2
  exact mem_filter.mpr ⟨mem_univ _, by rw [decode_observed, ite_eq_right hlt.ne]⟩

omit [DecidableEq F] in
/-- **Exact full-row-rank count.** For a finite field of size $q$ and natural numbers $k≤n$,
the number of $k$-by-$n$ generator matrices of row rank $k$ is the product of $q^n-q^i$ over
$0≤i<k$ (each difference is nonnegative). This count concerns the unpunctured generator.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.7(1), p. 129. The hint suggests counting
independent rows to bound the full-rank count. The exact product of the $q^n-q^i$ factors is
proved here. -/
public theorem card_full_row_rank (F : Type*) [Field F] [Fintype F] (hkn : k ≤ n) :
    Nat.card {G : Matrix (Fin k) (Fin n) F // G.rank = k} =
      ∏ i : Fin k, (Fintype.card F ^ n - Fintype.card F ^ i.val) := by
  let e : {G : Matrix (Fin k) (Fin n) F // G.rank = k} ≃
      {v : Fin k → Fin n → F // LinearIndependent F v} := {
    toFun G := ⟨G.val.row, linearIndependent_iff_card_eq_finrank_span.mpr (by
      rw [Fintype.card_fin, Set.finrank, ← rank_eq_finrank_span_row, G.property])⟩
    invFun v := ⟨Matrix.of v.val, by simpa only [Fintype.card_fin] using
      (show LinearIndependent F (Matrix.of v.val).row from v.property).rank_matrix⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Nat.card_congr e]
  simpa only [Module.finrank_fin_fun] using
    card_linearIndependent (K := F) (V := Fin n → F)
      (by simpa only [Module.finrank_fin_fun] using hkn)

end Cslib.CodingTheory.ErasureRank
