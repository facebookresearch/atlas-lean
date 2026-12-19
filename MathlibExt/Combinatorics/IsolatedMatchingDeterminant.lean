/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.Combinatorics.IsolationLemma
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Reading an isolated bipartite matching from an integer determinant

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16; §2.2, Theorem 2.19, p. 21. Vadhan uses formal edge variables for a
randomized perfect-matching decision and states RNC membership. The powers-of-two matrix, the
isolation step, the valuation certificate and the edge-recovery test are from
K. Mulmuley, U. V. Vazirani and V. V. Vazirani, *Matching is as easy as matrix
inversion*, Proc. STOC 1987, §3, Lemma 1, and §4, Lemmas 2–3, pp. 347–348
(not read; unverified). No end-to-end parallel time guarantee is asserted.
-/

open Finset Equiv Matrix

namespace MathlibExt.IsolatedMatchingDeterminant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Edges of a permutation matching.** On two copies of the same finite vertex set,
column $j$ is matched to row $σ(j)$. The matching is feasible precisely if all its edges exist.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, indexes determinant terms by perfect matchings. -/
@[expose] public def edges (σ : Perm ι) := univ.image fun j ↦ (σ j, j)

/-- **Weight of a permutation.** Sum the nonnegative integer weights of its chosen edges,
one per column.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, takes products of variables. Here edge weights are exponents, so the
exponents in a permutation term add. -/
@[expose] public def cost (w : ι × ι → ℕ) (σ : Perm ι) := ∑ j, w (σ j, j)

/-- **Masked integer determinant.** For a bipartite edge set $E$ and weight function $w$,
insert $2^{w(i,j)}$ on each edge and integer zero elsewhere, then take the signed determinant.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, evaluates an Edmonds matrix. The substitution of $2^{w(i,j)}$ is from
K. Mulmuley, U. V. Vazirani and V. V. Vazirani, *Matching is as easy as matrix
inversion*, Proc. STOC 1987, §4, pp. 347–348 (not read; unverified). -/
@[expose] public noncomputable def value (E : Finset (ι × ι)) (w : ι × ι → ℕ) : ℤ :=
  (Matrix.of fun i j ↦ if (i, j) ∈ E then (2 : ℤ) ^ w (i, j) else 0).det

/-- **A uniquely lightest feasible permutation.** The distinguished permutation uses only
edges of $E$ and is strictly lighter than every other feasible permutation under $w$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, concerns feasibility. The uniqueness premise is that of
K. Mulmuley, U. V. Vazirani and V. V. Vazirani, *Matching is as easy as matrix
inversion*, Proc. STOC 1987, §4, pp. 347–348 (not read; unverified). -/
@[expose] public def Isolated (E : Finset (ι × ι)) (w : ι × ι → ℕ) (σ : Perm ι) : Prop :=
  edges σ ⊆ E ∧ ∀ τ : Perm ι, edges τ ⊆ E → τ ≠ σ → cost w σ < cost w τ

private theorem expansion (E : Finset (ι × ι)) (w : ι × ι → ℕ) :
    value E w = ∑ σ : Perm ι, if edges σ ⊆ E then (Perm.sign σ : ℤ) * 2 ^ cost w σ else 0 := by
  rw [value, Matrix.det_apply]; apply sum_congr rfl; intro σ _
  by_cases hs : edges σ ⊆ E
  · have h (j) := hs (mem_image_of_mem (fun j ↦ (σ j, j)) (mem_univ j))
    simp only [Matrix.of_apply, h, ite_true, prod_pow_eq_pow_sum, Units.smul_def, zsmul_eq_mul,
      hs, cost, Int.cast_id]
  · have he : ∃ j, (σ j, j) ∉ E := by simpa [edges, subset_iff] using hs
    obtain ⟨j, hj⟩ := he
    have hz : (∏ i, if (σ i, i) ∈ E then (2 : ℤ) ^ w (σ i, i) else 0) = 0 :=
      prod_eq_zero (mem_univ j) (ite_eq_right hj)
    simp only [hs, ite_false, Matrix.of_apply, hz, smul_zero]

/-- **The bottom weight detects parity, not the sign of the matching.** Assume every
feasible permutation has weight at least $W$. Let $c$ count those of weight exactly $W$.
Then $2^W$ divides the integer determinant, and $2^{W+1}$ divides it exactly when $c$ is
even. Thus a tie can remove the lowest bit regardless of the signs of its terms.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, gives the signed permutation expansion. The case $c=1$ is the proof
of Lemma 2 in K. Mulmuley, U. V. Vazirani and V. V. Vazirani, *Matching is as easy as matrix
inversion*, Proc. STOC 1987, §4, pp. 347–348
(not read; unverified); the general parity count is derived here. -/
public theorem bottom_bit (E : Finset (ι × ι)) (w : ι × ι → ℕ) (W : ℕ)
    (hW : ∀ σ, edges σ ⊆ E → W ≤ cost w σ) :
    let c := (univ.filter fun σ : Perm ι ↦ edges σ ⊆ E ∧ cost w σ = W).card
    (2 : ℤ) ^ W ∣ value E w ∧ ((2 : ℤ) ^ (W + 1) ∣ value E w ↔ 2 ∣ c) := by
  intro c
  have hcon : (2 : ℤ) ^ (W + 1) ∣ value E w - 2 ^ W * c := by
    simp only [expansion, c, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      mul_sum, ← sum_sub_distrib]
    apply dvd_sum; intro σ _
    by_cases hs : edges σ ⊆ E
    · by_cases he : cost w σ = W
      · simp only [hs, he, ite_true, and_self, mul_one]
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h
        · simp [h]
        · refine ⟨-1, ?_⟩; simp [h, pow_succ]; ring
      · simp only [hs, he, and_false, ite_false, ite_true, mul_zero, sub_zero]
        exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (by have := hW σ hs; omega)) _
    · simp [hs]
  constructor
  · exact (dvd_sub_left (dvd_mul_right _ _)).mp ((pow_dvd_pow 2 (Nat.le_succ W)).trans hcon)
  · rw [dvd_iff_dvd_of_dvd_sub hcon, pow_succ, mul_dvd_mul_iff_left (by positivity)]
    exact Int.ofNat_dvd

/-- **Exact valuation of an isolated optimum.** For a finite bipartite graph with a unique
minimum-weight matching $σ$, its integer determinant is nonzero, divisible by $2^W$ but not
by $2^{W+1}$, and its $2$-adic valuation equals $W=\sum_j w(σ(j),j)$. This includes $W=0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, tests for a nonzero determinant. The certificate is
K. Mulmuley, U. V. Vazirani and V. V. Vazirani, *Matching is as easy as matrix
inversion*, Proc. STOC 1987, §4, Lemma 2, pp. 347–348 (not read; unverified). -/
public theorem certificate {E : Finset (ι × ι)} {w : ι × ι → ℕ} {σ : Perm ι} (h : Isolated E w σ) :
    let D := value E w
    let W := cost w σ
    D ≠ 0 ∧ (2 : ℤ) ^ W ∣ D ∧ ¬(2 : ℤ) ^ (W + 1) ∣ D ∧ padicValInt 2 D = W := by
  intro D W
  have eqn : (univ.filter fun τ : Perm ι ↦ edges τ ⊆ E ∧ cost w τ = W) = {σ} := by
    ext τ; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hτ, hw⟩; by_contra hn; exact (h.2 τ hτ hn).ne hw.symm
    · rintro rfl; exact ⟨h.1, rfl⟩
  have hw (τ) (hτ : edges τ ⊆ E) : W ≤ cost w τ := by
    by_cases hn : τ = σ; · subst τ; rfl
    exact (h.2 τ hτ hn).le
  have ⟨lo, hi⟩ := bottom_bit E w W hw
  rw [eqn, card_singleton] at hi
  have H : ¬(2 : ℤ) ^ (W + 1) ∣ D := fun hd ↦ (by decide : ¬2 ∣ 1) (hi.mp hd)
  have hn : D ≠ 0 := fun hz ↦ H (hz ▸ dvd_zero _)
  refine ⟨hn, lo, H, ?_⟩
  have lb := ((padicValInt_dvd_iff (p := 2) W D).mp lo).resolve_left hn
  have ub : ¬ W + 1 ≤ padicValInt 2 D := fun hh ↦ H ((padicValInt_dvd_iff _ _).mpr (Or.inr hh))
  omega

/-- **Decode the isolated matching from the determinant and its edge deletions.** The
threshold is computed from the original determinant, not supplied by a witness. Retain
an edge precisely when its deletion makes the new determinant divisible by the next power
of two. The sign is immaterial; zero is divisible by every positive power of two.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, decides existence. The per-edge parity test is
K. Mulmuley, U. V. Vazirani and V. V. Vazirani, *Matching is as easy as matrix
inversion*, Proc. STOC 1987, §4, Lemma 3, pp. 347–348 (not read; unverified);
the edge-deletion form is derived here. -/
@[expose] public noncomputable def recover (E : Finset (ι × ι)) (w : ι × ι → ℕ) :=
  E.filter fun e ↦ (2 : ℤ) ^ (padicValInt 2 (value E w) + 1) ∣ value (E.erase e) w

/-- **Edge recovery is exact, including when alternative matchings survive deletion.** If
$σ$ is the unique minimum under $w$ on $E$, the returned edge set is exactly its graph.
Only the original determinant and one independently masked determinant per edge are used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2, Theorem 2.19, p. 21, gives an RNC decision result. The per-edge parity test is
K. Mulmuley, U. V. Vazirani and V. V. Vazirani, *Matching is as easy as matrix
inversion*, Proc. STOC 1987, §4, Lemma 3, pp. 347–348 (not read; unverified);
the edge-deletion form is derived here. -/
public theorem recover_eq {E : Finset (ι × ι)} {w : ι × ι → ℕ} {σ : Perm ι} (h : Isolated E w σ) :
    recover E w = edges σ := by
  classical
  rw [recover, (certificate h).2.2.2]; ext e; simp only [mem_filter]
  by_cases he : e ∈ edges σ
  · have heavy (τ) (hτ : edges τ ⊆ E.erase e) : cost w σ + 1 ≤ cost w τ := by
      have hs := subset_erase.mp hτ
      exact h.2 τ hs.1 (fun eq ↦ hs.2 (eq ▸ he))
    exact iff_of_true ⟨h.1 he, (bottom_bit _ _ _ heavy).1⟩ he
  · have keep : Isolated (E.erase e) w σ := ⟨subset_erase.mpr ⟨h.1, he⟩, fun τ hτ ↦
      h.2 τ (hτ.trans (erase_subset ..))⟩
    exact iff_of_false (fun hh ↦ (certificate keep).2.2.1 hh.2) he

/-- **The original bit tests every subgraph.** Suppose $σ$ is the isolated minimum under
natural weights on $E$. On any mask $D⊆E$, the determinant is not divisible by $2^{W+1}$
exactly when every edge of $σ$ survives, where $W$ is read from the determinant on $E$.
This is a test for retaining that particular optimum, not for general feasibility in $D$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, concerns existence. The fixed-bit criterion here uses the strict
weight margin against all other matchings. -/
public theorem subgraph_bit {E D : Finset (ι × ι)} {w : ι × ι → ℕ} {σ : Perm ι}
    (h : Isolated E w σ) (hD : D ⊆ E) :
    (¬ (2 : ℤ) ^ (padicValInt 2 (value E w) + 1) ∣ value D w) ↔ edges σ ⊆ D := by
  rw [(certificate h).2.2.2]; by_cases hs : edges σ ⊆ D
  · have keep : Isolated D w σ := ⟨hs, fun τ hτ ↦ h.2 τ (hτ.trans hD)⟩
    exact iff_of_true (certificate keep).2.2.1 hs
  · have heavy (τ) (hτ : edges τ ⊆ D) : cost w σ + 1 ≤ cost w τ :=
      h.2 τ (hτ.trans hD) (fun he ↦ hs (he ▸ hτ))
    exact iff_of_false (not_not.mpr (bottom_bit D w _ heavy).1) hs

open scoped Classical in
/-- **Random edge weights recover a matching with probability at least one half.** Let $E$
be a nonempty edge set admitting a perfect matching, and enumerate its $m$ actual edges.
Each edge independently receives a uniform integer weight in $1,\ldots,2m$; no randomness
is spent on missing edges. At least half the weight tables isolate a matching, give its
weight as the determinant valuation, and return exactly its edge set by the deletion test.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, and §2.2, Theorem 2.19, p. 21, use random evaluations for decision.
The weights in $1,\ldots,2m$ and the isolating lemma applied to perfect matchings are from
K. Mulmuley, U. V. Vazirani and V. V. Vazirani, *Matching is as easy as matrix
inversion*, Proc. STOC 1987, §3, Lemma 1, and §4, pp. 347–348 (not read; unverified).
The count over weight tables is derived here. -/
public theorem random_recovery (E : Finset (ι × ι)) (hE : E.Nonempty)
    (hm : ∃ σ : Perm ι, edges σ ⊆ E) (idx : E ≃ Fin E.card) :
    let w (k : Fin E.card → Fin (2 * E.card)) (e : ι × ι) :=
      if h : e ∈ E then (k (idx ⟨e, h⟩)).val + 1 else 0
    (1 / 2 : ℚ) ≤ ((univ.filter fun k : Fin E.card → Fin (2 * E.card) ↦
      ∃ σ : Perm ι, Isolated E (w k) σ ∧
      padicValInt 2 (value E (w k)) = cost (w k) σ ∧ recover E (w k) = edges σ).card : ℚ) /
      Fintype.card (Fin E.card → Fin (2 * E.card)) := by
  classical
  intro w
  let K := Fin E.card → Fin (2 * E.card)
  let M := {σ : Perm ι // edges σ ⊆ E}
  let emb (σ : M) : ι ↪ Fin E.card :=
    ⟨fun j ↦ idx ⟨(σ.val j, j), σ.property (mem_image_of_mem _ (mem_univ j))⟩,
     fun j l he ↦ congrArg Prod.snd (congrArg Subtype.val (idx.injective he))⟩
  let encode (σ : M) := univ.map (emb σ)
  have faithful : Function.Injective encode := by
    intro σ τ h; apply Subtype.ext; apply Equiv.ext; intro j
    have he : emb σ j ∈ encode τ := h ▸ mem_map.mpr ⟨j, mem_univ _, rfl⟩
    obtain ⟨i, _, he⟩ := mem_map.mp he
    have eqn := congrArg Subtype.val (idx.injective he)
    change (τ.val i, i) = (σ.val j, j) at eqn
    obtain rfl := (Prod.mk.inj eqn).2; exact (Prod.mk.inj eqn).1.symm
  let family := univ.image encode
  have hf : family.Nonempty := by
    obtain ⟨σ, hs⟩ := hm; exact ⟨_, mem_image_of_mem encode (mem_univ ⟨σ, hs⟩)⟩
  let score (k : K) (S : Finset (Fin E.card)) := ∑ i ∈ S, ((k i).val + 1)
  have hscore (k : K) (σ : M) : score k (encode σ) = cost (w k) σ.val := by
    dsimp only [score, encode]; rw [sum_map]; unfold cost; apply sum_congr rfl; intro j _
    simp only [w, dite_true, σ.property (mem_image_of_mem (fun i ↦ (σ.val i, i)) (mem_univ j))]; rfl
  have h := MetaMathlibExt.isolation_lemma (card_pos.mpr hE) family hf
  refine h.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity))
  intro k hk
  let B := family.filter fun S ↦ ∀ T ∈ family, score k S ≤ score k T
  obtain ⟨A, hA⟩ := card_eq_one.mp (show B.card = 1 from (mem_filter.mp hk).2)
  have best : A ∈ B := hA ▸ mem_singleton_self A
  obtain ⟨hAF, hmin⟩ := mem_filter.mp best
  obtain ⟨σ, _, rfl⟩ := mem_image.mp hAF
  have hσ : Isolated E (w k) σ.val := by
    refine ⟨σ.property, ?_⟩; intro τ hτ hn
    let t : M := ⟨τ, hτ⟩
    have ht : encode t ∈ family := mem_image_of_mem _ (mem_univ _)
    have hle := hmin _ ht
    rw [← hscore k σ, show cost (w k) τ = score k (encode t) from (hscore k t).symm]
    refine lt_of_le_of_ne hle (fun he ↦ hn ?_)
    have hbt : encode t ∈ B := mem_filter.mpr ⟨ht, fun T hT ↦ he ▸ hmin T hT⟩
    rw [hA, mem_singleton] at hbt
    exact congrArg Subtype.val (faithful hbt)
  exact mem_filter.mpr ⟨mem_univ _, σ.val, hσ, (certificate hσ).2.2.2, recover_eq hσ⟩

end MathlibExt.IsolatedMatchingDeterminant
