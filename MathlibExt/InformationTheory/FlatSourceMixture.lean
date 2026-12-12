/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Analysis.Convex.Birkhoff

/-!
# Decomposing a capped discrete source into uniform laws on sets of fixed size

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Lemma 6.10, pp. 173–174; the book decomposes a k-source into uniform laws on sets of
size K=2ᵏ∈ℕ; here an arbitrary finite alphabet and the equivalent atom-cap formulation are used.
-/

public section

namespace PMF

open Finset Matrix
open scoped ENNReal

variable {α : Type*} [Fintype α] {K : ℕ}

private abbrev Slice (α : Type*) (K : ℕ) := {s : Finset α // s.card = K}

omit [Fintype α] in
private lemma nonempty_of_size (hK : 0 < K) (s : Slice α K) : s.val.Nonempty :=
  card_pos.mp (s.property.trans_gt hK)

private lemma sum_real {X : Type*} [Fintype X] (p : PMF X) : ∑ x, (p x).toReal = 1 := by
  have h : ∑ x, p x = 1 := (tsum_fintype p).symm.trans p.tsum_coe
  rw [← ENNReal.toReal_sum (fun _ _ ↦ p.apply_ne_top _), h, ENNReal.toReal_one]

-- Complete K copies of the mass vector to a doubly stochastic matrix using the remaining
-- column mass. Permuting the distinguished rows of the matrix then gives sets of size K.
private lemma perm_mixture [DecidableEq α] (p : α → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (S : Finset α) (hS : S.card = K) (hK : 0 < K) (hlt : K < Fintype.card α)
    (hcap : ∀ x, p x ≤ (K : ℝ)⁻¹) :
    ∃ w : Equiv.Perm α → ℝ, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧ ∀ x,
      p x = ∑ σ, w σ * (if σ.symm x ∈ S then (K : ℝ)⁻¹ else 0) := by
  classical
  let n := Fintype.card α
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hnk : (0 : ℝ) < (n : ℝ) - K := sub_pos.mpr (by exact_mod_cast hlt)
  let r (x : α) := (1 - K * p x) / ((n : ℝ) - K)
  have hr (x) : 0 ≤ r x := by
    have hx := mul_le_mul_of_nonneg_left (hcap x) hk.le
    rw [mul_inv_cancel₀ hk.ne'] at hx
    exact div_nonneg (sub_nonneg.mpr hx) hnk.le
  have hr1 : ∑ x, r x = 1 := by
    simp only [r, ← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
      ← mul_sum, h1]
    exact div_self hnk.ne'
  let M : Matrix α α ℝ := fun i x ↦ if i ∈ S then p x else r x
  have hM : M ∈ doublyStochastic ℝ α := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨fun i x ↦ ?_, fun i ↦ ?_, fun x ↦ ?_⟩
    · dsimp [M]; split_ifs <;> first | exact hp x | exact hr x
    · by_cases hi : i ∈ S <;> simp [M, hi, h1, hr1]
    · rw [← sum_add_sum_compl S]
      have hleft : ∑ i ∈ S, M i x = (K : ℝ) * p x := by simp +contextual [M, hS]
      have hright : ∑ i ∈ Sᶜ, M i x = ((n : ℝ) - K) * r x := by
        rw [sum_congr rfl (fun i hi ↦ show M i x = r x from ite_eq_right (mem_compl.mp hi)),
          sum_const, nsmul_eq_mul, card_compl, hS, Nat.cast_sub hlt.le]
      rw [hleft, hright]; dsimp [r]; field_simp; ring
  obtain ⟨w, hw, hsum, he⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  refine ⟨w, hw, hsum, fun x ↦ ?_⟩
  have entry (i : α) := congrFun (congrFun he i) x
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at entry
  have hperm (σ : Equiv.Perm α) : ∑ i ∈ S, σ.permMatrix ℝ i x = if σ.symm x ∈ S then 1 else 0 := by
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq, ← Equiv.eq_symm_apply, sum_ite_eq']
  have hs : (K : ℝ) * p x = ∑ σ, w σ * (if σ.symm x ∈ S then 1 else 0) := calc
    _ = ∑ i ∈ S, M i x := by simp +contextual [M, hS]
    _ = ∑ i ∈ S, ∑ σ, w σ * σ.permMatrix ℝ i x := sum_congr rfl fun i _ ↦ (entry i).symm
    _ = _ := by rw [sum_comm]; simp_rw [← mul_sum, hperm]
  calc p x = (K : ℝ)⁻¹ * ((K : ℝ) * p x) := by field_simp
       _ = _ := by
         rw [hs, mul_sum]
         apply sum_congr rfl; intro σ _
         split_ifs <;> ring

omit [Fintype α] in
/-- **Capped finite sources are exactly mixtures of flat sources.**
Let $P$ be any probability mass function on a finite alphabet and $K$ a positive integer.
Every atom has probability at most $1/K$ if and only if there is a probability mass function
on the subsets of cardinality exactly $K$ whose mixture of uniform laws is $P$. The mixture
first draws the subset and then samples uniformly within it. No rationality condition is
imposed on the atom probabilities or mixing weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Lemma 6.10, pp. 173–174; states decomposition for integral K=2ᵏ; here a PMF on exact
K-subsets gives the original law iff every atom is ≤1/K, with no rationality restriction. -/
theorem capped_iff_flat_mixture [Finite α] (p : PMF α) (K : ℕ) (hK : 0 < K) :
    (∀ x, (p x).toReal ≤ (K : ℝ)⁻¹) ↔ ∃ W : PMF {s : Finset α // s.card = K},
      W.bind (fun s ↦ uniformFinset s.val (card_pos.mp (s.property.trans_gt hK))) = p := by
  classical
  let := Fintype.ofFinite α
  let flat (s : Slice α K) := uniformFinset s.val (nonempty_of_size hK s)
  have atom (s : Slice α K) (x : α) :
      ((flat s) x).toReal = if x ∈ s.val then (K : ℝ)⁻¹ else 0 := by
    by_cases hx : x ∈ s.val <;> simp [flat, uniformFinset_apply, hx, s.property]
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  constructor
  · intro hc
    have h := sum_le_sum (s := univ) (fun x _ ↦ hc x)
    rw [sum_real, sum_const, card_univ, nsmul_eq_mul] at h
    have hle : K ≤ Fintype.card α := by
      rw [← div_eq_mul_inv, le_div_iff₀ hk, one_mul] at h
      exact_mod_cast h
    obtain ⟨S, _, hS⟩ := (univ : Finset α).exists_subset_card_eq (by simpa using hle)
    rcases eq_or_lt_of_le hle with he | hlt
    · let s : Slice α K := ⟨univ, card_univ.trans he.symm⟩
      refine ⟨pure s, ?_⟩
      rw [pure_bind]
      have hfull : ∑ x, (p x).toReal = ∑ _ : α, (K : ℝ)⁻¹ := by
        rw [sum_real, sum_const, card_univ, ← he, nsmul_eq_mul, mul_inv_cancel₀ hk.ne']
      have hall := (sum_eq_sum_iff_of_le (fun x _ ↦ hc x)).mp hfull
      apply PMF.ext; intro x
      apply (ENNReal.toReal_eq_toReal_iff' (apply_ne_top _ _) (p.apply_ne_top _)).mp
      exact (atom s x).trans (by simpa [s] using (hall x (mem_univ x)).symm)
    · obtain ⟨w, hw, h1, hwx⟩ := perm_mixture (fun x ↦ (p x).toReal)
          (fun _ ↦ ENNReal.toReal_nonneg) (sum_real p) S hS hK hlt hc
      let P := PMF.ofFintype (fun σ ↦ ENNReal.ofReal (w σ)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ hw σ), h1, ENNReal.ofReal_one])
      let index (σ : Equiv.Perm α) : Slice α K := ⟨S.map σ.toEmbedding, (card_map _).trans hS⟩
      refine ⟨P.map index, ?_⟩
      rw [bind_map]
      apply PMF.ext; intro x
      apply (ENNReal.toReal_eq_toReal_iff' (apply_ne_top _ _) (p.apply_ne_top _)).mp
      rw [bind_apply, tsum_fintype]
      change (∑ σ, P σ * (flat (index σ)) x).toReal = _
      rw [ENNReal.toReal_sum (fun σ _ ↦
        ENNReal.mul_ne_top (P.apply_ne_top σ) ((flat (index σ)).apply_ne_top x))]
      rw [hwx]
      apply sum_congr rfl; intro σ _
      rw [ENNReal.toReal_mul, show (P σ).toReal = w σ from ENNReal.toReal_ofReal (hw σ)]
      rw [atom]
      simp only [index, mem_map_equiv]
  · rintro ⟨W, rfl⟩ x
    rw [bind_apply, tsum_fintype, ENNReal.toReal_sum (fun s _ ↦
      ENNReal.mul_ne_top (W.apply_ne_top s) ((flat s).apply_ne_top x))]
    calc _ ≤ ∑ s, (W s).toReal * (K : ℝ)⁻¹ := by
           apply sum_le_sum; intro s _
           rw [ENNReal.toReal_mul, show ((flat s) x).toReal = _ from atom s x]
           apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
           split_ifs <;> first | rfl | positivity
         _ = _ := by rw [← sum_mul, sum_real, one_mul]

private lemma flat_test (s : Slice α K) (hK : 0 < K) (f : α → ℝ) :
    (∑ x, ((uniformFinset s.val (nonempty_of_size hK s)) x).toReal * f x) =
      (∑ x ∈ s.val, f x) / K := by
  classical
  rw [sum_div]
  calc _ = ∑ x, if x ∈ s.val then f x / K else 0 := by
           apply sum_congr rfl; intro x _
           by_cases hx : x ∈ s.val <;> simp [uniformFinset_apply, hx, s.property, div_eq_mul_inv,
             mul_comm]
       _ = _ := by rw [sum_ite_mem, univ_inter]

/-- **A linear test attains its capped-source maximum at a flat source.**
On a finite alphabet of size $N$, take an integer $1\le K\le N$ and any real-valued test $f$.
One $K$-element subset $S$ has uniform test average at least the expectation of $f$ under
*every* source with atom masses at most $1/K$. The uniform law on $S$ attains that average.
The maximizing subset depends on $f$ but not on the source; $f$ may have negative values.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Lemma 6.10, pp. 173–174; the book identifies the flat sources as vertices of the capped
polytope; here one K-set maximizes a given real test over every capped law, including signed
tests. -/
theorem exists_flat_test_maximizer (K : ℕ) (hK : 0 < K) (hle : K ≤ Fintype.card α) (f : α → ℝ) :
    ∃ S : {s : Finset α // s.card = K},
      let a := (∑ x ∈ S.val, f x) / K
      (∑ x, ((uniformFinset S.val (card_pos.mp (S.property.trans_gt hK))) x).toReal * f x) = a ∧
        ∀ p : PMF α, (∀ x, (p x).toReal ≤ (K : ℝ)⁻¹) → ∑ x, (p x).toReal * f x ≤ a := by
  classical
  obtain ⟨T, _, hT⟩ := (univ : Finset α).exists_subset_card_eq (by simpa using hle)
  let avg (s : Slice α K) := (∑ x ∈ s.val, f x) / K
  obtain ⟨S, _, hmax⟩ := exists_max_image univ avg (show univ.Nonempty from
    ⟨⟨T, hT⟩, mem_univ _⟩)
  refine ⟨S, flat_test S hK f, fun p hp ↦ ?_⟩
  obtain ⟨W, rfl⟩ := (capped_iff_flat_mixture p K hK).mp hp
  let flat (s : Slice α K) := uniformFinset s.val (nonempty_of_size hK s)
  change (∑ x, ((W.bind flat) x).toReal * f x) ≤ avg S
  have hpoint (x : α) : ((W.bind flat) x).toReal = ∑ s, (W s).toReal * ((flat s) x).toReal := by
    rw [bind_apply, tsum_fintype, ENNReal.toReal_sum (fun s _ ↦
      ENNReal.mul_ne_top (W.apply_ne_top s) ((flat s).apply_ne_top x))]
    simp only [ENNReal.toReal_mul]
  simp_rw [hpoint, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, show ∀ s, (∑ x, ((flat s) x).toReal * f x) = avg s from fun s ↦
    flat_test s hK f]
  calc _ ≤ ∑ s, (W s).toReal * avg S := sum_le_sum fun s _ ↦
             mul_le_mul_of_nonneg_left (hmax s (mem_univ _)) ENNReal.toReal_nonneg
       _ = avg S := by rw [← sum_mul, sum_real, one_mul]

end PMF
