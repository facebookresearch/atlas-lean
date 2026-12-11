/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Thin bases for sets of density zero (Erdős Problem 333)

`MathlibExt.NumberTheory.DensityZeroThinBasisErdosProblem333Wanted.densityZeroHasThinBasis`
asserts that every set of natural density zero is covered by the two-fold sumset of a basis
whose positive-element counting function is little-o of the square root.

UnsolvedMath record UM-30006827 (`EP-333`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Density zero is natural density zero. `B ⊆ ℕ` may contain `0`: with `B` restricted to positive
integers, `A = {1}` (never in `B + B`) would be a trivial counterexample. Compared with the
formal-conjectures statement `ErdosProblems/333.lean` (identical statement; no code imported).

## Main results

`MathlibExt.NumberTheory.DensityZeroThinBasisErdosProblem333Wanted.densityZeroHasThinBasis_refuted`
refutes this assertion. A finite counting argument gives sparse blocks that cannot be covered
by small bases. Their union has density zero, using a geometric bound at every cutoff, and
contradicts the eventual bounds supplied by little-o. Truncation retains a possible zero summand.

Sources:
- T. F. Bloom, Erdős Problems, Problem #333, https://www.erdosproblems.com/333.
- P. Erdős and D. J. Newman, Bases for sets of integers, J. Number Theory 9 (1977), 420–425.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DensityZeroThinBasisErdosProblem333Wanted

open Filter Topology Asymptotics
open scoped Pointwise

/-- Erdős Problem 333: every `A ⊆ ℕ` of natural density zero satisfies `A ⊆ B + B` for some
`B ⊆ ℕ` with `|B ∩ {1, …, N}| = o(N^{1/2})`. -/
def densityZeroHasThinBasis : Prop :=
  ∀ A : Set ℕ, Tendsto (fun N : ℕ => ((A ∩ Set.Icc 1 N).ncard : ℝ) / N) atTop (𝓝 0) →
    ∃ B : Set ℕ, A ⊆ B + B ∧
      (fun N : ℕ => ((B ∩ Set.Icc 1 N).ncard : ℝ)) =o[atTop] fun N : ℕ => Real.sqrt N

private theorem finite_obstruction (D m n : ℕ) (hD : 0 < D)
    (hcard : (2 * D + 1) ^ m * (m * m) ^ n < D ^ n) :
    ∃ a : Fin n → ℕ, (∀ i, D < a i ∧ a i ≤ 2 * D) ∧
      ∀ b : Fin m → ℕ, (∀ j, b j ≤ 2 * D) →
        ∃ i, ∀ j k, a i ≠ b j + b k := by
  classical
  by_contra! h
  let encode : ((Fin m → Fin (2 * D + 1)) ×
      (Fin n → Fin m × Fin m)) → (Fin n → Fin D) := fun p i =>
    ⟨((p.1 (p.2 i).1).val + (p.1 (p.2 i).2).val - (D + 1)) % D,
      Nat.mod_lt _ hD⟩
  have hs : Function.Surjective encode := by
    intro a
    obtain ⟨b, hb, hrep⟩ := h (fun i => D + 1 + (a i).val) (by
      intro i
      have := (a i).isLt
      constructor <;> omega)
    choose j k hjk using hrep
    refine ⟨(fun t => ⟨b t, by have := hb t; omega⟩, fun i => (j i, k i)), ?_⟩
    funext i
    apply Fin.ext
    change (b (j i) + b (k i) - (D + 1)) % D = (a i).val
    rw [← hjk i, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (a i).isLt]
  have hc := Fintype.card_le_of_surjective encode hs
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hc
  exact (not_le_of_gt hcard) hc

private theorem power_obstruction (q : ℕ) :
    ∃ a : Fin ((2 * q + 4) * 2 ^ q) → ℕ,
      (∀ i, 4 * (2 ^ q) ^ 2 < a i ∧ a i ≤ 8 * (2 ^ q) ^ 2) ∧
      ∀ b : Fin (2 ^ q) → ℕ, (∀ j, b j ≤ 8 * (2 ^ q) ^ 2) →
        ∃ i, ∀ j k, a i ≠ b j + b k := by
  let m := 2 ^ q
  let n := (2 * q + 4) * m
  have hm : 0 < m := by dsimp [m]; positivity
  have hn : 0 < n := by dsimp [n]; positivity
  have hbase : 2 * (4 * m ^ 2) + 1 ≤ 2 ^ (2 * q + 4) := by
    dsimp [m]
    rw [pow_add, show 2 * q = q * 2 by omega, pow_mul]
    norm_num
    have hsq : 0 < (2 ^ q) ^ 2 := by positivity
    omega
  have hfirst : (2 * (4 * m ^ 2) + 1) ^ m ≤ 2 ^ n := by
    calc
      _ ≤ (2 ^ (2 * q + 4)) ^ m := Nat.pow_le_pow_left hbase m
      _ = 2 ^ n := by rw [← pow_mul]
  have hstrict : 2 ^ n * (m * m) ^ n < (4 * m ^ 2) ^ n := by
    rw [← mul_pow]
    apply Nat.pow_lt_pow_left
    · nlinarith
    · exact hn.ne'
  have hcard : (2 * (4 * m ^ 2) + 1) ^ m * (m * m) ^ n < (4 * m ^ 2) ^ n :=
    (Nat.mul_le_mul_right ((m * m) ^ n) hfirst).trans_lt hstrict
  simpa only [m, n, ← Nat.mul_assoc, Nat.reduceMul] using
    finite_obstruction (4 * m ^ 2) m n (by positivity) hcard

private theorem block_obstruction (q : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ (2 * q + 4) * 2 ^ q ∧
      (∀ x ∈ S, 4 * (2 ^ q) ^ 2 < x ∧ x ≤ 8 * (2 ^ q) ^ 2) ∧
      ∀ T : Finset ℕ, T.card ≤ 2 ^ q → (∀ x ∈ T, x ≤ 8 * (2 ^ q) ^ 2) →
        ¬ (S : Set ℕ) ⊆ (T : Set ℕ) + (T : Set ℕ) := by
  classical
  obtain ⟨a, ha, hno⟩ := power_obstruction q
  refine ⟨Finset.univ.image a, ?_, ?_, ?_⟩
  · simpa using Finset.card_image_le (s := Finset.univ) (f := a)
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ha i
  · intro T hT hbound hcover
    let e := Fintype.equivFin T
    let b : Fin (2 ^ q) → ℕ := fun j =>
      if hj : j.val < Fintype.card T then (e.symm ⟨j.val, hj⟩).val else 0
    have hb : ∀ j, b j ≤ 8 * (2 ^ q) ^ 2 := by
      intro j
      dsimp [b]
      split
      · exact hbound _ (e.symm _).property
      · omega
    have hmem (x : T) : ∃ j, b j = x.val := by
      have hcard : Fintype.card T ≤ 2 ^ q := by simpa using hT
      let j : Fin (2 ^ q) := ⟨(e x).val, (e x).isLt.trans_le hcard⟩
      refine ⟨j, ?_⟩
      have hxlt : (e x).val < T.card := by simpa using (e x).isLt
      simp [b, j, hxlt]
    obtain ⟨i, hi⟩ := hno b hb
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_add.mp (hcover (Finset.mem_image.mpr
      ⟨i, Finset.mem_univ _, rfl⟩))
    obtain ⟨j, hj⟩ := hmem ⟨x, hx⟩
    obtain ⟨k, hk⟩ := hmem ⟨y, hy⟩
    exact hi j k (by simpa only [hj, hk] using hxy.symm)

private noncomputable def blocks (k : ℕ) : Finset ℕ :=
  (block_obstruction (2 * k)).choose

private theorem blocks_spec (k : ℕ) :
    (blocks k).card ≤ (4 * k + 4) * 2 ^ (2 * k) ∧
      (∀ x ∈ blocks k, 4 * (2 ^ (2 * k)) ^ 2 < x ∧ x ≤ 8 * (2 ^ (2 * k)) ^ 2) ∧
      ∀ T : Finset ℕ, T.card ≤ 2 ^ (2 * k) →
        (∀ x ∈ T, x ≤ 8 * (2 ^ (2 * k)) ^ 2) →
        ¬ (blocks k : Set ℕ) ⊆ (T : Set ℕ) + (T : Set ℕ) := by
  simpa only [blocks, ← Nat.mul_assoc, Nat.reduceMul] using
    (block_obstruction (2 * k)).choose_spec

private theorem blocks_card (k : ℕ) :
    (blocks k).card * 2 ^ k ≤ 4 * (2 ^ (2 * k)) ^ 2 := by
  calc
    _ ≤ ((4 * k + 4) * 2 ^ (2 * k)) * 2 ^ k :=
      Nat.mul_le_mul_right _ (blocks_spec k).1
    _ = 4 * ((k + 1) * 2 ^ k) * 2 ^ (2 * k) := by ring
    _ ≤ 4 * (2 ^ k * 2 ^ k) * 2 ^ (2 * k) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := k))))
    _ = 4 * (2 ^ (2 * k)) ^ 2 := by
      rw [← pow_add, show k + k = 2 * k by omega]
      ring

private theorem blocks_index (k x : ℕ) (hx : x ∈ blocks k) : k < x := by
  have h := (blocks_spec k).2.1 x hx
  have hk := Nat.lt_two_pow_self (n := k)
  have hpow : 2 ^ k ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < 2 ^ (2 * k) := by positivity
  nlinarith

private def counterexample : Set ℕ := {x | ∃ k, x ∈ blocks k}

private theorem count_le_sum (N : ℕ) :
    ((counterexample ∩ Set.Icc 1 N).ncard : ℝ) ≤
      ∑ k ∈ Finset.range (N + 1),
        (((blocks k).filter (fun x => 1 ≤ x ∧ x ≤ N)).card : ℝ) := by
  classical
  let C := (Finset.range (N + 1)).biUnion fun k =>
    (blocks k).filter (fun x => 1 ≤ x ∧ x ≤ N)
  have hC : (C : Set ℕ) = counterexample ∩ Set.Icc 1 N := by
    ext x
    simp only [C, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_filter, Set.mem_inter_iff, Set.mem_Icc, counterexample, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, _, hx, hxn⟩
      exact ⟨⟨k, hx⟩, hxn⟩
    · rintro ⟨⟨k, hx⟩, hxn⟩
      exact ⟨k, by have := blocks_index k x hx; omega, hx, hxn⟩
  rw [← hC, Set.ncard_coe_finset]
  exact_mod_cast Finset.card_biUnion_le

private theorem block_count_bound (k N : ℕ) :
    (((blocks k).filter (fun x => 1 ≤ x ∧ x ≤ N)).card : ℝ) ≤
      (N : ℝ) * (1 / 2 : ℝ) ^ k := by
  classical
  by_cases h : ((blocks k).filter (fun x => 1 ≤ x ∧ x ≤ N)).Nonempty
  · obtain ⟨x, hx⟩ := h
    obtain ⟨hx, _, hxN⟩ := Finset.mem_filter.mp hx
    have hD := (blocks_spec k).2.1 x hx
    have hcard := (Finset.card_filter_le (blocks k) (fun x => 1 ≤ x ∧ x ≤ N))
    have hmul : ((blocks k).filter (fun x => 1 ≤ x ∧ x ≤ N)).card * 2 ^ k ≤ N :=
      (Nat.mul_le_mul_right _ hcard).trans ((blocks_card k).trans (by omega))
    have hc : (((blocks k).filter (fun x => 1 ≤ x ∧ x ≤ N)).card : ℝ) * 2 ^ k ≤ N :=
      by exact_mod_cast hmul
    rw [div_pow, one_pow, mul_one_div]
    exact (le_div_iff₀ (by positivity)).mpr hc
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

private theorem count_bound (K N : ℕ) (hKN : K ≤ N + 1) :
    ((counterexample ∩ Set.Icc 1 N).ncard : ℝ) ≤
      (∑ k ∈ Finset.range K, ((blocks k).card : ℝ)) +
        (N : ℝ) * 2 * (1 / 2 : ℝ) ^ K := by
  classical
  refine (count_le_sum N).trans ?_
  rw [show N + 1 = K + (N + 1 - K) by omega, Finset.sum_range_add]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro k _
    exact_mod_cast Finset.card_filter_le (blocks k) (fun x => 1 ≤ x ∧ x ≤ N)
  · calc
      _ ≤ ∑ k ∈ Finset.range (N + 1 - K), (N : ℝ) * (1 / 2 : ℝ) ^ (K + k) :=
        Finset.sum_le_sum fun k _ => block_count_bound (K + k) N
      _ = (N : ℝ) * (1 / 2 : ℝ) ^ K *
          ∑ k ∈ Finset.range (N + 1 - K), (1 / 2 : ℝ) ^ k := by
        simp only [pow_add, Finset.mul_sum, mul_assoc]
      _ ≤ (N : ℝ) * (1 / 2 : ℝ) ^ K * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
      _ = (N : ℝ) * 2 * (1 / 2 : ℝ) ^ K := by ring


private theorem counterexample_density :
    Tendsto (fun N : ℕ => ((counterexample ∩ Set.Icc 1 N).ncard : ℝ) / N)
      atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hgeo : Tendsto (fun K : ℕ => 2 * (1 / 2 : ℝ) ^ K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hgeo.eventually_lt_const (by linarith : 0 < ε / 2))
  let C : ℝ := ∑ k ∈ Finset.range K, ((blocks k).card : ℝ)
  have hC : Tendsto (fun N : ℕ => C / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hC.eventually_lt_const (by linarith : 0 < ε / 2))
  refine ⟨max (max K M) 1, ?_⟩
  intro N hN
  have hNK : K ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNM : M ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hb := (div_le_div_of_nonneg_right (count_bound K N (by omega)) hNpos.le)
  have hb' : ((counterexample ∩ Set.Icc 1 N).ncard : ℝ) / N ≤
      C / N + 2 * (1 / 2 : ℝ) ^ K := by
    simpa only [add_div, mul_assoc, mul_div_cancel_left₀ _ hNpos.ne', C] using hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hb'.trans_lt (by have := hM N hNM; have := hK K le_rfl; linarith)

private theorem counterexample_not_thin (B : Set ℕ) (hcover : counterexample ⊆ B + B)
    (hthin : (fun N : ℕ => ((B ∩ Set.Icc 1 N).ncard : ℝ)) =o[atTop]
      fun N : ℕ => Real.sqrt N) : False := by
  classical
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hthin.def (by norm_num : (0 : ℝ) < 1 / 6))
  let k := M + 1
  let m := 2 ^ (2 * k)
  let N := 8 * m ^ 2
  have hm2 : 2 ≤ m := by
    dsimp [m, k]
    exact (show 2 ^ 1 ≤ 2 ^ (2 * (M + 1)) from
      Nat.pow_le_pow_right (by decide) (by omega))
  have hMN : M ≤ N := by
    have hk := Nat.lt_two_pow_self (n := k)
    have hpow : 2 ^ k ≤ m := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [N, k] at *
    nlinarith
  have hbound : ((B ∩ Set.Icc 1 N).ncard : ℝ) ≤ (m : ℝ) / 2 := by
    have h := hM N hMN
    simp only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤
      ((B ∩ Set.Icc 1 N).ncard : ℝ) from Nat.cast_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)] at h
    have hsqrt : Real.sqrt (N : ℝ) ≤ 3 * (m : ℝ) := by
      apply (Real.sqrt_le_iff).mpr
      constructor
      · positivity
      · dsimp [N]
        push_cast
        nlinarith
    linarith
  have hf : (B ∩ Set.Icc 0 N).Finite := (Set.finite_Icc 0 N).subset Set.inter_subset_right
  let T := hf.toFinset
  have hT : T.card ≤ m := by
    have hsub : B ∩ Set.Icc 0 N ⊆ insert 0 (B ∩ Set.Icc 1 N) := by
      intro x hx
      by_cases hx0 : x = 0
      · exact Set.mem_insert_iff.mpr (Or.inl hx0)
      · exact Set.mem_insert_iff.mpr (Or.inr ⟨hx.1,
          by obtain ⟨_, hxN⟩ := hx.2; exact ⟨by omega, hxN⟩⟩)
    have hf' : (insert 0 (B ∩ Set.Icc 1 N)).Finite :=
      ((Set.finite_Icc 1 N).subset Set.inter_subset_right).insert 0
    have hc : T.card ≤ (B ∩ Set.Icc 1 N).ncard + 1 := by
      rw [← Set.ncard_eq_toFinset_card _ hf]
      exact (Set.ncard_le_ncard hsub hf').trans (Set.ncard_insert_le _ _)
    have hc' : (T.card : ℝ) ≤ (m : ℝ) := by
      have hcr : (T.card : ℝ) ≤ ((B ∩ Set.Icc 1 N).ncard : ℝ) + 1 := by exact_mod_cast hc
      have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      linarith
    exact_mod_cast hc'
  have hTN : ∀ x ∈ T, x ≤ N := by
    intro x hx
    exact (hf.mem_toFinset.mp hx).2.2
  apply (blocks_spec k).2.2 T hT hTN
  intro x hx
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp (hcover ⟨k, hx⟩)
  have hxN : x ≤ N := (blocks_spec k).2.1 x hx |>.2
  apply Set.mem_add.mpr
  refine ⟨a, hf.mem_toFinset.mpr ⟨ha, ?_⟩, b, hf.mem_toFinset.mpr ⟨hb, ?_⟩, hab⟩ <;>
    constructor <;> omega

/-- **Sets of density zero need not have thin bases.**

It is not the case that every set $A$ of natural numbers with $|A \cap \{1, \dots, N\}|/N \to 0$ as
$N \to \infty$ is contained in $B + B$ for some set $B$ of natural numbers with $|B \cap \{1, \dots,
N\}| = o(N^{1/2})$.

This refutes [Erdős Problem 333 (thin bases for sets of density
zero)](density-zero-has-thin-basis.md), the statement recorded as a proposition; the refutation
follows from Erdős and Newman (1977), Theorem 2 (p. 422), which states for finite sets that most
sets $A$ of type $(n, N)$ satisfy $m_A > \min(n/\log N, N^{1/2}/2)$, by the condensation process the
paper invokes for infinite sets (p. 420); that Theorem 2 implies a negative answer is observed in
Bloom, Erdős Problems #333 (as read on 28 November 2026). Here a set of type $(n, N)$ has $n$
elements, the largest being $N$, and $m_A$ is the minimum number of elements in a set $B$ with $A
\subseteq B + B$ (pp. 420–421).

Source: T. F. Bloom, Erdős Problems, Problem #333, https://www.erdosproblems.com/333.

Source: P. Erdős and D. J. Newman, Bases for sets of integers, J. Number Theory 9 (1977),
420–425. -/
public theorem densityZeroHasThinBasis_refuted : ¬ densityZeroHasThinBasis := by
  intro h
  obtain ⟨B, hcover, hthin⟩ := h counterexample counterexample_density
  exact counterexample_not_thin B hcover hthin

end MathlibExt.NumberTheory.DensityZeroThinBasisErdosProblem333Wanted
