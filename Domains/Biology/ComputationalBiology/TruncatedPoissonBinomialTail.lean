/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.PoissonBinomial

/-!
# Truncated Poisson-binomial tail recursion

For probabilities in `[0, 1]` and a positive cutoff, the truncated state retains the
canonical masses below the cutoff and accumulates the canonical upper tail. Its recorded
arithmetic cost is linear in the cutoff and trial count. Nonnegative increments give
monotonicity of chronological prefix tails and propagation of threshold exceedance.

## Main results

* `WantedExt.Biology.TruncatedPoissonBinomialTailWanted.TruncatedState`.
* `WantedExt.Biology.TruncatedPoissonBinomialTailWanted.truncatedStep`.
* `WantedExt.Biology.TruncatedPoissonBinomialTailWanted.truncatedRun`.
* `WantedExt.Biology.TruncatedPoissonBinomialTailWanted.trialPrefix`.
* `WantedExt.Biology.TruncatedPoissonBinomialTailWanted.truncated_poisson_binomial_tail_recursion`.

The private proof helpers reindex trials, transport the existing first-step identities to
chronological extension, count each step and establish the run invariant:

* `WantedExt.Biology.TruncatedPoissonBinomialTailWanted.pmf_reindex`.
* `WantedExt.Biology.TruncatedPoissonBinomialTailWanted.tail_reindex`.
* `WantedExt.Biology.TruncatedPoissonBinomialTailWanted.pmf_snoc_zero`.
* `WantedExt.Biology.TruncatedPoissonBinomialTailWanted.pmf_snoc_succ`.
* `WantedExt.Biology.TruncatedPoissonBinomialTailWanted.tail_snoc`.
* `WantedExt.Biology.TruncatedPoissonBinomialTailWanted.step_operations`.
* `WantedExt.Biology.TruncatedPoissonBinomialTailWanted.run_correct`.

## Reference

A. Wilm et al., "LoFreq: a sequence-quality aware, ultra-sensitive variant caller
for uncovering cell-population heterogeneity from high-throughput sequencing datasets",
Nucleic Acids Research 40 (2012), 11189–11201, Materials and Methods,
"Runtime optimization", Equation (2), https://doi.org/10.1093/nar/gks918.
-/

@[expose] public section

namespace WantedExt.Biology.TruncatedPoissonBinomialTailWanted

open ProbabilityTheory
open scoped BigOperators

structure TruncatedState (K : ℕ) where
  mass : Fin K → ℝ
  tail : ℝ
  operations : ℕ

noncomputable def truncatedStep (K : ℕ) (hK : 1 ≤ K) (a : ℝ)
    (s : TruncatedState K) : TruncatedState K :=
  let b := 1 - a
  { mass := fun j =>
      if j.val = 0 then b * s.mass j
      else a * s.mass ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ +
        b * s.mass j
    tail := s.tail + a * s.mass
      ⟨K - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hK) Nat.zero_lt_one⟩
    operations := s.operations + 1 +
      (∑ j : Fin K, if j.val = 0 then 1 else 3) + 2 }

noncomputable def truncatedRun (K : ℕ) (hK : 1 ≤ K) :
    {N : ℕ} → (Fin N → ℝ) → TruncatedState K
  | 0, _ => { mass := fun j => if j.val = 0 then 1 else 0, tail := 0, operations := 0 }
  | n + 1, p => truncatedStep K hK (p (Fin.last n)) (truncatedRun K hK (Fin.init p))

def trialPrefix {N : ℕ} (p : Fin N → ℝ) (n : ℕ) (hn : n ≤ N) : Fin n → ℝ :=
  fun i => p ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩

private theorem pmf_reindex {n : ℕ} (p : Fin n → ℝ) (e : Fin n ≃ Fin n) (k : ℕ) :
    poissonBinomialPMF (fun i => p (e i)) k = poissonBinomialPMF p k := by
  classical
  unfold poissonBinomialPMF
  conv_rhs => rw [← Finset.univ_map_equiv_to_embedding e, Finset.powersetCard_map,
    Finset.sum_map]
  apply Finset.sum_congr rfl
  intro s hs
  change (∏ i ∈ s, p (e i)) * (∏ i ∈ Finset.univ \ s, (1 - p (e i))) =
    (∏ i ∈ s.map e.toEmbedding, p i) *
      (∏ i ∈ Finset.univ.map e.toEmbedding \ s.map e.toEmbedding, (1 - p i))
  rw [Finset.prod_map, ← Finset.map_sdiff, Finset.prod_map]
  rfl

private theorem tail_reindex {n : ℕ} (p : Fin n → ℝ) (e : Fin n ≃ Fin n) (k : ℕ) :
    poissonBinomialTail (fun i => p (e i)) k = poissonBinomialTail p k := by
  unfold poissonBinomialTail
  exact Finset.sum_congr rfl fun j _ => pmf_reindex p e j

private theorem pmf_snoc_zero {n : ℕ} (a : ℝ) (q : Fin n → ℝ) :
    poissonBinomialPMF (Fin.snoc q a) 0 = (1 - a) * poissonBinomialPMF q 0 := by
  rw [← pmf_reindex (Fin.snoc q a) Fin.revPerm 0]
  change poissonBinomialPMF (Fin.snoc q a ∘ Fin.rev) 0 = _
  rw [Fin.snoc_comp_rev, poissonBinomialPMF_cons_zero]
  simpa only [Function.comp_def, Fin.revPerm_apply] using
    congrArg (fun x => (1 - a) * x) (pmf_reindex q Fin.revPerm 0)

private theorem pmf_snoc_succ {n : ℕ} (a : ℝ) (q : Fin n → ℝ) (j : ℕ) :
    poissonBinomialPMF (Fin.snoc q a) (j + 1) =
      a * poissonBinomialPMF q j + (1 - a) * poissonBinomialPMF q (j + 1) := by
  rw [← pmf_reindex (Fin.snoc q a) Fin.revPerm (j + 1)]
  change poissonBinomialPMF (Fin.snoc q a ∘ Fin.rev) (j + 1) = _
  rw [Fin.snoc_comp_rev, poissonBinomialPMF_cons_succ]
  have hr (k : ℕ) : poissonBinomialPMF (q ∘ Fin.rev) k = poissonBinomialPMF q k := by
    simpa only [Function.comp_def, Fin.revPerm_apply] using pmf_reindex q Fin.revPerm k
  rw [hr, hr]

private theorem tail_snoc {n : ℕ} (a : ℝ) (q : Fin n → ℝ) (K : ℕ) (hK : 1 ≤ K) :
    poissonBinomialTail (Fin.snoc q a) K =
      poissonBinomialTail q K + a * poissonBinomialPMF q (K - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  rw [← tail_reindex (Fin.snoc q a) Fin.revPerm (k + 1)]
  change poissonBinomialTail (Fin.snoc q a ∘ Fin.rev) (k + 1) = _
  rw [Fin.snoc_comp_rev, poissonBinomialTail_cons_succ]
  have ht : poissonBinomialTail (q ∘ Fin.rev) (k + 1) = poissonBinomialTail q (k + 1) := by
    simpa only [Function.comp_def, Fin.revPerm_apply] using tail_reindex q Fin.revPerm (k + 1)
  have hm : poissonBinomialPMF (q ∘ Fin.rev) k = poissonBinomialPMF q k := by
    simpa only [Function.comp_def, Fin.revPerm_apply] using pmf_reindex q Fin.revPerm k
  rw [ht, hm]
  simp

private theorem step_operations (K : ℕ) (hK : 1 ≤ K) (a : ℝ) (s : TruncatedState K) :
    (truncatedStep K hK a s).operations = s.operations + (3 * K + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  simp [truncatedStep, Fin.sum_univ_succ]
  omega

private theorem run_correct (K : ℕ) (hK : 1 ≤ K) (n : ℕ) (p : Fin n → ℝ) :
    (∀ j : Fin K, (truncatedRun K hK p).mass j = poissonBinomialPMF p j.val) ∧
    (truncatedRun K hK p).tail = poissonBinomialTail p K ∧
    (truncatedRun K hK p).operations = (3 * K + 1) * n := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, rfl⟩
    · intro j
      by_cases hj : j.val = 0
      · simp [truncatedRun, poissonBinomialPMF, hj]
      · simp [truncatedRun, hj, poissonBinomialPMF_eq_zero_of_lt p (by omega : 0 < j.val)]
    · simp [truncatedRun, poissonBinomialTail, Finset.Icc_eq_empty_of_lt (by omega : 0 < K)]
  | succ n ih =>
    obtain ⟨hm, ht, hc⟩ := ih (Fin.init p)
    refine ⟨?_, ?_, ?_⟩
    · intro j
      change (if j.val = 0 then (1 - p (Fin.last n)) * (truncatedRun K hK (Fin.init p)).mass j
        else p (Fin.last n) * (truncatedRun K hK (Fin.init p)).mass
          ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ +
          (1 - p (Fin.last n)) * (truncatedRun K hK (Fin.init p)).mass j) = _
      split_ifs with hj
      · rw [hm, hj]
        simpa only [Fin.snoc_init_self] using
          (pmf_snoc_zero (p (Fin.last n)) (Fin.init p)).symm
      · rw [hm, hm]
        have hjs : j.val = (j.val - 1) + 1 := by omega
        conv_rhs => rw [← Fin.snoc_init_self p, hjs, pmf_snoc_succ]
        rw [← hjs]
    · change (truncatedRun K hK (Fin.init p)).tail + p (Fin.last n) *
        (truncatedRun K hK (Fin.init p)).mass ⟨K - 1, by omega⟩ = _
      rw [ht, hm]
      simpa only [Fin.snoc_init_self] using
        (tail_snoc (p (Fin.last n)) (Fin.init p) K hK).symm
    · change (truncatedStep K hK (p (Fin.last n)) (truncatedRun K hK (Fin.init p))).operations = _
      rw [step_operations, hc, Nat.mul_succ]

/-- **Truncated Poisson-binomial tail recursion.** For `N` error probabilities in `[0, 1]`
and an observed count `K ≥ 1`, the upper tail of each chronological prefix starts at zero
and increases by the next probability times the previous mass at `K - 1`. The state
`truncatedRun K hK` starts with unit mass at zero and zero elsewhere, retains precisely
the masses indexed by `Fin K`, updates them simultaneously by the first-step recurrence,
and accumulates the tail using the previous state. Its masses and tail equal the canonical
Poisson-binomial masses and upper tail at every prefix.

Each stage materializes every retained mass once and stores it for subsequent table lookups.
Arithmetic additions, subtractions and multiplications on reals each cost one; assignments,
indexing, comparisons and initialization are not counted. Computing `1 - a` once costs one,
the zero-mass update costs one, each other retained-mass update costs three, and the tail
update costs two. Thus the recorded cost is `(3 * K + 1) * N ≤ 4 * K * N`. For comparison,
the same algorithm retaining all `N + 1` masses, including zeros above the current support,
computes the full mass function in `(3 * (N + 1) + 1) * N ≤ 7 * N ^ 2` operations.
These exact bounds express `O(KN)` and `O(N²)` arithmetic cost, respectively.

Every tail increment is nonnegative, the partial tails are nondecreasing, and exceeding
any real threshold at a prefix implies that the final tail exceeds that threshold.

Source: A. Wilm et al., "LoFreq: a sequence-quality aware, ultra-sensitive variant caller
for uncovering cell-population heterogeneity from high-throughput sequencing datasets",
Nucleic Acids Research 40 (2012), 11189–11201, Materials and Methods,
"Runtime optimization", Equation (2), https://doi.org/10.1093/nar/gks918. -/
public theorem truncated_poisson_binomial_tail_recursion
    (N : ℕ) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (K : ℕ) (hK : 1 ≤ K) :
    let S := fun (n : ℕ) (hn : n ≤ N) => poissonBinomialTail (trialPrefix p n hn) K
    S 0 (Nat.zero_le N) = 0 ∧
    (∀ (n : ℕ) (hn : n + 1 ≤ N),
      S (n + 1) hn = S n (Nat.le_trans (Nat.le_succ n) hn) +
        p ⟨n, hn⟩ *
          poissonBinomialPMF (trialPrefix p n (Nat.le_trans (Nat.le_succ n) hn)) (K - 1)) ∧
    (∀ (n : ℕ) (hn : n ≤ N),
      let r := truncatedRun K hK (trialPrefix p n hn)
      (∀ j : Fin K, r.mass j = poissonBinomialPMF (trialPrefix p n hn) j.val) ∧
      r.tail = S n hn ∧
      r.operations = (3 * K + 1) * n ∧ r.operations ≤ 4 * K * n) ∧
    (let full := truncatedRun (N + 1) (Nat.succ_le_succ (Nat.zero_le N)) p
     (∀ j : Fin (N + 1), full.mass j = poissonBinomialPMF p j.val) ∧
     full.operations = (3 * (N + 1) + 1) * N ∧ full.operations ≤ 7 * N ^ 2) ∧
    (∀ (n : ℕ) (hn : n + 1 ≤ N),
      0 ≤ p ⟨n, hn⟩ *
        poissonBinomialPMF (trialPrefix p n (Nat.le_trans (Nat.le_succ n) hn)) (K - 1)) ∧
    (∀ (m n : ℕ) (hm : m ≤ N) (hn : n ≤ N), m ≤ n → S m hm ≤ S n hn) ∧
    (∀ (t : ℝ) (n : ℕ) (hn : n ≤ N), S n hn > t → S N (Nat.le_refl N) > t)
    := by
  dsimp only
  let S := fun (n : ℕ) (hn : n ≤ N) => poissonBinomialTail (trialPrefix p n hn) K
  have hrec (n : ℕ) (hn : n + 1 ≤ N) :
      S (n + 1) hn = S n (Nat.le_trans (Nat.le_succ n) hn) +
        p ⟨n, hn⟩ * poissonBinomialPMF
          (trialPrefix p n (Nat.le_trans (Nat.le_succ n) hn)) (K - 1) := by
    have he : Fin.snoc (trialPrefix p n (Nat.le_trans (Nat.le_succ n) hn))
        (p ⟨n, hn⟩) = trialPrefix p (n + 1) hn := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [trialPrefix]
      · simp [trialPrefix]
    simpa only [he] using tail_snoc (p ⟨n, hn⟩)
      (trialPrefix p n (Nat.le_trans (Nat.le_succ n) hn)) K hK
  have hinc (n : ℕ) (hn : n + 1 ≤ N) :
      0 ≤ p ⟨n, hn⟩ * poissonBinomialPMF
        (trialPrefix p n (Nat.le_trans (Nat.le_succ n) hn)) (K - 1) :=
    mul_nonneg (hp ⟨n, hn⟩).1 (poissonBinomialPMF_nonneg (fun i => hp _) _)
  have hmono (m n : ℕ) (hm : m ≤ N) (hn : n ≤ N) (hmn : m ≤ n) : S m hm ≤ S n hn := by
    induction n with
    | zero =>
      have : m = 0 := by omega
      subst m
      exact le_rfl
    | succ n ih =>
      by_cases he : m = n + 1
      · subst m; exact le_rfl
      · have hn' : n ≤ N := by omega
        have hi := ih hn' (by omega)
        have hr := hrec n hn
        have hp' := hinc n hn
        exact hi.trans (by rw [hr]; exact le_add_of_nonneg_right hp')
  refine ⟨?_, hrec, ?_, ?_, hinc, hmono, ?_⟩
  · simp [poissonBinomialTail, Finset.Icc_eq_empty_of_lt (by omega : 0 < K)]
  · intro n hn
    obtain ⟨hm, ht, hc⟩ := run_correct K hK n (trialPrefix p n hn)
    exact ⟨hm, ht, hc, hc ▸ Nat.mul_le_mul_right n (by omega : 3 * K + 1 ≤ 4 * K)⟩
  · obtain ⟨hm, _, hc⟩ := run_correct (N + 1) (Nat.succ_le_succ (Nat.zero_le N)) N p
    refine ⟨hm, hc, ?_⟩
    rw [hc]
    by_cases hN : N = 0
    · simp [hN]
    · have : 1 ≤ N := by omega
      nlinarith
  · intro t n hn ht
    exact lt_of_lt_of_le ht (hmono n N hn (Nat.le_refl N) hn)

end WantedExt.Biology.TruncatedPoissonBinomialTailWanted
