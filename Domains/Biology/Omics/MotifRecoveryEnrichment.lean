/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Motif enrichment by ranking and recovery

For a fixed query set of genes, a library of at least two motifs or tracks supplies one
whole-genome permutation per motif or track, with rank 1 the most likely target. The recovery
curve counts genes in the query recovered through a given rank. The top-fraction area is the
discrete sum of the curve at positive integer ranks through the floored cutoff. The normalized
score uses the empirical mean and standard deviation, giving each library entry the same
weight. Zero standard deviation yields no score and no enrichment report. The default top
fraction is 3%; the report threshold is a defined score of at least 3.

## References

* R. Janky, A. Verfaillie, H. Imrichová, B. Van de Sande, L. Standaert, V. Christiaens,
  G. Hulselmans, K. Herten, M. Naval Sanchez, D. Potier, D. Svetlichnyy, Z. Kalender Atak,
  M. Fiers, J.-C. Marine and S. Aerts,
  *iRegulon: from a gene list to a gene regulatory network using large motif and track
  collections*, PLoS Comput. Biol. **10** (2014), e1003731, Materials and Methods,
  “Calculating motif and track enrichment on a gene set”, Figure 1B,
  [doi:10.1371/journal.pcbi.1003731](https://doi.org/10.1371/journal.pcbi.1003731).
  The benchmark false-discovery rates are empirical observations, not guarantees of the score.
-/

public section

open scoped BigOperators Nat

namespace Domains.Biology.Omics.MotifRecoveryEnrichment

variable {G N : ℕ}

local notation "TopFraction" => {f : ℝ // 0 < f ∧ f ≤ 1}

private def recovered (rank : Equiv.Perm (Fin G)) (Q : Finset (Fin G)) (x : ℕ) : ℕ :=
  (Q.filter fun g => (rank g).val < x).card

private noncomputable def deviation (v : Fin N → ℝ) : ℝ :=
  Real.sqrt (𝔼 j, (v j - (𝔼 k, v k)) ^ 2)

private noncomputable def standardized (v : Fin N → ℝ) (m : Fin N) : Option ℝ :=
  if deviation v = 0 then none else some ((v m - (𝔼 j, v j)) / deviation v)

/-- **Recovery-curve AUC and normalized enrichment score.** For `N ≥ 2` motifs or tracks,
`rank m` is a bijection from `G` genes to positions with one-based rank `1 + (rank m g).val`.
For the fixed query set `Q`, the result at motif `m` gives, in order:

* the number of query genes with rank at most `x`, for `0 ≤ x ≤ G` (constant thereafter);
* the sum of these counts from rank 1 through `⌊f * G⌋`, for `0 < f ≤ 1` (default `3 / 100`);
* the AUC minus the library mean, divided by the library standard deviation, both computed
  with weight `1 / N` per motif or track; `none` if the standard deviation is zero;
* whether the score is defined and at least 3.

An empty query or zero cutoff gives zero AUCs and no scores. See Janky et al., *iRegulon: from
a gene list to a gene regulatory network using large motif and track collections*, Materials
and Methods, “Calculating motif and track enrichment on a gene set”, Figure 1B. -/
noncomputable def recoveryEnrichment (rank : Fin N → Equiv.Perm (Fin G)) (Q : Finset (Fin G))
    (_hN : 2 ≤ N) (f : TopFraction := ⟨3 / 100, by constructor <;> norm_num⟩) :
    Fin N → (ℕ → ℕ) × ℕ × Option ℝ × Bool := fun m =>
  let auc (j : Fin N) := ∑ k ∈ Finset.range ⌊f.val * (G : ℝ)⌋₊, recovered (rank j) Q (k + 1)
  let score := standardized (fun j => (auc j : ℝ)) m
  (recovered (rank m) Q, auc m, score, score.any fun z => decide (3 ≤ z))

/-- **Recovery as a sum of indicators.** For `N ≥ 2` supplied bijective rankings on `G` genes,
query set `Q`, and `0 < f ≤ 1`, each query gene contributes one to the curve at rank `x`
exactly when its zero-based position is strictly below `x`. -/
theorem recoveryEnrichment_rec_eq_sum_indicator (rank : Fin N → Equiv.Perm (Fin G))
    (Q : Finset (Fin G)) (hN : 2 ≤ N) (f : TopFraction) (m : Fin N) (x : ℕ) :
    (recoveryEnrichment rank Q hN f m).1 x =
      ∑ g ∈ Q, if (rank m g).val < x then 1 else 0 := by
  change (Q.filter fun g => (rank m g).val < x).card = _
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- **Recovery curve endpoints and monotonicity.** For each of `N ≥ 2` bijective rankings of
`G` genes, a query set `Q` and `0 < f ≤ 1`, the curve is nondecreasing, starts at zero, and
has recovered all `Q.card` query genes at rank `G`. -/
theorem recoveryEnrichment_rec_properties (rank : Fin N → Equiv.Perm (Fin G))
    (Q : Finset (Fin G)) (hN : 2 ≤ N) (f : TopFraction) (m : Fin N) :
    Monotone (recoveryEnrichment rank Q hN f m).1 ∧
      (recoveryEnrichment rank Q hN f m).1 0 = 0 ∧
      (recoveryEnrichment rank Q hN f m).1 G = Q.card := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    simp only [recoveryEnrichment_rec_eq_sum_indicator]
    apply Finset.sum_le_sum
    intro g _
    by_cases h : (rank m g).val < x
    · simp [h, h.trans_le hxy]
    · simp [h]
  · simp [recoveryEnrichment_rec_eq_sum_indicator]
  · simp [recoveryEnrichment_rec_eq_sum_indicator]

/-- **Recovery AUC as a sum of hit contributions.** For each of `N ≥ 2` rankings on `G`
genes, query set `Q` and `0 < f ≤ 1`, a query gene at zero-based position `r` contributes
`⌊f * G⌋ - r` to the AUC, with natural-number subtraction (zero past the cutoff). -/
theorem recoveryEnrichment_auc_eq_sum (rank : Fin N → Equiv.Perm (Fin G))
    (Q : Finset (Fin G)) (hN : 2 ≤ N) (f : TopFraction) (m : Fin N) :
    (recoveryEnrichment rank Q hN f m).2.1 =
      ∑ g ∈ Q, (⌊f.val * (G : ℝ)⌋₊ - (rank m g).val) := by
  let X := ⌊f.val * (G : ℝ)⌋₊
  change (∑ k ∈ Finset.range X, (recoveryEnrichment rank Q hN f m).1 (k + 1)) = _
  simp only [recoveryEnrichment_rec_eq_sum_indicator, Nat.lt_succ_iff]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  have h : (Finset.range X).filter (fun k => (rank m g).val ≤ k) =
      Finset.Ico (rank m g).val X := by
    ext k
    simp [and_comm]
  rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, h, Nat.card_Ico]

/-- **Bounds on the recovery AUC.** For a query set `Q` and `N ≥ 2` bijective rankings of `G`
genes, the AUC at top fraction `0 < f ≤ 1` is nonnegative and at most `⌊f * G⌋ * Q.card`. -/
theorem recoveryEnrichment_auc_bounds (rank : Fin N → Equiv.Perm (Fin G))
    (Q : Finset (Fin G)) (hN : 2 ≤ N) (f : TopFraction) (m : Fin N) :
    0 ≤ (recoveryEnrichment rank Q hN f m).2.1 ∧
      (recoveryEnrichment rank Q hN f m).2.1 ≤ ⌊f.val * (G : ℝ)⌋₊ * Q.card := by
  refine ⟨Nat.zero_le _, ?_⟩
  rw [recoveryEnrichment_auc_eq_sum]
  simpa [mul_comm] using Finset.sum_le_sum (s := Q) (fun g _ =>
    Nat.sub_le ⌊f.val * (G : ℝ)⌋₊ (rank m g).val)

private lemma deviation_nonneg (v : Fin N → ℝ) : 0 ≤ deviation v := Real.sqrt_nonneg _

private lemma deviation_eq_zero_iff (v : Fin N → ℝ) (m : Fin N) :
    deviation v = 0 ↔ ∀ i, v i = v m := by
  let _ : Nonempty (Fin N) := ⟨m⟩
  unfold deviation
  rw [Real.sqrt_eq_zero (Finset.expect_nonneg fun i _ => sq_nonneg (v i - 𝔼 j, v j)),
    Finset.expect_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i - 𝔼 j, v j))]
  simp only [Finset.mem_univ, true_implies, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0), sub_eq_zero]
  constructor
  · intro h i
    exact (h i).trans (h m).symm
  · intro h i
    have hv : v = fun _ => v m := funext h
    rw [hv, Fintype.expect_const]

/-- **Undefined normalized enrichment.** For `N ≥ 2` rankings on `G` genes, a query set `Q`,
and `0 < f ≤ 1`, a motif has no normalized score exactly when all library AUCs equal its AUC. -/
theorem recoveryEnrichment_nes_eq_none_iff (rank : Fin N → Equiv.Perm (Fin G))
    (Q : Finset (Fin G)) (hN : 2 ≤ N) (f : TopFraction) (m : Fin N) :
    (recoveryEnrichment rank Q hN f m).2.2.1 = none ↔
      ∀ j, (recoveryEnrichment rank Q hN f j).2.1 = (recoveryEnrichment rank Q hN f m).2.1 := by
  let v (j : Fin N) : ℝ := ((recoveryEnrichment rank Q hN f j).2.1 : ℝ)
  change standardized v m = none ↔ _
  unfold standardized
  split_ifs with h
  · simpa only [true_iff, ← Nat.cast_inj (R := ℝ)] using (deviation_eq_zero_iff v m).mp h
  · constructor
    · simp
    · intro heq
      exact (h ((deviation_eq_zero_iff v m).2 fun i => by simp only [v, heq i])).elim

/-- **Defined normalized enrichment.** For `N ≥ 2` rankings on `G` genes, query set `Q` and
`0 < f ≤ 1`, the score of motif `m` is `some z` exactly when the empirical standard deviation
is positive and the centered AUC of `m` equals `z` times that standard deviation. The empirical
mean and the mean squared deviation both give each AUC weight `1 / N`. -/
theorem recoveryEnrichment_nes_eq_some_iff (rank : Fin N → Equiv.Perm (Fin G))
    (Q : Finset (Fin G)) (hN : 2 ≤ N) (f : TopFraction) (m : Fin N) (z : ℝ) :
    let v (j : Fin N) : ℝ := ((recoveryEnrichment rank Q hN f j).2.1 : ℝ)
    let μ := 𝔼 j, v j
    let σ := Real.sqrt (𝔼 j, (v j - μ) ^ 2)
    (recoveryEnrichment rank Q hN f m).2.2.1 = some z ↔ 0 < σ ∧ v m - μ = z * σ := by
  dsimp only
  let v (j : Fin N) : ℝ := ((recoveryEnrichment rank Q hN f j).2.1 : ℝ)
  change standardized v m = some z ↔ 0 < deviation v ∧ v m - (𝔼 j, v j) = z * deviation v
  unfold standardized
  by_cases h : deviation v = 0
  · simp [h]
  · simp [h, lt_of_le_of_ne (deviation_nonneg v) (Ne.symm h), div_eq_iff h]

private lemma standardized_affine (v : Fin N → ℝ) (m : Fin N) {scale : ℝ} (hscale : 0 < scale)
    (offset : ℝ) : standardized (fun j => scale * v j + offset) m = standardized v m := by
  let _ : Nonempty (Fin N) := ⟨m⟩
  let w (j : Fin N) := scale * v j + offset
  change standardized w m = standardized v m
  have hμ : (𝔼 j, w j) = scale * (𝔼 j, v j) + offset := by
    calc
      _ = (𝔼 j, scale * v j) + (𝔼 _j : Fin N, offset) :=
        Finset.expect_add_distrib _ (fun j => scale * v j) (fun _ => offset)
      _ = _ := by rw [← Finset.mul_expect Finset.univ v scale, Fintype.expect_const]
  have hcenter (j : Fin N) : w j - (𝔼 k, w k) = scale * (v j - 𝔼 k, v k) := by
    rw [hμ]
    dsimp [w]
    ring
  have hterms : (fun j => (w j - (𝔼 k, w k)) ^ 2) =
      fun j => scale ^ 2 * (v j - (𝔼 k, v k)) ^ 2 := by
    funext j
    rw [hcenter j, mul_pow]
  have hσ : deviation w = scale * deviation v := by
    unfold deviation
    rw [hterms, ← Finset.mul_expect Finset.univ (fun j => (v j - (𝔼 k, v k)) ^ 2) (scale ^ 2),
      Real.sqrt_mul (sq_nonneg scale), Real.sqrt_sq hscale.le]
  unfold standardized
  rw [hσ, hcenter m]
  by_cases hs : deviation v = 0
  · simp [hs]
  · simp [hs, hscale.ne', mul_div_mul_left _ _ hscale.ne']

/-- **Positive affine invariance of normalized enrichment.** For `N ≥ 2` rankings on `G`
genes, query set `Q` and `0 < f ≤ 1`, applying the same map `v ↦ scale * v + offset`
to every AUC with `scale > 0` leaves the normalized score unchanged. The transformed score
uses the transformed empirical mean and standard deviation, and is also absent at variance zero. -/
theorem recoveryEnrichment_nes_affine (rank : Fin N → Equiv.Perm (Fin G))
    (Q : Finset (Fin G)) (hN : 2 ≤ N) (f : TopFraction) (m : Fin N)
    {scale : ℝ} (hscale : 0 < scale) (offset : ℝ) :
    let v (j : Fin N) : ℝ := scale * ((recoveryEnrichment rank Q hN f j).2.1 : ℝ) + offset
    let μ := 𝔼 j, v j
    let σ := Real.sqrt (𝔼 j, (v j - μ) ^ 2)
    (recoveryEnrichment rank Q hN f m).2.2.1 =
      if σ = 0 then none else some ((v m - μ) / σ) := by
  exact (standardized_affine (fun j => ((recoveryEnrichment rank Q hN f j).2.1 : ℝ))
    m hscale offset).symm

/-- **Enrichment reporting threshold.** For each of `N ≥ 2` bijective rankings of `G` genes,
query set `Q` and `0 < f ≤ 1`, the report is true exactly for a defined normalized score at
least 3. This criterion makes no false-discovery guarantee. -/
theorem recoveryEnrichment_report_iff (rank : Fin N → Equiv.Perm (Fin G))
    (Q : Finset (Fin G)) (hN : 2 ≤ N) (f : TopFraction) (m : Fin N) :
    (recoveryEnrichment rank Q hN f m).2.2.2 = true ↔
      ∃ z, (recoveryEnrichment rank Q hN f m).2.2.1 = some z ∧ 3 ≤ z := by
  let z := (recoveryEnrichment rank Q hN f m).2.2.1
  change z.any (fun s => decide (3 ≤ s)) = true ↔ ∃ s, z = some s ∧ 3 ≤ s
  cases z <;> simp

end Domains.Biology.Omics.MotifRecoveryEnrichment
