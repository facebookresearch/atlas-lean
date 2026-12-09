/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Immunology.HLAReadLikelihood
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Q93 fallback and a likelihood-share second pass for HLA allele typing

Over the read-likelihood model `Domains.Biology.Immunology.HLAReadLikelihood`: the unaligned-pair
fallback is the least probability of any base calls at quality 93, and the second pass weights
shared pairs by their share of the pair likelihood and attains a maximum. `baseLog` is the
base-quality log score of a pair at a candidate; `likelihoodShareWeight` is the candidate's share
of the pair likelihood on pairs aligned to both it and the first allele; `shareLogScore` is the
weighted second-pass score. For a nonempty finite panel of candidates, positive priors and
positive pair likelihoods on every read, `readLikelihood_fallback_and_share_second_pass` gives the
fallback least-probability fact together with a first allele that maximizes the posterior, every
likelihood-share weight after it in `[0, 1]`, and a second allele that maximizes `shareLogScore`
after it.

Source: S. A. Shukla, M. S. Rooney, M. Rajasagi, G. Tiao, P. M. Dixon, M. S. Lawrence et al.,
"Comprehensive analysis of cancer-associated somatic mutations in class I HLA genes",
Nature Biotechnology (2015), Online Methods, "Allele inference",
https://doi.org/10.1038/nbt.3344.
-/

@[expose] public section

open scoped NNReal
open Domains.Biology.Immunology.HLAReadLikelihood
open Domains.Biology.StatisticalGenetics.ReadMixtureContamination

namespace WantedExt.Biology.HLAReadLikelihoodWanted

variable {A : Type*}

/-- The sum of the natural logarithms of the two end likelihoods of a read pair at the reference
bases of its alignment to candidate `a`, and zero when the pair does not align to `a`.

Source: Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
noncomputable def baseLog (r : ReadPair A) (a : A) : ℝ :=
  match r.alignment a with
  | some (x, y) => Real.log (r.left.likelihood x) + Real.log (r.right.likelihood y)
  | none => 0

/-- The weight of a read pair in the second pass for candidate `a` after the first allele `w`:
the share `l_a / (l_a + l_w)` of the candidate's pair likelihood `l_a` when the pair aligns to
both `a` and `w`, and `1` otherwise. Main's `secondWeight` instead uses shares of centered
sequence log gains, as in the POLYSOLVER v1.0 script.

Source: Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
noncomputable def likelihoodShareWeight (run : List ℕ) (r : ReadPair A) (w a : A) : ℝ :=
  if (r.alignment a).isSome && (r.alignment w).isSome then
    pairLikelihood run r a / (pairLikelihood run r a + pairLikelihood run r w)
  else 1

/-- The second-pass score of candidate `a` after the first allele `w`: the log prior of `a`,
plus, over the read pairs, the weighted `baseLog` and the log insert frequency of each pair
aligned to `a`, and the log Q93 fallback `unalignedPenalty` of each pair that does not align.
Only the base-quality log term is weighted.

Source: Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
noncomputable def shareLogScore (prior : A → ℝ) (run : List ℕ) (reads : List (ReadPair A))
    (w a : A) : ℝ :=
  Real.log (prior a) + (reads.map fun r =>
    if (r.alignment a).isSome then
      likelihoodShareWeight run r w a * baseLog r a + Real.log (insertFrequency run r.insertSize)
    else Real.log (unalignedPenalty r.left.length r.right.length)).sum

private theorem em93_ge (ref obs : Fin 4) :
    phredErrorProb 93 / 3 ≤ emission 93 ref obs := by
  have h93 : phredErrorProb 93 ≤ 1 / 10 := by
    calc phredErrorProb 93 ≤ phredErrorProb 10 :=
          strictAnti_phredErrorProb.antitone (by norm_num)
        _ = 1 / 10 := by norm_num [phredErrorProb]
  have hpos := (phredErrorProb_mem_Ioc 93).1
  rw [emission_eq]
  split_ifs
  · linarith
  · exact le_rfl

private theorem prod_em93_ge (n : ℕ) (x b : Fin n → Fin 4) :
    (phredErrorProb 93 / 3) ^ n ≤ ∏ i, emission 93 (x i) (b i) := by
  have hnn : 0 ≤ phredErrorProb 93 / 3 :=
    div_nonneg (phredErrorProb_mem_Ioc 93).1.le (by norm_num)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => hnn)
      (fun i _ => em93_ge (x i) (b i))

private def flip4 : Fin 4 → Fin 4 := fun a => ⟨(a.val + 1) % 4, Nat.mod_lt _ (by norm_num)⟩

private theorem flip4_ne (a : Fin 4) : flip4 a ≠ a := by
  fin_cases a <;> decide

/-- **Q93 fallback and likelihood-share second pass for HLA allele typing.** For ends of lengths
`n` and `m` and any reference bases, the fallback `unalignedPenalty n m = (10^(-9.3)/3)^(n+m)`
is the least probability that `emission` at quality 93 gives to any base calls on both ends.
For a nonempty finite panel of candidates, positive priors and positive pair likelihoods, a
first allele `w` maximizes the posterior; every likelihood-share weight lies in `[0, 1]`; and a
second allele maximizes `shareLogScore` after `w`. Ties are allowed, and the two alleles need
not be distinct.

Source: S. A. Shukla, M. S. Rooney, M. Rajasagi, G. Tiao, P. M. Dixon, M. S. Lawrence et al.,
"Comprehensive analysis of cancer-associated somatic mutations in class I HLA genes",
Nature Biotechnology (2015), Online Methods, "Allele inference",
https://doi.org/10.1038/nbt.3344. -/
public theorem readLikelihood_fallback_and_share_second_pass :
    (∀ (n m : ℕ) (x : Fin n → Fin 4) (y : Fin m → Fin 4),
      IsLeast (Set.range fun b : (Fin n → Fin 4) × (Fin m → Fin 4) =>
        (∏ i, emission 93 (x i) (b.1 i)) * ∏ j, emission 93 (y j) (b.2 j))
        (unalignedPenalty n m)) ∧
    ∀ [Fintype A] [Nonempty A] (prior : A → ℝ) (run : List ℕ) (reads : List (ReadPair A)),
      (∀ a, 0 < prior a) → (∀ a, ∀ r ∈ reads, 0 < pairLikelihood run r a) →
      ∃ w : A, IsMaxOn (posterior prior run reads) Set.univ w ∧
        (∀ a, ∀ r ∈ reads, likelihoodShareWeight run r w a ∈ Set.Icc 0 1) ∧
        ∃ v : A, IsMaxOn (shareLogScore prior run reads w) Set.univ v
    := by
  refine ⟨?_, ?_⟩
  · intro n m x y
    have e1 : ∀ i, emission 93 (x i) (flip4 (x i)) = phredErrorProb 93 / 3 := by
      intro i
      rw [emission_eq, ite_eq_right (flip4_ne (x i))]
    have e2 : ∀ j, emission 93 (y j) (flip4 (y j)) = phredErrorProb 93 / 3 := by
      intro j
      rw [emission_eq, ite_eq_right (flip4_ne (y j))]
    have p1 : (∏ i, emission 93 (x i) (flip4 (x i))) = (phredErrorProb 93 / 3) ^ n := by
      simp only [e1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have p2 : (∏ j, emission 93 (y j) (flip4 (y j))) = (phredErrorProb 93 / 3) ^ m := by
      simp only [e2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hval : unalignedPenalty n m =
        (∏ i, emission 93 (x i) (flip4 (x i))) * ∏ j, emission 93 (y j) (flip4 (y j)) := by
      rw [unalignedPenalty, pow_add, p1, p2]
    constructor
    · rw [hval]
      exact Set.mem_range_self ((fun i => flip4 (x i)), (fun j => flip4 (y j)))
    · intro v hv
      obtain ⟨b, rfl⟩ := hv
      change unalignedPenalty n m ≤
        (∏ i, emission 93 (x i) (b.1 i)) * ∏ j, emission 93 (y j) (b.2 j)
      have hnn : 0 ≤ phredErrorProb 93 / 3 :=
        div_nonneg (phredErrorProb_mem_Ioc 93).1.le (by norm_num)
      rw [unalignedPenalty, pow_add]
      exact mul_le_mul (prod_em93_ge n x b.1) (prod_em93_ge m y b.2) (pow_nonneg hnn _)
        (Finset.prod_nonneg fun i _ => emission_nonneg 93 (x i) (b.1 i))
  · intro _ _ prior run reads _hp hr
    obtain ⟨w, _, hw⟩ := Finset.univ.exists_max_image (posterior prior run reads)
      Finset.univ_nonempty
    refine ⟨w, isMaxOn_iff.mpr fun a _ => hw a (Finset.mem_univ a), ?_, ?_⟩
    · intro a r hr'
      have hla := hr a r hr'
      have hlw := hr w r hr'
      unfold likelihoodShareWeight
      split
      · exact ⟨div_nonneg hla.le (add_nonneg hla.le hlw.le),
          div_le_one_of_le₀ (le_add_of_nonneg_right hlw.le) (add_nonneg hla.le hlw.le)⟩
      · exact ⟨zero_le_one, le_rfl⟩
    · obtain ⟨v, _, hv⟩ := Finset.univ.exists_max_image (shareLogScore prior run reads w)
        Finset.univ_nonempty
      exact ⟨v, isMaxOn_iff.mpr fun a _ => hv a (Finset.mem_univ a)⟩

end WantedExt.Biology.HLAReadLikelihoodWanted
