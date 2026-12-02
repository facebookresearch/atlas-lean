/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.KruskalWallis
public import MathlibExt.Probability.Statistics.Nonparametric.RankFreeness
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# Distribution-freeness of the Kruskal–Wallis statistic

The already proved uniform rank-vector law is pushed forward to the
Kruskal–Wallis statistic. No assumptions on sample sizes are needed for this
distributional identity; in particular it includes the empty sample.

## References

* W. H. Kruskal and W. A. Wallis, "Use of ranks in one-criterion variance
  analysis", J. Amer. Statist. Assoc. 47 (1952), 583–621, Section 1.
* W. H. Kruskal, "A nonparametric test for the several sample problem",
  Ann. Math. Statist. 23 (1952), 525–540, p. 525.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.Measurement (sampleRank)

namespace MathlibExt.Probability.Statistics.KruskalWallis

open WantedExt.Probability.Statistics.KruskalWallisWanted

private theorem permVec_injective' {N : ℕ} :
    Function.Injective (@ProbabilityTheory.permVec N) := by
  intro σ τ h
  ext k
  have hk := congrFun h k
  simp only [ProbabilityTheory.permVec] at hk
  omega

private theorem rankLaw_image_real {N : ℕ} (s : Finset (Equiv.Perm (Fin N))) :
    (ProbabilityTheory.rankLaw N).real (s.image ProbabilityTheory.permVec) =
      (s.card : ℝ) / N.factorial := by
  classical
  have hfilter :
      (Finset.univ.image (@ProbabilityTheory.permVec N)).filter
        (fun r => r ∈ s.image ProbabilityTheory.permVec) = s.image ProbabilityTheory.permVec := by
    ext r
    simp only [Finset.mem_filter]
    constructor
    · exact And.right
    · intro hr
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hr
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ σ),
        Finset.mem_image_of_mem _ hσ⟩
  simp only [measureReal_def, ProbabilityTheory.rankLaw, Measure.uniformOfFinset_apply,
    Finset.mem_coe, hfilter, Finset.card_image_of_injective _ permVec_injective',
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ENNReal.toReal_div,
    ENNReal.toReal_natCast]

/-- **Distribution-freeness.** Let `μ`
be a probability measure, `X_1, …, X_N : Ω → ℝ` independent measurable random variables with a
common law (`X_k` and `X_l` have the same law for all `k, l`) that has no atoms, and `g` an
assignment of the `N` positions to `C` samples. For every real `h`, the probability that the
ranks `sampleRank (fun j => X_j) k = 1 + #{j | X_j < X_k}` are `σ k + 1` for a permutation `σ` of
`Fin N` whose Kruskal–Wallis statistic is
`h` equals the number of permutations `σ` with `H(σ) = h`, divided by `N!`. (The ranks form a
permutation almost surely, so this is the law of `H` of the sample ranks.)

Sources: W. H. Kruskal and W. A. Wallis, "Use of ranks in one-criterion variance analysis", J. Amer.
Statist. Assoc. 47 (1952) 583–621, Section 1; W. H. Kruskal, "A nonparametric test for the several
sample problem", Ann. Math. Statist. 23 (1952) 525–540, p. 525. -/
public theorem kruskalWallis_distributionFree {C N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin N → Ω → ℝ) (hX : ∀ k, Measurable (X k))
    (hind : iIndepFun X μ) (hid : ∀ k l, μ.map (X k) = μ.map (X l))
    (hcont : ∀ k, NoAtoms (μ.map (X k))) (g : Fin N → Fin C) (h : ℝ) :
    μ.real {ω | ∃ σ : Equiv.Perm (Fin N), (∀ k, (σ k : ℕ) + 1 = sampleRank (fun j => X j ω) k) ∧
        kruskalWallis g σ = h} =
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin N) => kruskalWallis g σ = h).card : ℝ) /
        N.factorial := by
  classical
  by_cases hN : N = 0
  · subst N
    by_cases hh : (-3 : ℝ) = h <;> simp [kruskalWallis, rankSum, hh]
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    let k₀ : Fin N := ⟨0, hNpos⟩
    let ν := μ.map (X k₀)
    have : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
    have hlaw : ∀ k, HasLaw (X k) ν μ := fun k =>
      ⟨(hX k).aemeasurable, hid k k₀⟩
    have hAtom (x : ℝ) : ν {x} = 0 := by
      by_contra hne
      exact (hcont k₀).not_isAtom {x}
        (Measure.isAtom_singleton_iff.mpr (pos_iff_ne_zero.mpr hne))
    have hRanks := sampleRank_uniform_of_nonatomic hind ν hlaw hAtom
    let s := Finset.univ.filter fun σ : Equiv.Perm (Fin N) => kruskalWallis g σ = h
    have hevent :
        {ω | ∃ σ : Equiv.Perm (Fin N),
            (∀ k, (σ k : ℕ) + 1 = sampleRank (fun j => X j ω) k) ∧ kruskalWallis g σ = h} =
          {ω | sampleRank (fun j => X j ω) ∈ s.image ProbabilityTheory.permVec} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.mem_image, s, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨σ, hr, hh⟩
        exact ⟨σ, hh, funext hr⟩
      · rintro ⟨σ, hh, hr⟩
        exact ⟨σ, congrFun hr, hh⟩
    rw [hevent]
    have hset : {r : Fin N → ℕ | r ∈ s.image ProbabilityTheory.permVec} =
        (s.image ProbabilityTheory.permVec : Set (Fin N → ℕ)) := by
      ext r
      simp
    have hm := hRanks.measureReal_eq (p := fun r => r ∈ s.image ProbabilityTheory.permVec)
      (by rw [hset]; exact (s.image ProbabilityTheory.permVec).measurableSet)
    refine hm.trans ?_
    rw [hset]
    exact rankLaw_image_real s

end MathlibExt.Probability.Statistics.KruskalWallis
