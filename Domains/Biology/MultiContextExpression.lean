/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.CochranIndependence

/-!
# Between- and within-individual decomposition of multi-context expression

This module proves `between_within_decomposition`: for a gene measured on a complete finite
nonempty individual-by-context array with each context centered and scaled over individuals, the
context mean (`shared`) and its residual (`specific`) decompose expression, have zero individual
residual sums, are orthogonal as arrays, and split the total sum of squares into between- and
within-individual contributions. It also identifies the shared effect `β + meanEffect γ` and the
specific effect `γ c - meanEffect γ` of the `geneticExpression` model, their invariance under
shifting `β` and `γ`, and the specific-noise variance under exchangeable within-individual noise.

## References

* M. Thompson et al., "Multi-context genetic modeling of transcriptional regulation resolves
  novel disease loci", Nature Communications 13 (2022), 5704, Methods, "An overview of the
  CONTENT model", Equations (1)–(3), "Decomposing multilevel data", Equations (4)–(5), and "A
  formal description of CONTENT", https://doi.org/10.1038/s41467-022-33212-0. The source does not
  print the zero individual residual sums, the sum-of-squares split, the model identities, the
  shift statement or the specific-noise variance.
-/

@[expose] public section

namespace WantedExt.Biology.MultiContextExpressionWanted

open MeasureTheory ProbabilityTheory

/-- The context mean for each individual, grouping the complete observation array by individual. -/
noncomputable def shared {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I]
    (E : I × C → ℝ) : I → ℝ :=
  groupMean Prod.fst E

/-- Expression remaining after subtracting the individual's context mean. -/
noncomputable def specific {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I]
    (E : I × C → ℝ) (p : I × C) : ℝ :=
  E p - shared E p.1

/-- Coordinatewise context mean of the context-specific genetic effect vectors. -/
noncomputable def meanEffect {C K : Type*} [Fintype C] (γ : C → K → ℝ) : K → ℝ :=
  fun k => groupMean (fun _ : C => ()) (fun c => γ c k) ()

/-- Expression of individual `i` in context `c` under the shared-effect, context-effect and noise
model, `g_i ⬝ β + g_i ⬝ γ_c + ε_ic`, for one gene and one realization: the shared and
context-specific effect vectors enter through dot products with the genotype vector `g_i`, and the
noise is added. -/
def geneticExpression {I C K : Type*} [Fintype K] (g : I → K → ℝ)
    (β : K → ℝ) (γ : C → K → ℝ) (ε : I × C → ℝ) (p : I × C) : ℝ :=
  dotProduct (g p.1) β + dotProduct (g p.1) (γ p.2) + ε p

/-- Summing `E` over the fiber of `Prod.fst` above `i` is summing over contexts. -/
private theorem sum_fiber_fst {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C]
    (E : I × C → ℝ) (i : I) : (∑ p with p.1 = i, E p) = ∑ c, E (i, c) := by
  rw [Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  dsimp only
  have hinner : ∀ i' : I, (∑ c, (if i' = i then E (i', c) else 0)) =
      if i' = i then ∑ c, E (i', c) else 0 := by
    intro i'
    split_ifs with h <;> simp [h]
  simp only [hinner]
  rw [Fintype.sum_ite_eq']

/-- The fiber of `Prod.fst` above `i` has cardinality `C`. -/
private theorem card_fiber_fst {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C]
    (i : I) : ((Finset.filter (fun p : I × C => p.1 = i) Finset.univ).card : ℝ) =
      (Fintype.card C : ℝ) := by
  have hcard : (Finset.filter (fun p : I × C => p.1 = i) Finset.univ).card =
      Fintype.card C := by
    rw [Finset.card_filter]
    rw [Fintype.sum_prod_type]
    dsimp only
    have hinner : ∀ i' : I, (∑ c : C, (if i' = i then (1 : ℕ) else 0)) =
        if i' = i then Fintype.card C else 0 := by
      intro i'
      by_cases h : i' = i
      · subst h
        simp
      · simp [h]
    simp only [hinner]
    rw [Fintype.sum_ite_eq']
  exact_mod_cast hcard

/-- The coordinatewise context mean is the average over contexts. -/
private theorem meanEffect_eq {C K : Type*} [Fintype C] (γ' : C → K → ℝ) (k : K) :
    meanEffect γ' k = (∑ c, γ' c k) / (Fintype.card C : ℝ) := by
  simp [meanEffect, groupMean]

/-- Fix a gene measured on a complete finite nonempty individual-by-context array. Each
context is centered and scaled over individuals. Then the expression has zero grand mean, and
the context mean and its residual decompose expression, have zero individual residual sums, are
orthogonal as arrays, and split the total sum of squares into between- and within-individual
contributions.

For the generative model `geneticExpression`, with each individual's noise vector independent
of their genotype vector, the shared genetic effect is `β + meanEffect γ`, and the specific
effect is `γ c - meanEffect γ`; the noise is respectively its context mean and its residual.
Shifting `β` by any vector and every `γ c` by its negative preserves the model and these
deviations, so the context-specific label identifies deviations rather than an absolute
allocation between shared and context effects. This does not assert statistical identification
of effect coordinates without assumptions on the genotype design.

For exchangeable within-individual noise with common positive finite variance `σ2` and
off-diagonal Pearson correlation `ρ` (the covariance of two distinct contexts divided by the
product of their standard deviations), the off-diagonal covariance is `σ2 * ρ` and the specific
noise variance is
`σ2 * (1 - ρ) * (1 - 1 / C)`, a nonincreasing function of `ρ`. Square integrability and a
probability measure make variance finite; positive variance is the domain condition for Pearson
correlation. A single context is allowed and gives zero residual variance. Sample normalization
is imposed on the observed array, while the model identities hold for every realization.

Source: M. Thompson et al., "Multi-context genetic modeling of transcriptional regulation
resolves novel disease loci", Nature Communications 13 (2022), 5704, Methods, "An overview of
the CONTENT model", Equations (1)–(3), "Decomposing multilevel data", Equations (4)–(5), and "A
formal description of CONTENT", https://doi.org/10.1038/s41467-022-33212-0. The source does not
print the zero individual residual sums, the sum-of-squares split, the model identities, the
shift statement or the specific-noise variance. -/
public theorem between_within_decomposition
    {I C : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype C] [Nonempty C] (E : I × C → ℝ)
    (hcenter : ∀ c, (∑ i, E (i, c)) / (Fintype.card I : ℝ) = 0)
    (hscale : ∀ c, (∑ i, E (i, c) ^ 2) / (Fintype.card I : ℝ) = 1) :
    (∀ i, shared E i = (∑ c, E (i, c)) / (Fintype.card C : ℝ)) ∧
    (∀ p, E p = shared E p.1 + specific E p) ∧
    (∑ p, E p) / ((Fintype.card I : ℝ) * (Fintype.card C : ℝ)) = 0 ∧
    (∀ i, ∑ c, specific E (i, c) = 0) ∧
    dotProduct (fun p : I × C => shared E p.1) (specific E) = 0 ∧
    (∑ p, E p ^ 2) =
      (Fintype.card C : ℝ) * (∑ i, shared E i ^ 2) + (∑ p, specific E p ^ 2) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (K : Type*) [Fintype K] (g : Ω → I → K → ℝ) (β : K → ℝ)
      (γ : C → K → ℝ) (ε : Ω → I × C → ℝ)
      (hgenotype : ∀ i, AEMeasurable (fun ω => g ω i) μ)
      (hnoise : ∀ i, AEMeasurable (fun ω c => ε ω (i, c)) μ)
      (hindep : ∀ i, IndepFun (fun ω c => ε ω (i, c)) (fun ω => g ω i) μ),
      (∀ k, meanEffect γ k = (∑ c, γ c k) / (Fintype.card C : ℝ)) ∧
      (∀ ω i, shared (geneticExpression (g ω) β γ (ε ω)) i =
        dotProduct (g ω i) (β + meanEffect γ) + shared (ε ω) i) ∧
      (∀ ω i c, specific (geneticExpression (g ω) β γ (ε ω)) (i, c) =
        dotProduct (g ω i) (γ c - meanEffect γ) + specific (ε ω) (i, c)) ∧
      (∀ δ : K → ℝ,
        (∀ ω, geneticExpression (g ω) (β + δ) (fun c => γ c - δ) (ε ω) =
          geneticExpression (g ω) β γ (ε ω)) ∧
        (∀ c, (γ c - δ) - meanEffect (fun c => γ c - δ) = γ c - meanEffect γ)) ∧
      (∀ (σ2 ρ : ℝ) (hvariance_pos : 0 < σ2)
        (hL2 : ∀ i c, MemLp (fun ω => ε ω (i, c)) 2 μ)
        (hexchangeable : ∀ i (π : Equiv.Perm C),
          IdentDistrib (fun ω c => ε ω (i, c)) (fun ω c => ε ω (i, π c)) μ μ)
        (hvariance : ∀ i c, variance (fun ω => ε ω (i, c)) μ = σ2)
        (hcorrelation : ∀ i c c', c ≠ c' →
          covariance (fun ω => ε ω (i, c)) (fun ω => ε ω (i, c')) μ /
            (Real.sqrt (variance (fun ω => ε ω (i, c)) μ) *
              Real.sqrt (variance (fun ω => ε ω (i, c')) μ)) = ρ),
        (∀ i c c', c ≠ c' →
          covariance (fun ω => ε ω (i, c)) (fun ω => ε ω (i, c')) μ = σ2 * ρ) ∧
        (∀ i c, variance (fun ω => specific (ε ω) (i, c)) μ =
          σ2 * (1 - ρ) * (1 - 1 / (Fintype.card C : ℝ))) ∧
        Antitone (fun r : ℝ => σ2 * (1 - r) * (1 - 1 / (Fintype.card C : ℝ)))))
    := by
  -- The fixed statement carries `hscale`, unused below; keep it referenced for the linter.
  have _ := hscale
  have hcardI : (0 : ℝ) < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcardC : (0 : ℝ) < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos
  have hC0 : (Fintype.card C : ℝ) ≠ 0 := ne_of_gt hcardC
  have hshared : ∀ (F : I × C → ℝ) (i : I),
      shared F i = (∑ c, F (i, c)) / (Fintype.card C : ℝ) := by
    intro F i
    simp only [shared, groupMean]
    change (∑ p with p.1 = i, F p) /
        ((Finset.filter (fun p : I × C => p.1 = i) Finset.univ).card : ℝ) =
        (∑ c, F (i, c)) / (Fintype.card C : ℝ)
    rw [sum_fiber_fst F i, card_fiber_fst i]
  have hdecomp : ∀ p, E p = shared E p.1 + specific E p := by
    intro p
    simp only [specific]
    ring
  have hgrand : (∑ p, E p) / ((Fintype.card I : ℝ) * (Fintype.card C : ℝ)) = 0 := by
    have hsum0 : ∀ c, ∑ i, E (i, c) = 0 := by
      intro c
      have h := hcenter c
      rw [div_eq_zero_iff] at h
      rcases h with h | h
      · exact h
      · exact absurd h (ne_of_gt hcardI)
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [hsum0]
  have hresid : ∀ i, ∑ c, specific E (i, c) = 0 := by
    intro i
    simp only [specific]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ]
    rw [hshared E i, nsmul_eq_mul]
    field_simp
    ring
  have horth : dotProduct (fun p : I × C => shared E p.1) (specific E) = 0 := by
    change (∑ p : I × C, shared E p.1 * specific E p) = 0
    rw [Fintype.sum_prod_type]
    dsimp only
    simp only [← Finset.mul_sum, hresid, mul_zero, Finset.sum_const_zero]
  have hsos : (∑ p, E p ^ 2) = (Fintype.card C : ℝ) * (∑ i, shared E i ^ 2) +
      (∑ p, specific E p ^ 2) := by
    have hsq : ∀ p, E p ^ 2 = shared E p.1 ^ 2 + 2 * (shared E p.1 * specific E p) +
        specific E p ^ 2 := by
      intro p
      rw [hdecomp p]
      ring
    simp only [hsq]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hA : (∑ p : I × C, shared E p.1 ^ 2) =
        (Fintype.card C : ℝ) * (∑ i, shared E i ^ 2) := by
      rw [Fintype.sum_prod_type]
      dsimp only
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hB : (∑ p : I × C, 2 * (shared E p.1 * specific E p)) = 0 := by
      rw [← Finset.mul_sum]
      have h0 : (∑ p : I × C, shared E p.1 * specific E p) = 0 := horth
      rw [h0, mul_zero]
    rw [hA, hB, add_zero]
  refine ⟨hshared E, hdecomp, hgrand, hresid, horth, hsos, ?_⟩
  intro Ω _ μ _ K _ g β γ ε _hgenotype _hnoise _hindep
  have hm : ∀ k, meanEffect γ k = (∑ c, γ c k) / (Fintype.card C : ℝ) := meanEffect_eq γ
  have hsm : ∀ ω i, shared (geneticExpression (g ω) β γ (ε ω)) i =
      dotProduct (g ω i) (β + meanEffect γ) + shared (ε ω) i := by
    intro ω i
    simp only [hshared]
    simp only [geneticExpression]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_div, add_div]
    have hA : (∑ c : C, dotProduct (g ω i) β) / (Fintype.card C : ℝ) =
        dotProduct (g ω i) β := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hC0]
    have hB : (∑ c : C, dotProduct (g ω i) (γ c)) / (Fintype.card C : ℝ) =
        dotProduct (g ω i) (meanEffect γ) := by
      have hme : ∀ k, meanEffect γ k = (∑ c, γ c k) / (Fintype.card C : ℝ) :=
        meanEffect_eq γ
      change (∑ c, dotProduct (g ω i) (γ c)) / (Fintype.card C : ℝ) =
        ∑ k, (g ω i) k * meanEffect γ k
      simp only [hme, ← mul_div_assoc, ← Finset.sum_div]
      congr 1
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rfl
    rw [hA, hB, dotProduct_add]
  have hsp : ∀ ω i c, specific (geneticExpression (g ω) β γ (ε ω)) (i, c) =
      dotProduct (g ω i) (γ c - meanEffect γ) + specific (ε ω) (i, c) := by
    intro ω i c
    simp only [specific, geneticExpression]
    rw [hsm ω i, dotProduct_add, dotProduct_sub]
    ring
  have hsh : ∀ δ : K → ℝ,
      (∀ ω, geneticExpression (g ω) (β + δ) (fun c => γ c - δ) (ε ω) =
        geneticExpression (g ω) β γ (ε ω)) ∧
      (∀ c, (γ c - δ) - meanEffect (fun c => γ c - δ) = γ c - meanEffect γ) := by
    intro δ
    constructor
    · intro ω
      funext p
      simp only [geneticExpression]
      rw [dotProduct_add, dotProduct_sub]
      ring
    · intro c
      have hme : meanEffect (fun c => γ c - δ) = meanEffect γ - δ := by
        funext k
        simp only [meanEffect_eq, Pi.sub_apply]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
      rw [hme]
      ext k
      simp only [Pi.sub_apply]
      ring
  have hv : ∀ (σ2 ρ : ℝ) (hvariance_pos : 0 < σ2)
      (hL2 : ∀ i c, MemLp (fun ω => ε ω (i, c)) 2 μ)
      (hexchangeable : ∀ i (π : Equiv.Perm C),
        IdentDistrib (fun ω c => ε ω (i, c)) (fun ω c => ε ω (i, π c)) μ μ)
      (hvariance : ∀ i c, variance (fun ω => ε ω (i, c)) μ = σ2)
      (hcorrelation : ∀ i c c', c ≠ c' →
        covariance (fun ω => ε ω (i, c)) (fun ω => ε ω (i, c')) μ /
          (Real.sqrt (variance (fun ω => ε ω (i, c)) μ) *
            Real.sqrt (variance (fun ω => ε ω (i, c')) μ)) = ρ),
      (∀ i c c', c ≠ c' →
        covariance (fun ω => ε ω (i, c)) (fun ω => ε ω (i, c')) μ = σ2 * ρ) ∧
      (∀ i c, variance (fun ω => specific (ε ω) (i, c)) μ =
        σ2 * (1 - ρ) * (1 - 1 / (Fintype.card C : ℝ))) ∧
      Antitone (fun r : ℝ => σ2 * (1 - r) * (1 - 1 / (Fintype.card C : ℝ))) := by
    intro σ2 ρ hvariance_pos hL2 _hexchangeable hvariance hcorrelation
    have hσ2 : σ2 ≠ 0 := ne_of_gt hvariance_pos
    have hoff : ∀ i c₁ c₂, c₁ ≠ c₂ → covariance (fun ω => ε ω (i, c₁))
        (fun ω => ε ω (i, c₂)) μ = σ2 * ρ := by
      intro i c₁ c₂ hne
      have hρ := hcorrelation i c₁ c₂ hne
      simp only [hvariance] at hρ
      rw [Real.mul_self_sqrt (le_of_lt hvariance_pos)] at hρ
      have h2 := (div_eq_iff hσ2).mp hρ
      rw [h2]
      ring
    have hvarc : ∀ i c, variance (fun ω => specific (ε ω) (i, c)) μ =
        σ2 * (1 - ρ) * (1 - 1 / (Fintype.card C : ℝ)) := by
      intro i c
      classical
      have hX : (fun ω => specific (ε ω) (i, c)) = fun ω => ε ω (i, c) -
          (∑ c', ε ω (i, c')) / (Fintype.card C : ℝ) := by
        funext ω
        simp only [specific]
        rw [hshared (ε ω) i]
      rw [hX]
      have hmemE : MemLp (fun ω => ε ω (i, c)) 2 μ := hL2 i c
      have hmemS : MemLp (fun ω => ∑ c', ε ω (i, c')) 2 μ :=
        memLp_finsetSum Finset.univ (fun c' _ => hL2 i c')
      have hmemD : MemLp (fun ω => (∑ c', ε ω (i, c')) / (Fintype.card C : ℝ)) 2 μ := by
        simpa [div_eq_inv_mul] using hmemS.const_mul (Fintype.card C : ℝ)⁻¹
      have hmemX : MemLp (fun ω => ε ω (i, c) - (∑ c', ε ω (i, c')) /
          (Fintype.card C : ℝ)) 2 μ := MemLp.sub hmemE hmemD
      have hvar : variance (fun ω => ε ω (i, c) - (∑ c', ε ω (i, c')) /
          (Fintype.card C : ℝ)) μ = covariance (fun ω => ε ω (i, c) -
          (∑ c', ε ω (i, c')) / (Fintype.card C : ℝ)) (fun ω => ε ω (i, c) -
          (∑ c', ε ω (i, c')) / (Fintype.card C : ℝ)) μ :=
        (covariance_self hmemX.aemeasurable).symm
      rw [hvar, covariance_fun_sub_left hmemE hmemD hmemX,
        covariance_fun_sub_right hmemE hmemE hmemD,
        covariance_fun_sub_right hmemD hmemE hmemD]
      have hdiag : covariance (fun ω => ε ω (i, c)) (fun ω => ε ω (i, c)) μ = σ2 := by
        rw [covariance_self hmemE.aemeasurable]
        exact hvariance i c
      have hrow : covariance (fun ω => ε ω (i, c)) (fun ω => ∑ c', ε ω (i, c')) μ =
          (Fintype.card C : ℝ) * (σ2 * ρ) + (σ2 - σ2 * ρ) := by
        rw [covariance_fun_sum_right' (fun c' _ => hL2 i c') hmemE]
        have hpt : ∀ c' : C, covariance (fun ω => ε ω (i, c)) (fun ω => ε ω (i, c')) μ =
            σ2 * ρ + (if c' = c then (σ2 - σ2 * ρ) else 0) := by
          intro c'
          split_ifs with h
          · subst h
            rw [hdiag]
            ring
          · rw [hoff i c c' (Ne.symm h)]
            ring
        simp only [hpt]
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.sum_ite_eq']
      have hrowS : covariance (fun ω => ∑ c', ε ω (i, c')) (fun ω => ε ω (i, c)) μ =
          (Fintype.card C : ℝ) * (σ2 * ρ) + (σ2 - σ2 * ρ) := by
        rw [covariance_comm]
        exact hrow
      have htot : covariance (fun ω => ∑ c', ε ω (i, c'))
          (fun ω => ∑ c'', ε ω (i, c'')) μ = (Fintype.card C : ℝ) *
          ((Fintype.card C : ℝ) * (σ2 * ρ) + (σ2 - σ2 * ρ)) := by
        rw [covariance_fun_sum_left' (fun c' _ => hL2 i c') hmemS]
        have hpt : ∀ c' : C, covariance (fun ω => ε ω (i, c'))
            (fun ω => ∑ c'', ε ω (i, c'')) μ =
            (Fintype.card C : ℝ) * (σ2 * ρ) + (σ2 - σ2 * ρ) := by
          intro c'
          rw [covariance_fun_sum_right' (fun c'' _ => hL2 i c'') (hL2 i c')]
          have hpt2 : ∀ c'' : C, covariance (fun ω => ε ω (i, c'))
              (fun ω => ε ω (i, c'')) μ =
              σ2 * ρ + (if c'' = c' then (σ2 - σ2 * ρ) else 0) := by
            intro c''
            split_ifs with h
            · rw [h]
              rw [covariance_self (hL2 i c').aemeasurable, hvariance i c']
              ring
            · rw [hoff i c' c'' (Ne.symm h)]
              ring
          simp only [hpt2]
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.sum_ite_eq']
        simp only [hpt]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [covariance_fun_div_right, covariance_fun_div_left]
      rw [covariance_fun_div_left, covariance_fun_div_right]
      rw [hdiag, hrow, hrowS, htot]
      field_simp
      ring
    have hanti : Antitone (fun r : ℝ => σ2 * (1 - r) * (1 - 1 / (Fintype.card C : ℝ))) := by
      intro a b hab
      change σ2 * (1 - b) * (1 - 1 / (Fintype.card C : ℝ)) ≤
        σ2 * (1 - a) * (1 - 1 / (Fintype.card C : ℝ))
      have h1 : (1 : ℝ) - b ≤ 1 - a := sub_le_sub_left hab 1
      have h2 : σ2 * (1 - b) ≤ σ2 * (1 - a) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hvariance_pos)
      have hC1 : (1 : ℝ) ≤ (Fintype.card C : ℝ) := by
        have h1C : 1 ≤ Fintype.card C := Fintype.card_pos
        exact_mod_cast h1C
      have h3 : (0 : ℝ) ≤ 1 - 1 / (Fintype.card C : ℝ) := by
        have hle : 1 / (Fintype.card C : ℝ) ≤ 1 := (div_le_one hcardC).mpr hC1
        linarith
      exact mul_le_mul_of_nonneg_right h2 h3
    exact ⟨hoff, hvarc, hanti⟩
  exact ⟨hm, hsm, hsp, hsh, hv⟩

end WantedExt.Biology.MultiContextExpressionWanted
