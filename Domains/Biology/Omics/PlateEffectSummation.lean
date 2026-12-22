/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Omics.PlateEffects
public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.HasLaw

/-!
# Plate effect summation

`WantedExt.Biology.PlateEffectSummationWanted.ConditionalIIDNegBinomial` describes the
conditional negative-binomial law of cell counts. The private helper
`WantedExt.Biology.PlateEffectSummationWanted.nb_moments` transfers negative-binomial
moments through a prescribed law.

## Main results

`WantedExt.Biology.PlateEffectSummationWanted.plate_effect_summation` gives within-plate
covariance, independence of plate replicates, normalized expression contrasts, conditional
negative-binomial moments and the obstruction to a common cell scaling factor.

Source: A. T. L. Lun and J. C. Marioni, "Overcoming confounding plate effects in differential
expression analyses of single-cell RNA-seq data", Biostatistics 18 (2017), Sections 2.1 and 3,
https://doi.org/10.1093/biostatistics/kxw055.
-/

@[expose] public section

namespace WantedExt.Biology.PlateEffectSummationWanted

open MeasureTheory ProbabilityTheory
open Domains.Biology.Omics.PlateEffects
open scoped BigOperators Topology

/-- **Conditionally i.i.d. negative-binomial counts.** For a probability measure $P$, real
functions $d$ (the plate effect) and $a$ of the outcome, real-valued counts $Y_j$ of cells $j$, a
finite set $s$ of cells and a real $\varphi$: for $P$-almost every outcome $\omega$, under the
conditional law given $d$, the counts $Y_j$ for $j \in s$ are independent and each has the
negative-binomial law with size $\varphi^{-1}$ and mean $a(\omega)$, with its natural-valued
counts mapped to the reals. For $\varphi > 0$ and $a(\omega) \ge 0$ this is the negative-binomial
law with mean $a(\omega)$ and dispersion $\varphi$; for $\varphi = 0$ the size $\varphi^{-1} = 0$
gives the point mass at $0$. -/
def ConditionalIIDNegBinomial {Ω J : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (d a : Ω → ℝ) (Y : J → Ω → ℝ)
    (s : Finset J) (φ : ℝ) : Prop :=
  ∀ᵐ ω ∂P,
    iIndepFun (fun j : s => Y j) (condExpKernel P (MeasurableSpace.comap d inferInstance) ω) ∧
    ∀ j : s, HasLaw (Y j)
      (Measure.map (fun l : ℕ => (l : ℝ)) (negBinomialMeasure φ⁻¹ (a ω)))
      (condExpKernel P (MeasurableSpace.comap d inferInstance) ω)

private theorem nb_moments {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (a φ : ℝ)
    (ha : 0 ≤ a) (hφ : 0 < φ)
    (hX : HasLaw X (Measure.map (fun l : ℕ => (l : ℝ)) (negBinomialMeasure φ⁻¹ a)) P) :
    MemLp X 2 P ∧ (∫ ω, X ω ∂P) = a ∧ Var[X; P] = a + φ * a ^ 2 := by
  have hsize : 0 < φ⁻¹ := inv_pos.mpr hφ
  have hs := integrable_and_integral_negBinomialMeasure_of_hasSum hsize ha
    (fun l : ℕ => sq_nonneg (l : ℝ)) (hasSum_sq_negBinomialReal hsize ha)
  have hcast : Measurable (fun l : ℕ => (l : ℝ)) := by fun_prop
  have hL : MemLp id 2 (Measure.map (fun l : ℕ => (l : ℝ)) (negBinomialMeasure φ⁻¹ a)) := by
    apply (memLp_map_measure_iff (by fun_prop) hcast.aemeasurable).2
    exact (memLp_two_iff_integrable_sq (by fun_prop)).2 hs.1
  have hLp := hX.memLp hL
  have hmean : (∫ ω, X ω ∂P) = a := by
    rw [hX.integral_eq, integral_map hcast.aemeasurable (by fun_prop)]
    exact integral_negBinomialMeasure hsize ha
  refine ⟨hLp, hmean, ?_⟩
  rw [variance_eq_sub hLp, hmean]
  have hsecond : (∫ ω, X ω ^ 2 ∂P) = a + a ^ 2 / φ⁻¹ + a ^ 2 := by
    rw [show (fun ω => X ω ^ 2) = (fun x : ℝ => x ^ 2) ∘ X from rfl,
      hX.integral_comp (by fun_prop), integral_map hcast.aemeasurable (by fun_prop)]
    exact hs.2
  change (∫ ω, X ω ^ 2 ∂P) - a ^ 2 = a + φ * a ^ 2
  rw [hsecond]
  simp only [div_inv_eq_mul]
  ring

/-- With plate effects of common variance $v > 0$ and positive gene means $\mu_{ig} > 0$ (the
expected count of gene $i$ in group $g$), these effects induce positive within-plate covariance
and invalidate independent-cell variance estimates. Summing cells gives independent plate
replicates with mean $n \mu_{ig}$ and preserves the normalized expression contrast and its null
hypothesis. Conditionally i.i.d. negative-binomial counts of mean $a$ and dispersion
$\varphi > 0$ have conditional variance of the sum, given the plate effect, $n a + n \varphi a^2$
and squared coefficient of variation $\frac{1}{n a} + \frac{\varphi}{n}$, tending to zero.
Unequal effects of two expressed genes cannot both be removed by one factor for their cell.

The gene, group, cell and plate index sets are finite. Each group has a nonempty cell set,
so it has a nonempty plate for the null equivalence. Cells of group $g$ are indexed by a set
$J_g$, allowing different numbers of cells in different groups. With plate membership
$p_g : J_g \to K$ ($K$ the set of plates), the number $n$ on plate $k$ is the number of cells
$j \in J_g$ with $p_g(j) = k$. Counts are natural numbers almost surely. The plate-effect model
`IsPlateEffectModel` supplies the positive, mean-one effects, their independence and finite
second moments, and the conditional first and second moments. Conditioning is on all latent
effects, and the counts are also conditionally independent across genes, groups and cells.
Independent plate-generating noise $U_{gk}$ (one random variable for each group $g$ and plate
$k$, measurable for the ambient σ-algebra) and measurable local count maps $f_{igj}$, with each
count $Y_{igj}$ of gene $i$ in cell $j$ of group $g$ almost surely equal to
$f_{igj}(U_{g, p_g(j)})$, specify independence of the count-generating mechanisms of different
plates, beyond the moment model. Joint independence of the latent plate vectors and cell biases
is explicit. Positive gene means and $v > 0$ are required for strict covariance positivity;
strict underestimation requires two distinct sampled cells on one plate.

The fold change is the logarithm of a ratio of expected normalized counts. Library-size
normalization uses the model's latent bias sum, with integrability of the ratio; arbitrary
estimated library sizes are not specified by this model. The conditional NB clause conditions
on the single plate effect, and its limit is that of the CV formula at fixed conditional mean.
The null is constancy of $\mu_{ig}$ across groups $g$. Real division is totalized at zero;
comparisons of normalized means use nonempty plates, and the NB clause uses nonempty samples.

Source: A. T. L. Lun and J. C. Marioni, "Overcoming confounding plate effects in differential
expression analyses of single-cell RNA-seq data", Biostatistics 18 (2017), Sections 2.1 and 3,
https://doi.org/10.1093/biostatistics/kxw055. The model is that of Section 2.1, which describes
the within-plate dependence qualitatively; Section 3.2 states that the variance of a sum of
i.i.d. negative-binomial counts approaches that of a Poisson distribution. The covariance
$\mu_{ig}^2 v$ and the variance and coefficient-of-variation formulas are computations from the
model. -/
public theorem plate_effect_summation
    {Ω I G K S : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    [Fintype I] [Fintype G] [Fintype K] [DecidableEq K] [MeasurableSpace S]
    (J : G → Type*) [∀ g, Fintype (J g)] [∀ g, Nonempty (J g)]
    [∀ g, DecidableEq (J g)]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (plate : ∀ g, J g → K) (δ : I → G → K → Ω → ℝ) (θ : ∀ g, J g → Ω → ℝ)
    (Y : I → ∀ g, J g → Ω → ℝ) (μ : I → G → ℝ) (v : ℝ)
    (hv : 0 < v) (hμ : ∀ i g, 0 < μ i g)
    (hcount : ∀ i g j, ∀ᵐ ω ∂P, ∃ l : ℕ, Y i g j ω = l)
    (hmodel : ∀ i g, IsPlateEffectModel m P (plate g) (δ i g) (θ g) (Y i g) (μ i g) v)
    (hconditioning : m = MeasurableSpace.comap
      (fun ω => ((fun i g k => δ i g k ω), fun g j => θ g j ω)) inferInstance)
    (hδ : iIndepFun (fun p : G × K => fun ω i => δ i p.1 p.2 ω) P)
    (hθ : iIndepFun (fun p : (Σ g, J g) => θ p.1 p.2) P)
    (hθδ : IndepFun (fun ω i g k => δ i g k ω) (fun ω g j => θ g j ω) P)
    (hind : iCondIndepFun m hm (fun p : I × (Σ g, J g) => Y p.1 p.2.1 p.2.2) P)
    (U : G × K → Ω → S) (hU : ∀ p, Measurable[mΩ] (U p)) (hnoise : iIndepFun U P)
    (f : I → ∀ g, J g → S → ℝ) (hf : ∀ i g j, Measurable (f i g j))
    (hlocal : ∀ i g j, Y i g j =ᵐ[P] fun ω => f i g j (U (g, plate g j) ω)) :
    (∀ i g j, (∫ ω, Y i g j ω ∂P) = μ i g) ∧
    (∀ i g j j', j ≠ j' → plate g j = plate g j' →
      cov[Y i g j, Y i g j'; P] = (μ i g) ^ 2 * v ∧
      0 < cov[Y i g j, Y i g j'; P] ∧ ¬IndepFun (Y i g j) (Y i g j') P) ∧
    (∀ i i' g g' j j', (g, plate g j) ≠ (g', plate g' j') →
      IndepFun (Y i g j) (Y i' g' j') P) ∧
    (∀ i g (s : Finset (J g)) j j', j ∈ s → j' ∈ s → j ≠ j' →
      plate g j = plate g j' →
      (∑ t ∈ s, Var[Y i g t; P]) / (s.card : ℝ) ^ 2 <
        Var[fun ω => (∑ t ∈ s, Y i g t ω) / s.card; P]) ∧
    (∀ i, iIndepFun
      (fun p : G × K => plateSum (plate p.1) (Y i p.1) p.2) P) ∧
    (∀ i g k, (∫ ω, plateSum (plate g) (Y i g) k ω ∂P) =
      (plateCells (plate g) k).card * μ i g) ∧
    (∀ i g k, (plateCells (plate g) k).Nonempty →
      (∫ ω, plateSum (plate g) (Y i g) k ω ∂P) / (plateCells (plate g) k).card = μ i g) ∧
    (∀ i g g' k k' j j', (plateCells (plate g) k).Nonempty →
      (plateCells (plate g') k').Nonempty →
      Real.log (((∫ ω, plateSum (plate g) (Y i g) k ω ∂P) /
          (plateCells (plate g) k).card) /
        ((∫ ω, plateSum (plate g') (Y i g') k' ω ∂P) /
          (plateCells (plate g') k').card)) =
        Real.log ((∫ ω, Y i g j ω ∂P) / (∫ ω, Y i g' j' ω ∂P)) ∧
      Real.log ((∫ ω, Y i g j ω ∂P) / (∫ ω, Y i g' j' ω ∂P)) =
        Real.log (μ i g / μ i g')) ∧
    (∀ i g k, (plateCells (plate g) k).Nonempty →
      Integrable (fun ω => plateSum (plate g) (Y i g) k ω /
        plateSum (plate g) (θ g) k ω) P →
      (∫ ω, plateSum (plate g) (Y i g) k ω / plateSum (plate g) (θ g) k ω ∂P) = μ i g) ∧
    (∀ i g g' k k' j j', (plateCells (plate g) k).Nonempty →
      (plateCells (plate g') k').Nonempty →
      Integrable (fun ω => plateSum (plate g) (Y i g) k ω /
        plateSum (plate g) (θ g) k ω) P →
      Integrable (fun ω => plateSum (plate g') (Y i g') k' ω /
        plateSum (plate g') (θ g') k' ω) P →
      Real.log ((∫ ω, plateSum (plate g) (Y i g) k ω /
          plateSum (plate g) (θ g) k ω ∂P) /
        (∫ ω, plateSum (plate g') (Y i g') k' ω /
          plateSum (plate g') (θ g') k' ω ∂P)) =
        Real.log ((∫ ω, Y i g j ω ∂P) / (∫ ω, Y i g' j' ω ∂P))) ∧
    (∀ i, (∀ g g', μ i g = μ i g') ↔
      ∀ g g' k k', (plateCells (plate g) k).Nonempty →
        (plateCells (plate g') k').Nonempty →
        (∫ ω, plateSum (plate g) (Y i g) k ω ∂P) / (plateCells (plate g) k).card =
          (∫ ω, plateSum (plate g') (Y i g') k' ω ∂P) /
            (plateCells (plate g') k').card) ∧
    (∀ i g k (s : Finset (J g)) (φ : ℝ), s.Nonempty → (∀ j ∈ s, plate g j = k) →
      0 < φ → ConditionalIIDNegBinomial (mΩ := mΩ) P (δ i g k)
        (fun ω => μ i g * δ i g k ω) (Y i g) s φ →
      let md := MeasurableSpace.comap (δ i g k) inferInstance
      ∀ᵐ ω ∂P,
        Var[fun ω => ∑ j ∈ s, Y i g j ω; P | md] ω =
          s.card * (μ i g * δ i g k ω) + s.card * φ * (μ i g * δ i g k ω) ^ 2 ∧
        P[fun ω => ∑ j ∈ s, Y i g j ω | md] ω = s.card * (μ i g * δ i g k ω) ∧
        Var[fun ω => ∑ j ∈ s, Y i g j ω; P | md] ω /
            (P[fun ω => ∑ j ∈ s, Y i g j ω | md] ω) ^ 2 =
          1 / (s.card * (μ i g * δ i g k ω)) + φ / s.card ∧
        (1 < s.card →
          1 / (s.card * (μ i g * δ i g k ω)) + φ / s.card <
            1 / (μ i g * δ i g k ω) + φ) ∧
        Filter.Tendsto (fun n : ℕ => 1 / (n * (μ i g * δ i g k ω)) + φ / n)
          Filter.atTop (𝓝 0)) ∧
    (∀ i i' g j, ∀ᵐ ω ∂P, δ i g (plate g j) ω ≠ δ i' g (plate g j) ω →
      ¬∃ scale : ℝ,
        scale * (δ i g (plate g j) ω * θ g j ω * μ i g) = θ g j ω * μ i g ∧
        scale * (δ i' g (plate g j) ω * θ g j ω * μ i' g) = θ g j ω * μ i' g)
    := by
  classical
  have hnorm (i : I) (g : G) (k : K) (hk : (plateCells (plate g) k).Nonempty) :
      (∫ ω, plateSum (plate g) (Y i g) k ω ∂P) / (plateCells (plate g) k).card = μ i g := by
    have hn : ((plateCells (plate g) k).card : ℝ) ≠ 0 := by
      exact_mod_cast hk.card_pos.ne'
    rw [(hmodel i g).integral_plateSum, mul_div_cancel_left₀ _ hn]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hnorm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i g j => (hmodel i g).integral_count j
  · intro i g j j' hj hp
    exact ⟨(hmodel i g).covariance_count_samePlate hj hp,
      ((hmodel i g).covariance_count_samePlate_pos_iff hv hj hp).2 (hμ i g).ne',
      (hmodel i g).not_indepFun_samePlate (hμ i g).ne' hv.ne' hj hp⟩
  · intro i i' g g' j j' hp
    exact ((hnoise.indepFun hp).comp (hf i g j) (hf i' g' j')).congr
      (hlocal i g j).symm (hlocal i' g' j').symm
  · intro i g s j j' hj hj' hne hp
    have hn : 0 < (s.card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨j, hj⟩)
    have hlt := (hmodel i g).sum_variance_lt_variance_sum_count
      (hμ i g).ne' hv hj hj' hne hp
    have hscale := variance_mul_const ((s.card : ℝ)⁻¹)
      (fun ω => ∑ t ∈ s, Y i g t ω) P
    simp only [← div_eq_mul_inv] at hscale
    rw [hscale]
    simpa only [div_eq_mul_inv, inv_pow] using
      div_lt_div_of_pos_right hlt (sq_pos_of_pos hn)
  · intro i
    have hindep := hnoise.comp
      (fun p : G × K => fun x : S => ∑ j ∈ plateCells (plate p.1) p.2, f i p.1 j x)
      (fun p => Finset.measurable_sum _ fun j _ => hf i p.1 j)
    refine (iIndepFun_congr (fun p : G × K => ?_)).2 hindep
    have hall := ae_all_iff.2 (fun j : plateCells (plate p.1) p.2 => hlocal i p.1 j)
    filter_upwards [hall] with ω hω
    unfold plateSum
    exact Finset.sum_congr rfl fun j hj => by
      simpa only [mem_plateCells.1 hj] using hω ⟨j, hj⟩
  · exact fun i g k => (hmodel i g).integral_plateSum k
  · intro i g g' k k' j j' hk hk'
    exact ⟨(hmodel i g).log_ratio_integral_plateSum (hmodel i g') hk hk' j j', by
      rw [(hmodel i g).integral_count, (hmodel i g').integral_count]⟩
  · exact fun i g k hk hint => (hmodel i g).integral_plateSum_div hk hint
  · intro i g g' k k' j j' hk hk' hint hint'
    exact (hmodel i g).log_ratio_integral_plateSum_div (hmodel i g') hk hk' hint hint' j j'
  · intro i
    constructor
    · intro h g g' k k' hk hk'
      rw [hnorm i g k hk, hnorm i g' k' hk']
      exact h g g'
    · intro h g g'
      let j : J g := Classical.choice inferInstance
      let j' : J g' := Classical.choice inferInstance
      have hk : (plateCells (plate g) (plate g j)).Nonempty := ⟨j, mem_plateCells.2 rfl⟩
      have hk' : (plateCells (plate g') (plate g' j')).Nonempty := ⟨j', mem_plateCells.2 rfl⟩
      simpa only [hnorm i g _ hk, hnorm i g' _ hk'] using h g g' _ _ hk hk'
  · intro i g k s φ hs hplate hφ hnb
    let md := MeasurableSpace.comap (δ i g k) inferInstance
    let Z : Ω → ℝ := fun ω => ∑ j ∈ s, Y i g j ω
    have hmd : md ≤ mΩ := (hmodel i g).measurable_plateEffect k |>.comap_le
    have hZ : MemLp Z 2 P := memLp_finsetSum s fun j _ => (hmodel i g).memLp_count j
    have hce := condExp_ae_eq_integral_condExpKernel (mΩ := mΩ) hmd (hZ.integrable one_le_two)
    have hce2 := condExp_ae_eq_integral_condExpKernel (mΩ := mΩ) hmd hZ.integrable_sq
    have hcv := condVar_ae_eq_condExp_sq_sub_sq_condExp (m₀ := mΩ) hmd hZ
    have hn : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
    obtain ⟨j, hj⟩ := hs
    have hdpos : ∀ᵐ ω ∂P, 0 < δ i g k ω := by
      simpa only [hplate j hj] using (hmodel i g).plateEffect_pos (plate g j)
    filter_upwards [hnb, hdpos, hce, hce2, hcv]
      with ω hnbω hd hceω hce2ω hcvω
    let Q : @Measure Ω mΩ := condExpKernel (mΩ := mΩ) P md ω
    let : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
    have ha : 0 < μ i g * δ i g k ω := mul_pos (hμ i g) hd
    have hmom (j : s) := nb_moments (mΩ := mΩ) Q (Y i g j) (μ i g * δ i g k ω) φ
      ha.le hφ (hnbω.2 j)
    have hZQ : MemLp Z 2 Q := memLp_finsetSum s fun j hj => (hmom ⟨j, hj⟩).1
    have hmean : (∫ ω, Z ω ∂Q) = s.card * (μ i g * δ i g k ω) := by
      rw [integral_finsetSum s fun j hj => ((hmom ⟨j, hj⟩).1).integrable one_le_two]
      rw [Finset.sum_congr rfl (fun j hj => (hmom ⟨j, hj⟩).2.1)]
      simp
    have hvariance : Var[Z; Q] =
        s.card * (μ i g * δ i g k ω) + s.card * φ * (μ i g * δ i g k ω) ^ 2 := by
      have hsum := IndepFun.variance_sum (s := s)
        (fun j hj => (hmom ⟨j, hj⟩).1)
        (fun j hj j' hj' hne => hnbω.1.indepFun
          (show (⟨j, hj⟩ : s) ≠ ⟨j', hj'⟩ from fun h => hne (congrArg Subtype.val h)))
      have hfun : (∑ j ∈ s, Y i g j) = Z := by
        funext ω
        simp [Z]
      rw [hfun] at hsum
      rw [hsum]
      rw [Finset.sum_congr rfl (fun j hj => (hmom ⟨j, hj⟩).2.2)]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    have hcondmean : P[Z | md] ω = s.card * (μ i g * δ i g k ω) := hceω.trans hmean
    have hcondvariance : Var[Z; P | md] ω =
        s.card * (μ i g * δ i g k ω) + s.card * φ * (μ i g * δ i g k ω) ^ 2 := by
      simp only [Pi.sub_apply, Pi.pow_apply] at hcvω
      rw [hcvω]
      change P[fun x => Z x ^ 2 | md] ω - P[Z | md] ω ^ 2 = _
      rw [hce2ω, hceω]
      exact (variance_eq_sub hZQ).symm.trans hvariance
    change Var[Z; P | md] ω = _ ∧ P[Z | md] ω = _ ∧ _
    refine ⟨hcondvariance, hcondmean, ?_, ?_, tendsto_condCV2 _ _⟩
    · rw [hcondvariance, hcondmean]
      field_simp [hn.ne', (hμ i g).ne', hd.ne']
    · intro hn1
      have hn1R : 1 < (s.card : ℝ) := by exact_mod_cast hn1
      have hfactor : 1 / (s.card * (μ i g * δ i g k ω)) + φ / s.card =
          (1 / (μ i g * δ i g k ω) + φ) / s.card := by
        field_simp [hn.ne', (hμ i g).ne', hd.ne']
      rw [hfactor]
      exact (div_lt_iff₀ hn).2 (by
        nlinarith [show 0 < 1 / (μ i g * δ i g k ω) + φ by positivity])
  · intro i i' g j
    filter_upwards [(hmodel i g).plateEffect_pos (plate g j),
      (hmodel i g).cellBias_pos j] with ω hd ht
    intro hne hscale
    exact hne ((exists_cellScale_iff hd.ne' ht.ne' (hμ i g).ne' (hμ i' g).ne').1 hscale)

end WantedExt.Biology.PlateEffectSummationWanted
