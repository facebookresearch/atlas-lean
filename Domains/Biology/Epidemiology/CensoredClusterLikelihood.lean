/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.Superspreading
public import MathlibExt.Probability.BranchingProcess.TotalProgeny
public import Mathlib.Probability.HasLaw
public import Mathlib.Data.ENat.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.Order.Polynomial

/-!
# Censored cluster-size likelihood

The total size of a cluster is observed either exactly or through a lower bound. The
Otter–Dwass identity reduces each exact-size probability to a convolution of offspring
masses. Independence across locations then gives the likelihood of a mixture of exact and
censored observations. The lower-tail complement retains the mass at infinite total size.

## References

* [A. Endo et al., *Estimating the overdispersion in COVID-19 transmission using outbreak sizes
  outside China* (Methods, Model)][endo2020overdispersion] gives the likelihood.
* Background on the offspring model: [S. Blumberg and J. O. Lloyd-Smith, *Inference of R₀ and
  transmission heterogeneity from the size distribution of stuttering chains* (Methods, Offspring
  distribution)][blumberg2013stuttering]. The pointwise Poisson limit below is derived from the
  finite first-passage weights.
-/

namespace WantedExt.Biology.CensoredClusterLikelihoodWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Biology.Epidemiology.Superspreading
open MathlibExt.Probability.GaltonWatson
open scoped BigOperators

@[expose] public section

/-- The finite cluster-size formula for negative-binomial offspring of mean `R₀` and
dispersion `k`, with `s` imported cases and total size `x`: for `x ≥ s` it is
$\frac{ks}{kx+x-s}\binom{kx+x-s}{x-s}\frac{(R_0/k)^{x-s}}{(1+R_0/k)^{kx+x-s}}$,
with the generalized binomial coefficient (real upper argument), and it is `0` for `x < s`.
Read as the probability that a cluster started by `s` cases has total size `x`, founders
included, it requires `R₀ ≥ 0`, `k > 0`, and `s ≥ 1`. -/
noncomputable def nbClusterPmf (R₀ k : ℝ) (s x : ℕ) : ℝ :=
  if s ≤ x then
    k * s / (k * x + x - s) * Ring.choose (k * x + x - s) (x - s) *
      (R₀ / k) ^ (x - s) / (1 + R₀ / k) ^ (k * x + x - s)
  else 0

end

open Finset

-- Multiplication of the mass generating series adds shapes at a common success probability.
private theorem sum_tuple_nb {p : ℝ} (hp : 0 < p) (k : ℝ) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ∑ a ∈ Finset.Nat.antidiagonalTuple n m, ∏ j, negBinomialPMF k p (a j) =
      negBinomialPMF (k * n) p m := by
  classical
  let F (r : ℝ) := PowerSeries.mk (negBinomialPMF r p)
  have hpow : F k ^ n = F (k * n) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n _ ih =>
      ext d
      simpa [pow_succ, ih, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        F, mul_add] using sum_negBinomialPMF_mul (k * n) k hp d
  have h := PowerSeries.coeff_prod (fun _ : Fin n => F k) m univ
  rw [prod_const, card_univ, Fintype.card_fin, hpow] at h
  simp only [F, PowerSeries.coeff_mk] at h
  rw [h]
  exact sum_equiv Finsupp.equivFunOnFinite.symm (by simp [Finset.Nat.mem_antidiagonalTuple])
    (fun _ _ => rfl)

-- Moving one factor in the rising factorial accounts for the prefactor of the cluster mass.
private theorem scaled_choose (r : ℝ) (hr : 0 < r) (m : ℕ) :
    r / (r + m) * Ring.choose (r + m) m = (ascPochhammer ℝ m).eval r / m.factorial := by
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, add_sub_cancel_right, smul_eq_mul]
  have hm : 0 < r + m := by positivity
  field_simp
  linear_combination ascPochhammer_eval_succ m r

private theorem cluster_eq_hitting {R k : ℝ} (hR : 0 ≤ R) (hk : 0 < k) {s : ℕ}
    (hs : 1 ≤ s) (n : ℕ) : nbClusterPmf R k s n = hittingWeight (nbPmf R k) s n := by
  classical
  by_cases hsn : s ≤ n
  · have hn : 0 < n := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    let r := k * n
    let m := n - s
    have hr : 0 < r := mul_pos hk hn'
    have hexp : k * n + n - s = r + m := by dsimp [r, m]; rw [Nat.cast_sub hsn]; ring
    let b := 1 + R / k
    have hb : 0 < b := by dsimp [b]; positivity
    have hp : 0 < k / (k + R) := by positivity
    have hp' : k / (k + R) = b⁻¹ := by dsimp [b]; field_simp
    have hq : 1 - k / (k + R) = (R / k) / b := by dsimp [b]; field_simp; ring
    have hw : walkWeight (nbPmf R k) s n = negBinomialPMF r (k / (k + R)) m := by
      rw [walkWeight, filter_true_of_mem fun a ha => by
        rw [Finset.Nat.mem_antidiagonalTuple] at ha; omega]
      simp_rw [nbPmf_eq_negBinomialReal, negBinomialReal_eq_negBinomialPMF hk hR]
      exact sum_tuple_nb hp k hn m
    apply mul_left_cancel₀ hn'.ne'
    rw [natCast_mul_hittingWeight, hw, nbClusterPmf, ite_eq_left hsn, hexp]
    change ↑n * (k * s / (r + m) * Ring.choose (r + m) m * (R / k) ^ m / b ^ (r + m)) = _
    rw [Real.rpow_add hb, Real.rpow_natCast, negBinomialPMF, hq, hp', Real.inv_rpow hb.le,
      div_pow, ← scaled_choose r hr m]
    dsimp [r]
    ring
  · have hempty : ∀ a : Fin n → ℕ, ¬ (∑ i, a i + s = n) := fun a => by omega
    simp [nbClusterPmf, hsn, hittingWeight, hempty]

-- For fixed m the two degree-m monic polynomials have ratio tending to one. The remaining
-- factor is the zero-offspring probability, whose limit is the generating function at zero.
open Polynomial in
private theorem tendsto_offspring_mass {R : ℝ} (hR : 0 ≤ R) (m : ℕ) :
    Tendsto (fun k => nbPmf R k m) atTop (𝓝 ((poissonMeasure ⟨R, hR⟩).real {m})) := by
  have hm := monic_ascPochhammer ℝ m
  have hdeg : (ascPochhammer ℝ m).degree = ((X + C R) ^ m).degree := by
    simp [degree_eq_natDegree hm.ne_zero, ascPochhammer_natDegree, degree_pow, degree_X_add_C]
  have hratio : Tendsto (fun k => (ascPochhammer ℝ m).eval k / (k + R) ^ m) atTop (𝓝 1) := by
    simpa [hm.leadingCoeff, leadingCoeff_X_add_C] using
      div_tendsto_atTop_leadingCoeff_div_of_degree_eq hdeg
  have hzero := tendsto_nbPgf_atTop R 0
  simp only [sub_zero, mul_one] at hzero
  rw [poissonMeasure_real_singleton (⟨R, hR⟩ : NNReal) m]
  change Tendsto _ atTop (𝓝 (Real.exp (-R) * R ^ m / m.factorial))
  have ht := (hratio.mul hzero).mul_const (R ^ m / m.factorial)
  rw [one_mul, ← mul_div_assoc] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  have hbase : 0 < 1 + R / k := by positivity
  have hp : k / (k + R) = (1 + R / k)⁻¹ := by field_simp
  rw [nbPmf_eq_negBinomialReal, negBinomialReal, hp, Real.inv_rpow hbase.le, div_pow,
    nbPgf, sub_zero, mul_one, Real.rpow_neg hbase.le]
  ring

private theorem le_size_iff (n : ℕ) (y : ℕ∞) :
    (n : ℕ∞) ≤ y ↔ ∀ m < n, y ≠ (m : ℕ∞) := by
  induction y using ENat.recTopCoe with
  | top => simp
  | coe j =>
    simp only [ENat.natCast_le_natCast, ne_eq, ENat.natCast_inj]
    exact ⟨fun h m hm => by omega, fun h => le_of_not_gt fun hj => h j hj rfl⟩

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem size_tail [IsProbabilityMeasure P] {Y : Ω → ℕ∞} (hY : AEMeasurable Y P) (n : ℕ) :
    P.real {ω | (n : ℕ∞) ≤ Y ω} = 1 - ∑ m ∈ range n, P.real {ω | Y ω = (m : ℕ∞)} := by
  let E (m : ℕ) := {ω | Y ω = (m : ℕ∞)}
  have hmeas m : NullMeasurableSet (E m) P := hY.nullMeasurableSet_preimage (.singleton _)
  have hdis : (↑(range n) : Set ℕ).PairwiseDisjoint E := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr fun ω ha hb => hab (ENat.natCast_inj.mp (ha.symm.trans hb))
  have he : {ω | (n : ℕ∞) ≤ Y ω} = (⋃ m ∈ range n, E m)ᶜ := by
    ext ω
    simp [le_size_iff, E]
  rw [he, probReal_compl_eq_one_sub₀ (.iUnion fun m => .iUnion fun _ => hmeas m),
    measureReal_biUnion_finset₀ hdis.aedisjoint (fun m _ => hmeas m)]

variable {ν : Measure ℕ} {ξ : ι → ℕ → Ω → ℕ}

-- The joint law of the first n observations in one location.
private theorem prefix_law (hlaw : ∀ i j, HasLaw (ξ i j) ν P)
    (hi : iIndepFun (fun j : ι × ℕ => ξ j.1 j.2) P) (i : ι) (n : ℕ) :
    HasLaw (fun ω (j : Fin n) => ξ i j ω) (Measure.pi fun _ => ν) P := by
  apply iIndepFun.hasLaw_pi (fun j : Fin n => hlaw i j)
  exact hi.precomp (g := fun j : Fin n => (i, j.val)) fun a b h => Fin.ext (congrArg Prod.snd h)

-- Currying the product law groups the disjoint finite prefixes by location.
private theorem indep_prefixes [Finite ι] [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hlaw : ∀ i j, HasLaw (ξ i j) ν P)
    (hi : iIndepFun (fun j : ι × ℕ => ξ j.1 j.2) P) (x : ι → ℕ) :
    iIndepFun (fun i ω (j : Fin (x i)) => ξ i j ω) P := by
  let := Fintype.ofFinite ι
  let f (a : Σ i, Fin (x i)) := (a.1, a.2.val)
  have hf : Function.Injective f := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    obtain rfl : i = j := congrArg Prod.fst h
    obtain rfl : a = b := Fin.ext (congrArg Prod.snd h)
    rfl
  have hflat := (hi.precomp hf).hasLaw_pi (fun a : Σ i, Fin (x i) => hlaw a.1 a.2.val)
  let e := MeasurableEquiv.piCurry (fun i (_ : Fin (x i)) => ℕ)
  have he : MeasurePreserving e (Measure.pi fun _ : Σ i, Fin (x i) => ν)
      (Measure.pi fun i => Measure.pi fun _ : Fin (x i) => ν) := by
    refine ⟨e.measurable, ?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_piCurry (fun i (_ : Fin (x i)) => ν)
  exact (iIndepFun_iff_hasLaw_pi_pi (fun i => prefix_law hlaw hi i (x i))).mpr
    (he.hasLaw.comp hflat)

private def passage (s n : ℕ) : Set (Fin n → ℕ) :=
  {a | ∑ j, a j + s = n ∧ IsFirstPassage s n a}

private theorem finite_mass {R k : ℝ} (hR : 0 ≤ R) (hk : 0 < k)
    (hlaw : ∀ i j, HasLaw (ξ i j) (nbOffspring R k) P)
    (hi : iIndepFun (fun j : ι × ℕ => ξ j.1 j.2) P) (i : ι) (s n : ℕ) :
    P.real {ω | (fun j => ξ i j.val ω) ∈ passage s n} = hittingWeight (nbPmf R k) s n := by
  have := isProbabilityMeasure_nbOffspring hk hR
  rw [(prefix_law hlaw hi i n).measureReal_eq (p := (· ∈ passage s n))
    (Set.to_countable _).measurableSet]
  change ((Measure.pi fun _ : Fin n => nbOffspring R k) (passage s n)).toReal = _
  rw [passage, measure_firstPassage]
  have hsingle (j : ℕ) : ((nbOffspring R k) {j}).toReal = nbPmf R k j := by
    rw [nbPmf_eq_negBinomialReal]
    exact negBinomialMeasure_real_singleton hk hR j
  unfold hittingWeight
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.prod_ne_top fun _ _ => measure_ne_top _ _)]
  simp only [ENNReal.toReal_prod, hsingle]

-- Each observation may be replaced almost everywhere by any event on its own prefix.
private theorem prefix_event_product [Fintype ι] {x : ι → ℕ}
    (hi : iIndepFun (fun i ω (j : Fin (x i)) => ξ i j ω) P) (E : ι → Set Ω)
    (S : (i : ι) → Set (Fin (x i) → ℕ))
    (he : ∀ i, E i =ᵐ[P] (fun ω (j : Fin (x i)) => ξ i j ω) ⁻¹' S i) :
    P.real {ω | ∀ i, ω ∈ E i} = ∏ i, P.real (E i) := by
  let F i := (fun ω (j : Fin (x i)) => ξ i j ω) ⁻¹' S i
  have hj : {ω | ∀ i, ω ∈ E i} =ᵐ[P] ⋂ i ∈ univ, F i := by
    filter_upwards [ae_all_iff.mpr he] with ω hω
    simp only [mem_univ, Set.iInter_true, Set.mem_iInter]
    exact forall_congr' hω
  rw [measureReal_congr hj]
  have h := hi.measure_inter_preimage_eq_mul univ (sets := S)
    (fun i _ => (Set.to_countable _).measurableSet)
  change (P (⋂ i ∈ univ, F i)).toReal = _
  rw [h, ENNReal.toReal_prod]
  exact prod_congr rfl fun i _ => (measureReal_congr (he i)).symm

private theorem observation_product [Fintype ι] [DecidableEq ι] (s x : ι → ℕ) (X : ι → Ω → ℕ∞)
    (A B : Finset ι) (hd : Disjoint A B) (hc : A ∪ B = univ)
    (hi : iIndepFun (fun i ω (j : Fin (x i)) => ξ i j ω) P)
    (ht : ∀ i, ∀ᵐ ω ∂P, ∀ n : ℕ, X i ω = (n : ℕ∞) ↔
      (fun j => ξ i j.val ω) ∈ passage (s i) n) :
    P.real {ω | (∀ i ∈ A, X i ω = (x i : ℕ∞)) ∧ ∀ i ∈ B, (x i : ℕ∞) ≤ X i ω} =
      (∏ i ∈ A, P.real {ω | X i ω = (x i : ℕ∞)}) * ∏ i ∈ B, P.real {ω | (x i : ℕ∞) ≤ X i ω} := by
  let E i : Set Ω := if i ∈ A then {ω | X i ω = (x i : ℕ∞)} else {ω | (x i : ℕ∞) ≤ X i ω}
  let S (i : ι) : Set (Fin (x i) → ℕ) := if i ∈ A then passage (s i) (x i) else
    {a | ∀ m (hm : m < x i), (fun j => a (Fin.castLE hm.le j)) ∉ passage (s i) m}
  have he i : E i =ᵐ[P] (fun ω (j : Fin (x i)) => ξ i j ω) ⁻¹' S i := by
    filter_upwards [ht i] with ω hω
    by_cases ha : i ∈ A
    · simpa [E, S, ha] using hω (x i)
    · simpa [E, S, ha, le_size_iff] using forall_congr' fun m =>
        forall_congr' fun _ : m < x i => not_congr (hω m)
  have hba {i} (hb : i ∈ B) : i ∉ A := fun ha => disjoint_left.mp hd ha hb
  have heq : {ω | (∀ i ∈ A, X i ω = (x i : ℕ∞)) ∧ ∀ i ∈ B, (x i : ℕ∞) ≤ X i ω} =
      {ω | ∀ i, ω ∈ E i} := by
    ext ω
    constructor
    · rintro ⟨ha, hb⟩ i
      by_cases h : i ∈ A
      · simpa [E, h] using ha i h
      · have hu : i ∈ A ∪ B := hc ▸ mem_univ i
        simpa [E, h] using hb i ((mem_union.mp hu).resolve_left h)
    · intro h
      exact ⟨fun i ha => by simpa [E, ha] using h i, fun i hb => by simpa [E, hba hb] using h i⟩
  rw [heq, prefix_event_product hi E S he, ← hc, prod_union hd]
  congr 1
  · exact prod_congr rfl fun i ha => by simp [E, ha]
  · exact prod_congr rfl fun i hb => by simp [E, hba hb]

public section

/-- **Censored outbreak-cluster likelihood for negative-binomial offspring.**
Locations start with positive imported-case counts `s i`. All offspring counts `ξ i n`
are independent with law `nbOffspring R₀ k`. The total cluster size `X i` is specified by
its finite first-passage events: the exploration queue starts at `s i`, remains positive
before time `n`, and is zero at time `n` exactly when `X i = n`. Thus `X i` includes the
founders. Extended natural values allow infinite progeny, so no subcriticality assumption
is needed for these finite-size and censored probabilities.

The finite-size probabilities equal `nbClusterPmf` and the existing first-passage weights
for `nbPmf`. Ended locations `A` contribute exact-size probabilities; growing locations
`B` contribute `P(X i ≥ x i)`, including infinite outcomes. Their likelihood is the joint
observation probability. `Finset.range (x i)` makes the lower-tail sum empty at zero.
As dispersion tends to infinity at fixed mean, the finite-size formula converges to the
existing Poisson first-passage (Borel–Tanner) law, including the mean-zero case.

Sources: A. Endo et al., "Estimating the overdispersion in COVID-19 transmission using
outbreak sizes outside China", Wellcome Open Research (2020), Methods, "Model",
https://doi.org/10.12688/wellcomeopenres.15842.3; S. Blumberg and J. O. Lloyd-Smith,
"Inference of R₀ and transmission heterogeneity from the size distribution of stuttering
chains", PLoS Computational Biology (2013). -/
theorem censored_cluster_likelihood
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (R₀ k : ℝ) (hR₀ : 0 ≤ R₀) (hk : 0 < k)
    (s x : ι → ℕ) (hs : ∀ i, 1 ≤ s i)
    (A B : Finset ι) (hdisjoint : Disjoint A B) (hcover : A ∪ B = Finset.univ)
    (ξ : ι → ℕ → Ω → ℕ) (X : ι → Ω → ℕ∞)
    (hξlaw : ∀ i n, HasLaw (ξ i n) (nbOffspring R₀ k) P)
    (hindep : iIndepFun (fun j : ι × ℕ => ξ j.1 j.2) P)
    (hXmeas : ∀ i, AEMeasurable (X i) P)
    (htotal : ∀ i, ∀ᵐ ω ∂P, ∀ n : ℕ,
      X i ω = (n : ℕ∞) ↔
        (∑ j : Fin n, ξ i j ω) + s i = n ∧
          IsFirstPassage (s i) n (fun j => ξ i j ω)) :
    (∀ i (n : ℕ), P.real {ω | X i ω = (n : ℕ∞)} = nbClusterPmf R₀ k (s i) n ∧
      nbClusterPmf R₀ k (s i) n = hittingWeight (nbPmf R₀ k) (s i) n) ∧
    (∀ i, P.real {ω | (x i : ℕ∞) ≤ X i ω} =
      1 - ∑ m ∈ Finset.range (x i), nbClusterPmf R₀ k (s i) m) ∧
    (P.real {ω | (∀ i ∈ A, X i ω = (x i : ℕ∞)) ∧
        ∀ i ∈ B, (x i : ℕ∞) ≤ X i ω} =
      (∏ i ∈ A, nbClusterPmf R₀ k (s i) (x i)) *
        ∏ i ∈ B, (1 - ∑ m ∈ Finset.range (x i), nbClusterPmf R₀ k (s i) m)) ∧
    (∀ s₀ : ℕ, 1 ≤ s₀ → ∀ n : ℕ,
      Tendsto (fun κ : ℝ => nbClusterPmf R₀ κ s₀ n) atTop
        (𝓝 (hittingWeight (fun j => (poissonMeasure ⟨R₀, hR₀⟩).real {j}) s₀ n))) := by
  have := isProbabilityMeasure_nbOffspring hk hR₀
  have hmass i (n : ℕ) : P.real {ω | X i ω = (n : ℕ∞)} = nbClusterPmf R₀ k (s i) n := by
    rw [cluster_eq_hitting hR₀ hk (hs i), ← finite_mass hR₀ hk hξlaw hindep i]
    exact measureReal_congr ((htotal i).mono fun ω hω => hω n)
  have htail i : P.real {ω | (x i : ℕ∞) ≤ X i ω} =
      1 - ∑ m ∈ range (x i), nbClusterPmf R₀ k (s i) m := by
    simp_rw [size_tail (hXmeas i), hmass]
  refine ⟨fun i n => ⟨hmass i n, cluster_eq_hitting hR₀ hk (hs i) n⟩, htail, ?_, ?_⟩
  · rw [observation_product s x X A B hdisjoint hcover (indep_prefixes hξlaw hindep x) htotal]
    simp_rw [hmass, htail]
  · intro s₀ hs₀ n
    have hlim : Tendsto (fun κ => hittingWeight (nbPmf R₀ κ) s₀ n) atTop
        (𝓝 (hittingWeight (fun j => (poissonMeasure ⟨R₀, hR₀⟩).real {j}) s₀ n)) :=
      tendsto_finsetSum _ fun a _ => tendsto_finsetProd _ fun j _ =>
        tendsto_offspring_mass hR₀ (a j)
    exact hlim.congr' ((eventually_gt_atTop 0).mono fun κ hκ =>
      (cluster_eq_hitting hR₀ hκ hs₀ n).symm)

end

end WantedExt.Biology.CensoredClusterLikelihoodWanted
