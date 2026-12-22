/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.JukesCantor
public import MathlibExt.Probability.Statistics.CovarianceMatrix
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Sampling covariance of METAL distances

A locus has one random genealogy and conditionally independent sites. Loci are independent
copies. The tree law can be the multispecies coalescent; the decomposition does not depend
on its density. The single-site model is specified by the Jukes–Cantor marginal on a path
and the three independent increments on two paths: their overlap and their two exclusive
parts. In particular the conditional covariance of the two mismatch indicators is *not*
an input. The rates here use `exp (-μ * length)`; this is `3 * μ / 4` in `JukesCantor.jcProb`.

## References

G. Aliatimis, R. Yoshida, B. Boyacı and J. A. Grant, *Covariance decomposition for distance
based species tree estimation*, BMC Bioinformatics 27, 228 (2026), Propositions 3 and 5,
<https://doi.org/10.1186/s12859-026-06495-z>.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
open MathlibExt.Biology.Phylogenetics.JukesCantor

noncomputable section

namespace Phylogenetics.Metal

/-- For a leaf pair `p` and a single column `χ` over the four nucleotides, the agreement
indicator is one if the two bases coincide and zero otherwise.
Sources: Aliatimis et al. (2026), Appendix A, equation (A21). -/
def agreement {L : Type*} (p : L × L) (χ : L → Fin 4) : ℝ :=
  if χ p.1 = χ p.2 then 1 else 0

/-- The METAL distance for `m` loci with `K` sites each is their average mismatch indicator.
For positive `m` and `K` this is the normalized Hamming distance of the concatenation;
Lean's empty sum and division by zero give zero for an empty alignment.
Sources: Aliatimis et al. (2026), the empirical METAL display after equation (3) and the
normalized Hamming-distance display in “Gene tree reconstruction from base sequences”. -/
def distance {L : Type*} {m K : ℕ} (p : L × L) (χ : Fin m → Fin K → L → Fin 4) : ℝ :=
  (∑ i, (∑ j, (1 - agreement p (χ i j))) / K) / m

/-- A one-site Jukes–Cantor experiment at nonnegative rate `μ`, with genealogy `t : T`,
site randomness `u : U` of measure `Q` (a probability law in the theorems), measurable
leaf bases, nonnegative path
lengths `g` and shared lengths `δ`. Conditional on `t`, two bases agree with the diagonal JC
probability for their path. Two pairs both agree with probability `∑ₖ J(δ,k) J(g₁-δ,k)
J(g₂-δ,k)`, where `J(s,k)` is the JC transition from zero to `k` along length `s`:
the shared increment is drawn once and each exclusive increment must cancel it. All three
nonzero increments have equal probability. The overlap is at most each path length.
Sources: Aliatimis et al. (2026), Appendix A, equations (A21)–(A26). -/
structure SiteModel (L T U : Type*) [MeasurableSpace T] [MeasurableSpace U]
    (Q : Measure U) (μ : ℝ≥0) where
  /-- Nucleotide at each leaf for one tree and one site draw.
  Sources: Aliatimis et al. (2026), § “Gene tree reconstruction from base sequences”. -/
  base : T × U → L → Fin 4
  /-- Each observed base is measurable.
  Sources: Aliatimis et al. (2026), § “Gene tree reconstruction from base sequences”. -/
  measurable_base : ∀ a, Measurable (fun z ↦ base z a)
  /-- Gene-tree path length between the leaves in a pair.
  Sources: Aliatimis et al. (2026), equation (3). -/
  path : L × L → T → ℝ≥0
  /-- Shared length of two paths.
  Sources: Aliatimis et al. (2026), Proposition 3. -/
  overlap : L × L → L × L → T → ℝ≥0
  /-- The common segment lies in both paths.
  Sources: Aliatimis et al. (2026), Proposition 3. -/
  overlap_le : ∀ p q t, overlap p q t ≤ min (path p t) (path q t)
  /-- Fixed-tree marginal probability that the two ends of a path agree.
  Sources: Aliatimis et al. (2026), equation (A22). -/
  single : ∀ p t, (∫ u, agreement p (base (t, u)) ∂Q) = jcProb (3 * μ / 4) (path p t) 0 0
  /-- Fixed-tree joint agreement, conditioning on the four possible shared increments.
  Sources: Aliatimis et al. (2026), equations (A23)–(A26). -/
  joint : ∀ p q t, (∫ u, agreement p (base (t, u)) * agreement q (base (t, u)) ∂Q) =
    ∑ k : Fin 4, jcProb (3 * μ / 4) (overlap p q t) 0 k *
      jcProb (3 * μ / 4) ((path p t : ℝ) - overlap p q t) 0 k *
      jcProb (3 * μ / 4) ((path q t : ℝ) - overlap p q t) 0 k

private def avg {n : ℕ} {S : Type*} (X : S → ℝ) (u : Fin n → S) : ℝ := (∑ j, X (u j)) / n

private lemma integral_avg {n : ℕ} (hn : 0 < n) {S : Type*} [MeasurableSpace S]
    (Q : Measure S) [IsProbabilityMeasure Q] {X : S → ℝ} (hX : MemLp X 2 Q) :
    ∫ u, avg (n := n) X u ∂Measure.pi (fun _ ↦ Q) = ∫ s, X s ∂Q := by
  let hEval (j : Fin n) := measurePreserving_eval (fun _ : Fin n ↦ Q) j
  have hi (j : Fin n) : (∫ u, X (u j) ∂Measure.pi (fun _ : Fin n ↦ Q)) = ∫ s, X s ∂Q := by
    simpa only [(hEval j).map_eq] using (integral_map (hEval j).aemeasurable
      (f := X) (by rw [(hEval j).map_eq]; exact hX.aestronglyMeasurable)).symm
  have h (j : Fin n) : Integrable (fun u ↦ X (u j)) (Measure.pi (fun _ : Fin n ↦ Q)) :=
    (hX.comp_measurePreserving (hEval j)).integrable (by simp)
  simp only [avg, integral_div, integral_finsetSum _ (fun j _ ↦ h j), hi, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

private lemma cov_avg {n : ℕ} (hn : 0 < n) {S : Type*} [MeasurableSpace S]
    (Q : Measure S) [IsProbabilityMeasure Q] {X Y : S → ℝ}
    (mx : Measurable X) (my : Measurable Y) (hx : MemLp X 2 Q) (hy : MemLp Y 2 Q) :
    cov[avg (n := n) X, avg Y; Measure.pi (fun _ ↦ Q)] = cov[X, Y; Q] / n := by
  let hEval (j : Fin n) := measurePreserving_eval (fun _ : Fin n ↦ Q) j
  have ind := iIndepFun_pi (μ := fun _ : Fin n ↦ Q) (X := fun _ ↦ id)
    (fun _ ↦ measurable_id.aemeasurable)
  have e (i j : Fin n) : cov[fun u ↦ X (u i), fun u ↦ Y (u j); Measure.pi (fun _ ↦ Q)] =
      if i = j then cov[X, Y; Q] else 0 := by
    split_ifs with h
    · subst j
      simpa only [(hEval i).map_eq] using (covariance_map_fun (Z := Function.eval i)
        mx.aestronglyMeasurable my.aestronglyMeasurable (hEval i).aemeasurable).symm
    · exact ((ind.indepFun h).comp mx my).covariance_eq_zero
        (hx.comp_measurePreserving (hEval i)) (hy.comp_measurePreserving (hEval j))
  have hx' (i : Fin n) : MemLp (fun u ↦ X (u i)) 2 (Measure.pi (fun _ : Fin n ↦ Q)) :=
    hx.comp_measurePreserving (hEval i)
  have hy' (i : Fin n) : MemLp (fun u ↦ Y (u i)) 2 (Measure.pi (fun _ : Fin n ↦ Q)) :=
    hy.comp_measurePreserving (hEval i)
  change cov[fun u ↦ (∑ i, X (u i)) / n, fun u ↦ (∑ j, Y (u j)) / n;
    Measure.pi (fun _ : Fin n ↦ Q)] = _
  rw [covariance_fun_div_left, covariance_fun_div_right, covariance_fun_sum_fun_sum hx' hy']
  simp_rw [e]
  simp [Nat.cast_ne_zero.mpr hn.ne', div_eq_mul_inv, mul_comm]

private lemma mix_cov {T U : Type*} [MeasurableSpace T] [MeasurableSpace U]
    (P : Measure T) (Q : Measure U) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X Y : T × U → ℝ} (hx : MemLp X 2 (P.prod Q)) (hy : MemLp Y 2 (P.prod Q))
    (hsx : ∀ t, MemLp (fun u ↦ X (t, u)) 2 Q) (hsy : ∀ t, MemLp (fun u ↦ Y (t, u)) 2 Q)
    (hmx : MemLp (fun t ↦ ∫ u, X (t, u) ∂Q) 2 P)
    (hmy : MemLp (fun t ↦ ∫ u, Y (t, u) ∂Q) 2 P) :
    cov[X, Y; P.prod Q] = cov[fun t ↦ ∫ u, X (t, u) ∂Q, fun t ↦ ∫ u, Y (t, u) ∂Q; P] +
      ∫ t, cov[fun u ↦ X (t, u), fun u ↦ Y (t, u); Q] ∂P := by
  simp_rw [covariance_eq_sub hx hy, covariance_eq_sub hmx hmy,
    covariance_eq_sub (hsx _) (hsy _), Pi.mul_apply]
  have hxy : Integrable (fun z ↦ X z * Y z) (P.prod Q) := hx.integrable_mul hy
  have hmeans : Integrable (fun t ↦ (∫ u, X (t, u) ∂Q) * (∫ u, Y (t, u) ∂Q)) P :=
    hmx.integrable_mul hmy
  rw [integral_prod _ hxy, integral_prod _ (hx.integrable (by simp)),
    integral_prod _ (hy.integrable (by simp)), integral_sub
      hxy.integral_prod_left hmeans]
  ring

private lemma jc_step (r s : ℝ) (k : Fin 4) : jcProb (3 * r / 4) s 0 k =
    if 0 = k then (1 + 3 * exp (-r * s)) / 4 else (1 - exp (-r * s)) / 4 := by
  unfold jcProb
  rw [show -4 * (3 * r / 4) * s / 3 = -r * s by ring]
  split_ifs <;> ring

private lemma shared_algebra (r x y d : ℝ) :
    (∑ k : Fin 4, jcProb (3 * r / 4) d 0 k * jcProb (3 * r / 4) (x - d) 0 k *
        jcProb (3 * r / 4) (y - d) 0 k) - jcProb (3 * r / 4) x 0 0 *
        jcProb (3 * r / 4) y 0 0 =
      3 / 16 * (exp (-r * (x + y)) * (exp (2 * r * d) + 2 * exp (r * d) - 3)) := by
  simp only [jc_step, Fin.sum_univ_four]
  norm_num only [Fin.reduceEq, ite_true, ite_false]
  rw [show -r * (x - d) = -r * x + r * d by ring,
    show -r * (y - d) = -r * y + r * d by ring,
    show -r * (x + y) = -r * x + -r * y by ring,
    show 2 * r * d = r * d + r * d by ring, show -r * d = -(r * d) by ring]
  simp only [Real.exp_add, Real.exp_neg (r * d)]
  field_simp [Real.exp_ne_zero]
  ring

private def hit {L T U : Type*} [MeasurableSpace T] [MeasurableSpace U]
    {Q : Measure U} {μ : ℝ≥0}
    (M : SiteModel L T U Q μ) (p : L × L) (z : T × U) : ℝ := agreement p (M.base z)

private lemma hit_meas {L T U : Type*} [MeasurableSpace T] [MeasurableSpace U]
    {Q : Measure U} {μ : ℝ≥0}
    (M : SiteModel L T U Q μ) (p : L × L) : Measurable (hit M p) :=
  Measurable.ite (measurableSet_eq_fun (M.measurable_base _) (M.measurable_base _))
    measurable_const measurable_const

private lemma hit_lp {L T U : Type*} [MeasurableSpace T] [MeasurableSpace U]
    {Q : Measure U} {μ : ℝ≥0}
    {S : Type*} [MeasurableSpace S] (R : Measure S) [IsFiniteMeasure R]
    (M : SiteModel L T U Q μ) (p : L × L) {f : S → T × U} (hf : Measurable f) :
    MemLp (fun u ↦ hit M p (f u)) 2 R := by
  apply MemLp.of_bound ((hit_meas M p).comp hf).aestronglyMeasurable 1
  filter_upwards with s
  change ‖if M.base (f s) p.1 = M.base (f s) p.2 then (1 : ℝ) else 0‖ ≤ 1
  split <;> norm_num

private lemma miss_meas {L T U : Type*} [MeasurableSpace T] [MeasurableSpace U]
    {Q : Measure U} {μ : ℝ≥0}
    (M : SiteModel L T U Q μ) (p : L × L) :
    Measurable (fun z ↦ 1 - hit M p z) := measurable_const.sub (hit_meas M p)

private lemma miss_lp {L T U : Type*} [MeasurableSpace T] [MeasurableSpace U]
    {Q : Measure U} {μ : ℝ≥0}
    {S : Type*} [MeasurableSpace S] (R : Measure S) [IsFiniteMeasure R]
    (M : SiteModel L T U Q μ) (p : L × L) {f : S → T × U} (hf : Measurable f) :
    MemLp (fun u ↦ 1 - hit M p (f u)) 2 R :=
  (memLp_const 1).sub (hit_lp R M p hf)

private def factor {L T U : Type*} [MeasurableSpace T] [MeasurableSpace U]
    {Q : Measure U} {μ : ℝ≥0}
    (M : SiteModel L T U Q μ) (p q : L × L) (t : T) : ℝ :=
  exp (-(μ : ℝ) * ((M.path p t : ℝ) + M.path q t)) *
    (exp (2 * μ * M.overlap p q t) + 2 * exp (μ * M.overlap p q t) - 3)

private lemma site_cov {L T U : Type*} [MeasurableSpace T] [MeasurableSpace U]
    {Q : Measure U} [IsProbabilityMeasure Q] {μ : ℝ≥0}
    (M : SiteModel L T U Q μ) (p q : L × L) (t : T) :
    cov[fun u ↦ 1 - hit M p (t, u), fun u ↦ 1 - hit M q (t, u); Q] =
      3 / 16 * factor M p q t := by
  have hf : Measurable (fun u : U ↦ (t, u)) := measurable_const.prodMk measurable_id
  have h (s : L × L) := hit_lp Q M s hf
  rw [covariance_const_sub_left ((h p).integrable (by simp)),
    covariance_const_sub_right ((h q).integrable (by simp)), neg_neg,
    covariance_eq_sub (h p) (h q)]
  change (∫ u, agreement p (M.base (t, u)) * agreement q (M.base (t, u)) ∂Q) - _ = _
  rw [M.joint, show (∫ u, hit M p (t, u) ∂Q) = _ from M.single p t,
    show (∫ u, hit M q (t, u) ∂Q) = _ from M.single q t]
  exact shared_algebra ..

private def locus {L T U : Type*} [MeasurableSpace T] [MeasurableSpace U]
    {Q : Measure U} {μ : ℝ≥0}
    (K : ℕ) (M : SiteModel L T U Q μ) (p : L × L) (z : T × (Fin K → U)) : ℝ :=
  avg (fun u ↦ 1 - hit M p (z.1, u)) z.2

private lemma locus_meas {L T U : Type*} [MeasurableSpace T] [MeasurableSpace U]
    {Q : Measure U} {μ : ℝ≥0}
    (K : ℕ) (M : SiteModel L T U Q μ) (p : L × L) :
    Measurable (locus K M p) := by
  unfold locus avg
  exact (Finset.measurable_fun_sum _ fun j _ ↦ (miss_meas M p).comp
    (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).div_const _

private lemma locus_lp {L T U : Type*} [MeasurableSpace T] [MeasurableSpace U]
    {Q : Measure U} {μ : ℝ≥0}
    (K : ℕ) (M : SiteModel L T U Q μ) (p : L × L)
    {S : Type*} [MeasurableSpace S] (R : Measure S) [IsFiniteMeasure R]
    {f : S → T × (Fin K → U)} (hf : Measurable f) : MemLp (fun s ↦ locus K M p (f s)) 2 R := by
  simp only [locus, avg, div_eq_mul_inv]
  apply MemLp.mul_const
  exact memLp_finsetSum _ fun j _ ↦ miss_lp R M p
    (hf.fst.prodMk ((measurable_pi_apply j).comp hf.snd))

private lemma mean_locus {L T U : Type*} [MeasurableSpace T] [MeasurableSpace U]
    {Q : Measure U} [IsProbabilityMeasure Q] {μ : ℝ≥0}
    (K : ℕ) (hK : 0 < K) (M : SiteModel L T U Q μ) (p : L × L) (t : T) :
    (∫ u, locus K M p (t, u) ∂Measure.pi (fun _ ↦ Q)) =
      3 / 4 * (1 - exp (-(μ : ℝ) * M.path p t)) := by
  have hf : Measurable (fun u : U ↦ (t, u)) := measurable_const.prodMk measurable_id
  change (∫ v, avg (n := K) (fun u ↦ 1 - hit M p (t, u)) v ∂Measure.pi (fun _ ↦ Q)) = _
  rw [integral_avg hK Q (miss_lp Q M p hf),
    integral_sub (integrable_const _) ((hit_lp Q M p hf).integrable (by simp))]
  change (∫ _ : U, (1 : ℝ) ∂Q) - (∫ u, agreement p (M.base (t, u)) ∂Q) = _
  rw [M.single, jc_step]
  simp
  ring

private lemma exp_lp {L T U : Type*} [MeasurableSpace T] [MeasurableSpace U]
    {Q : Measure U} [IsProbabilityMeasure Q] {μ : ℝ≥0}
    (P : Measure T) [IsProbabilityMeasure P] (M : SiteModel L T U Q μ)
    (p : L × L) : MemLp (fun t ↦ exp (-(μ : ℝ) * M.path p t)) 2 P := by
  have eqn : (fun t ↦ exp (-(μ : ℝ) * M.path p t)) = fun t ↦
      (4 / 3 : ℝ) * (∫ u, hit M p (t, u) ∂Q) - 1 / 3 := by
    funext t
    rw [show (∫ u, hit M p (t, u) ∂Q) = _ from M.single p t, jc_step]
    simp
    ring
  apply MemLp.of_bound (C := 1)
  · rw [eqn]
    exact (measurable_const.mul (hit_meas M p).stronglyMeasurable.integral_prod_right'.measurable
      |>.sub measurable_const).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr μ.coe_nonneg) (M.path p t).coe_nonneg

/-- **Covariance decomposition for METAL (entrywise).** Draw `m > 0` independent loci,
with a genealogy distributed as the probability measure `P` at each locus. Conditional on
that genealogy, draw `K > 0` independent sites with the common four-base Jukes–Cantor law
of `M` at rate `μ ≥ 0` (one-path marginals and the shared-increment factorization).
For any two leaf pairs, the covariance of their observed normalized Hamming distances equals
`9/(16m)` times the tree covariance of their exponential path lengths plus `3/(16mK)` times
the tree expectation of the shared-path factor. No independence of different pairs is assumed.
Sources: Aliatimis et al. (2026), Proposition 5, equations (8)–(11); Proposition 3, equation (4). -/
theorem covariance_distance {L T U : Type*} [MeasurableSpace T] [MeasurableSpace U]
    {Q : Measure U} [IsProbabilityMeasure Q] {μ : ℝ≥0}
    (P : Measure T) [IsProbabilityMeasure P] (M : SiteModel L T U Q μ)
    {m K : ℕ} (hm : 0 < m) (hK : 0 < K) (p q : L × L) :
    cov[fun z ↦ distance p (fun (i : Fin m) (j : Fin K) ↦ M.base ((z i).1, (z i).2 j)),
        fun z ↦ distance q (fun i j ↦ M.base ((z i).1, (z i).2 j));
        Measure.pi (fun _ ↦ P.prod (Measure.pi (fun _ ↦ Q)))] =
      1 / m * (9 / 16 * cov[fun t ↦ exp (-(μ : ℝ) * M.path p t),
        fun t ↦ exp (-(μ : ℝ) * M.path q t); P]) +
      1 / ((m : ℝ) * K) * (3 / 16 * ∫ t, exp (-(μ : ℝ) * ((M.path p t : ℝ) + M.path q t)) *
        (exp (2 * μ * M.overlap p q t) + 2 * exp (μ * M.overlap p q t) - 3) ∂P) := by
  let R := Measure.pi (fun _ : Fin K ↦ Q)
  have hmean (s : L × L) : MemLp (fun t ↦ ∫ u, locus K M s (t, u) ∂R) 2 P := by
    simp_rw [show R = Measure.pi (fun _ : Fin K ↦ Q) from rfl, mean_locus K hK]
    exact ((memLp_const 1).sub (exp_lp P M s)).const_mul _
  have hs (s : L × L) (t : T) := locus_lp K M s R
    (show Measurable (fun u : Fin K → U ↦ (t, u)) from measurable_const.prodMk measurable_id)
  have hsite (t : T) : cov[fun u ↦ locus K M p (t, u), fun u ↦ locus K M q (t, u); R] =
      (3 / 16 * factor M p q t) / K := by
    have hf : Measurable (fun u : U ↦ (t, u)) := measurable_const.prodMk measurable_id
    exact (cov_avg hK Q ((miss_meas M p).comp hf) ((miss_meas M q).comp hf)
      (miss_lp Q M p hf) (miss_lp Q M q hf)).trans (congrArg (· / (K : ℝ)) (site_cov M p q t))
  change cov[avg (n := m) (locus K M p), avg (locus K M q); Measure.pi (fun _ ↦ P.prod R)] = _
  have hp : MemLp (locus K M p) 2 (P.prod R) := locus_lp K M p _ measurable_id
  have hq : MemLp (locus K M q) 2 (P.prod R) := locus_lp K M q _ measurable_id
  rw [cov_avg hm _ (locus_meas ..) (locus_meas ..) hp hq, mix_cov P R hp hq (hs p) (hs q)
    (hmean p) (hmean q)]
  simp_rw [hsite, show R = Measure.pi (fun _ : Fin K ↦ Q) from rfl, mean_locus K hK]
  rw [integral_div, integral_const_mul, covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_sub_left ((exp_lp P M p).integrable (by simp)),
    covariance_const_sub_right ((exp_lp P M q).integrable (by simp))]
  simp only [factor, div_eq_mul_inv, mul_inv_rev]
  ring

private lemma psd_integral {T : Type*} [MeasurableSpace T] {ι : Type*} [Finite ι]
    (P : Measure T) (A : T → Matrix ι ι ℝ)
    (hA : ∀ t, (A t).PosSemidef) (hi : ∀ i j, Integrable (fun t ↦ A t i j) P) :
    (Matrix.of fun i j ↦ ∫ t, A t i j ∂P).PosSemidef := by
  classical
  let := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    apply integral_congr_ae
    filter_upwards with t
    simpa using congrFun (congrFun (hA t).isHermitian i) j
  · intro v
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    have hij (i j : ι) : Integrable (fun t ↦ v i * (A t i j * v j)) P :=
      ((hi i j).mul_const _).const_mul _
    simp_rw [← integral_mul_const, ← integral_const_mul]
    rw [show (∑ i, ∑ j, ∫ t, v i * (A t i j * v j) ∂P) =
        ∫ t, ∑ i, ∑ j, v i * (A t i j * v j) ∂P by
      rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hij i j))]
      simp_rw [integral_finsetSum _ (fun j _ ↦ hij _ j)]]
    apply integral_nonneg
    intro t
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hA t)).2 v

/-- For a finite collection of leaf pairs, a probability law `P` on genealogies, and a
four-base site model at rate `μ ≥ 0` with probability law `Q` and the single- and two-path
Jukes–Cantor laws, the coalescent and substitution matrices in equations (10) and (11) are
positive semidefinite, as is their sum scaled by `1/m` and `1/(mK)` for natural gene and
site counts (division by zero is zero; the sampling interpretation uses positive counts).
This includes the entire set of unordered pairs by listing each pair once.
Sources: Aliatimis et al. (2026), Proposition 5, equations (9)–(11) and its proof in Appendix A. -/
theorem covariance_components_posSemidef {L T U : Type*} [MeasurableSpace T] [MeasurableSpace U]
    {Q : Measure U} [IsProbabilityMeasure Q] {μ : ℝ≥0}
    {ι : Type*} [Finite ι] (pairs : ι → L × L)
    (P : Measure T) [IsProbabilityMeasure P] (M : SiteModel L T U Q μ) (m K : ℕ) :
    let C : Matrix ι ι ℝ := (9 / 16 : ℝ) • Matrix.of (fun i j ↦
      cov[fun t ↦ exp (-(μ : ℝ) * M.path (pairs i) t),
        fun t ↦ exp (-(μ : ℝ) * M.path (pairs j) t); P])
    let S : Matrix ι ι ℝ := Matrix.of (fun i j ↦ 3 / 16 * ∫ t,
      exp (-(μ : ℝ) * ((M.path (pairs i) t : ℝ) + M.path (pairs j) t)) *
        (exp (2 * μ * M.overlap (pairs i) (pairs j) t) +
          2 * exp (μ * M.overlap (pairs i) (pairs j) t) - 3) ∂P)
    C.PosSemidef ∧ S.PosSemidef ∧ ((1 / (m : ℝ)) • C + (1 / ((m : ℝ) * K)) • S).PosSemidef := by
  intro C S
  have hC : C.PosSemidef := (posSemidef_covariance_matrix (fun i ↦ exp_lp P M (pairs i))).smul
    (show (0 : ℝ) ≤ 9 / 16 by norm_num)
  let X (i : ι) (z : T × U) := 1 - hit M (pairs i) z
  have hX (i : ι) : MemLp (X i) 2 (P.prod Q) := miss_lp _ M _ measurable_id
  have hx (i : ι) (t : T) : MemLp (fun u ↦ X i (t, u)) 2 Q :=
    miss_lp _ M _ (measurable_const.prodMk measurable_id)
  have hm (i : ι) : MemLp (fun t ↦ ∫ u, X i (t, u) ∂Q) 2 P := by
    apply MemLp.of_bound ((miss_meas M (pairs i)).stronglyMeasurable.integral_prod_right'
      |>.aestronglyMeasurable) 1
    filter_upwards with t
    apply le_trans (norm_integral_le_of_norm_le_const (C := 1) ?_) (by simp)
    filter_upwards with u
    dsimp [X, hit, agreement]
    split <;> norm_num
  let A (t : T) : Matrix ι ι ℝ := Matrix.of fun i j ↦
    cov[fun u ↦ X i (t, u), fun u ↦ X j (t, u); Q]
  have hi (i j : ι) : Integrable (fun t ↦ A t i j) P := by
    simp only [A, Matrix.of_apply, covariance_eq_sub (hx i _) (hx j _), Pi.mul_apply]
    exact ((hX i).integrable_mul (hX j)).integral_prod_left.sub ((hm i).integrable_mul (hm j))
  have hS : S.PosSemidef := by
    have heq : S = Matrix.of (fun i j ↦ ∫ t, A t i j ∂P) := by
      ext i j
      change 3 / 16 * (∫ t, factor M (pairs i) (pairs j) t ∂P) =
        ∫ t, cov[fun u ↦ 1 - hit M (pairs i) (t, u), fun u ↦ 1 - hit M (pairs j) (t, u); Q] ∂P
      simp_rw [site_cov, integral_const_mul]
    rw [heq]
    exact psd_integral P A (fun t ↦ posSemidef_covariance_matrix (fun i ↦ hx i t)) hi
  exact ⟨hC, hS, (hC.smul (by positivity : 0 ≤ 1 / (m : ℝ))).add
    (hS.smul (by positivity : 0 ≤ 1 / ((m : ℝ) * K)))⟩

/-! ## Deriving the site laws from the quartet Markov model

Identify the four nucleotides with two bits. An independent edge increment is XORed into
all its descendant states. Translating a JC row by XOR gives the row started at the parent
state, since all three off-diagonal entries agree. For two paths an edge is traversed by
neither, one or both. The corresponding averaging operators commute; operators on the same
part combine by the Chapman–Kolmogorov equation. This reduces the full tree calculation to
three independent transitions, without postulating any joint probability for a pair of paths.
-/

private abbrev Base := Fin 4
private abbrev Pair := Base × Base
private abbrev Cut := Base → Bool
private abbrev Mask := Bool × Bool
private abbrev Edge := Cut × ℝ≥0

private def row (μ t : ℝ≥0) (k : Base) : ℝ := jcProb (3 * μ / 4) t 0 k

private lemma row_nonneg (μ t : ℝ≥0) (k : Base) : 0 ≤ row μ t k :=
  jcProb_nonneg (by positivity) 0 k

private lemma sum_row (μ t : ℝ≥0) : ∑ k, row μ t k = 1 := sum_jcProb _ _ _

private def edgePMF (μ t : ℝ≥0) : PMF Base := PMF.ofFintype
  (fun k ↦ ENNReal.ofReal (row μ t k)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ row_nonneg μ t k), sum_row, ENNReal.ofReal_one])

private def rootPMF : PMF Base :=
  PMF.ofFintype (fun _ ↦ ENNReal.ofReal (1/4)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    norm_num [Fin.sum_univ_four])

private def extendColumn (c : Cut) (k : Base) (χ : Base → Base) (a : Base) : Base :=
  if c a then χ a ^^^ k else χ a

private def columnPMF (μ : ℝ≥0) : List Edge → PMF (Base → Base)
  | [] => rootPMF.map (fun r _ ↦ r)
  | (c, t) :: es => (columnPMF μ es).bind fun χ ↦
    (edgePMF μ t).map (fun k ↦ extendColumn c k χ)

private def mean {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a, (p a).toReal * f a

private lemma mean_bind {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (q : α → PMF β)
    (f : β → ℝ) : mean (p.bind q) f = mean p (fun a ↦ mean (q a) f) := by
  simp only [mean, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ ↦
    ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top _)), ENNReal.toReal_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private lemma mean_map {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (g : α → β)
    (f : β → ℝ) : mean (p.map g) f = mean p (fun a ↦ f (g a)) := by
  classical
  change mean (p.bind (fun a ↦ PMF.pure (g a))) f = _
  rw [mean_bind]
  simp [mean, PMF.pure_apply, apply_ite ENNReal.toReal, ite_mul]

private def cross (c : Cut) (p : Pair) : Bool := c p.1 != c p.2

private def shift (b : Mask) (k : Base) (z : Pair) : Pair :=
  (if b.1 then z.1 ^^^ k else z.1, if b.2 then z.2 ^^^ k else z.2)

private def delta (χ : Base → Base) (p : Pair) : Base := χ p.1 ^^^ χ p.2

private lemma shift_extend (c : Cut) (p q : Pair) (k : Base) (χ : Base → Base) :
    (delta (extendColumn c k χ) p, delta (extendColumn c k χ) q) =
      shift (cross c p, cross c q) k (delta χ p, delta χ q) := by
  have h : ∀ (b d : Bool) (x y w : Base),
      ((if b then x ^^^ w else x) ^^^ (if d then y ^^^ w else y)) =
        (if b != d then (x ^^^ y) ^^^ w else x ^^^ y) := by decide
  exact Prod.ext (h ..) (h ..)

private def step (μ t : ℝ≥0) (b : Mask) (F : Pair → ℝ) (z : Pair) : ℝ :=
  ∑ k, row μ t k * F (shift b k z)

private lemma step_comm (μ s t : ℝ≥0) (b d : Mask) (F : Pair → ℝ) :
    step μ s b (step μ t d F) = step μ t d (step μ s b F) := by
  have swap : ∀ (b d : Mask) (j k : Base) (z : Pair),
      shift b j (shift d k z) = shift d k (shift b j z) := by decide
  funext z
  simp only [step, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [swap d b k j]; ring

private lemma xor_row (r t : ℝ) (i j : Base) : jcProb r t i (i ^^^ j) = jcProb r t 0 j := by
  have h : ∀ a b : Base, a = (a ^^^ b) ↔ 0 = b := by decide
  simp only [jcProb, h]

private lemma step_add (μ s t : ℝ≥0) (b : Mask) (F : Pair → ℝ) :
    step μ s b (step μ t b F) = step μ (s + t) b F := by
  have hact : ∀ (b : Mask) (i j : Base) (z : Pair),
      shift b j (shift b i z) = shift b (i ^^^ j) z := by decide
  have inv : ∀ i j : Base, (i ^^^ (i ^^^ j)) = j := by decide
  funext z
  have inner (i : Base) : (∑ j, row μ t j * F (shift b j (shift b i z))) =
      ∑ k, jcProb (3 * μ / 4) t i k * F (shift b k z) := by
    let e : Base ≃ Base := ⟨fun j ↦ i ^^^ j, fun j ↦ i ^^^ j, inv i, inv i⟩
    calc
      _ = ∑ j, jcProb (3 * μ / 4) t i (e j) * F (shift b (e j) z) := by
        simp only [e, Equiv.coe_fn_mk, xor_row, hact, row]
      _ = _ := e.sum_comp (fun k ↦ jcProb (3 * μ / 4) t i k * F (shift b k z))
  simp only [step, inner, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_mul]
  exact congrArg (· * F (shift b k z)) (sum_jcProb_mul_jcProb (3 * μ / 4) s t 0 k)

private lemma step_none (μ t : ℝ≥0) (F : Pair → ℝ) : step μ t (false, false) F = F := by
  funext z
  simp [step, shift, ← Finset.sum_mul, sum_row]

private lemma step_zero (μ : ℝ≥0) (b : Mask) (F : Pair → ℝ) : step μ 0 b F = F := by
  have h : ∀ (m : Mask) (z : Pair), shift m 0 z = z := by decide
  funext z
  simp [step, row, jcProb_zero, ite_mul, h]

private def width (sel : Cut → Bool) : List Edge → ℝ≥0
  | [] => 0
  | (c, t) :: es => if sel c then width sel es + t else width sel es

private def common (p q : Pair) := width (fun c ↦ cross c p && cross c q)
private def apart (p q : Pair) := width (fun c ↦ cross c p && !cross c q)
private def lengthOn (p : Pair) := width (fun c ↦ cross c p)

private lemma length_parts (es : List Edge) (p q : Pair) :
    lengthOn p es = apart p q es + common p q es := by
  induction es with
  | nil => simp [lengthOn, apart, common, width]
  | cons e es ih =>
    obtain ⟨c, t⟩ := e
    change (if cross c p then lengthOn p es + t else lengthOn p es) = _
    cases hp : cross c p <;> cases hq : cross c q <;>
      simp [apart, common, width, hp, hq, ih] <;> abel

private lemma common_symm (p q : Pair) : common p q = common q p := by
  simp only [common, Bool.and_comm (cross _ p)]

private lemma twoPathMean (μ : ℝ≥0) (es : List Edge) (p q : Pair) (F : Pair → ℝ) :
    mean (columnPMF μ es) (fun χ ↦ F (delta χ p, delta χ q)) =
      step μ (common p q es) (true, true) (step μ (apart p q es) (true, false)
        (step μ (apart q p es) (false, true) F)) (0, 0) := by
  induction es generalizing F with
  | nil =>
    have h : ∀ r : Base, r ^^^ r = 0 := by decide
    rw [columnPMF, mean_map]
    simp only [delta, h, common, apart, width, step_zero]
    norm_num [mean, rootPMF, Fin.sum_univ_four]
    ring
  | cons e es ih =>
    obtain ⟨c, t⟩ := e
    rw [columnPMF, mean_bind]
    simp_rw [mean_map, shift_extend]
    change mean (columnPMF μ es) (fun χ ↦ mean (edgePMF μ t)
      (fun k ↦ F (shift (cross c p, cross c q) k (delta χ p, delta χ q)))) = _
    have inner (z : Pair) : mean (edgePMF μ t) (fun k ↦ F (shift (cross c p, cross c q) k z)) =
        step μ t (cross c p, cross c q) F z := by
      simp [mean, edgePMF, step, ENNReal.toReal_ofReal (row_nonneg ..)]
    simp_rw [inner]
    rw [ih]
    cases hp : cross c p <;> cases hq : cross c q
    · simp [common, apart, width, hp, hq, step_none]
    · simp [common, apart, width, hp, hq, step_add]
    · rw [step_comm μ (apart q p es) t (false, true) (true, false), step_add]
      simp [common, apart, width, hp, hq]
    · rw [step_comm μ (apart q p es) t (false, true) (true, true),
        step_comm μ (apart p q es) t (true, false) (true, true), step_add]
      simp [common, apart, width, hp, hq]

private lemma joint_raw (μ : ℝ≥0) (es : List Edge) (p q : Pair) :
    mean (columnPMF μ es) (fun χ ↦ agreement p χ * agreement q χ) =
      ∑ k, row μ (common p q es) k * row μ (apart p q es) k * row μ (apart q p es) k := by
  have eq0 : ∀ a b : Base, (a ^^^ b) = 0 ↔ a = b := by decide
  have zeroXor : ∀ k : Base, (0 ^^^ k) = k := by decide
  let F (z : Pair) : ℝ := (if z.1 = 0 then 1 else 0) * (if z.2 = 0 then 1 else 0)
  have h := twoPathMean μ es p q F
  simpa [F, agreement, delta, shift, step, eq0, zeroXor, mul_ite, ite_mul, mul_assoc] using h

private lemma single_raw (μ : ℝ≥0) (es : List Edge) (p : Pair) :
    mean (columnPMF μ es) (agreement p) = row μ (lengthOn p es) 0 := by
  have emp : (width (fun _ ↦ false) es) = 0 := by
    induction es with
    | nil => rfl
    | cons e es ih => obtain ⟨c,t⟩ := e; simpa [width] using ih
  have sqr (χ : Base → Base) : agreement p χ * agreement p χ = agreement p χ := by
    unfold agreement; split <;> norm_num
  have h := joint_raw μ es p p
  simpa [sqr, apart, common, lengthOn, emp, row, jcProb_zero, mul_ite] using h

/-- A four-leaf genealogy: four pendant lengths, the index `k : Fin 3` of the split
`{0,k+1} | (its complement)`, and the internal length. All lengths are nonnegative;
a zero internal length includes the unresolved star tree.
Sources: Aliatimis et al. (2026), Figure 2 and Proposition 3. -/
abbrev Quartet := (Fin 4 → ℝ≥0) × Fin 3 × ℝ≥0

private structure Branch where
  cut : Cut
  time : Quartet → ℝ≥0
  measurable_time : Measurable time

private def layout : List Branch :=
  (List.ofFn fun a : Fin 4 ↦ (⟨(· == a), fun t ↦ t.1 a, by fun_prop⟩ : Branch)) ++
  (List.ofFn fun k : Fin 3 ↦ (⟨fun a ↦ a == 0 || a.val == k.val + 1,
    fun t ↦ if t.2.1 = k then t.2.2 else 0,
    Measurable.ite (measurableSet_eq_fun measurable_snd.fst measurable_const)
      measurable_snd.snd measurable_const⟩ : Branch))

private def edgesAt (bs : List Branch) (t : Quartet) : List Edge :=
  bs.map (fun b ↦ (b.cut, b.time t))

/-- The edge cuts of a quartet and their lengths: the four pendant cuts and the three possible
internal cuts; only the selected internal split carries its given length, the others have zero.
Sources: Aliatimis et al. (2026), Figure 2 and Proposition 3. -/
def Quartet.edges (t : Quartet) : List ((Fin 4 → Bool) × ℝ≥0) :=
  (List.ofFn fun a : Fin 4 ↦ ((· == a), t.1 a)) ++
    (List.ofFn fun k : Fin 3 ↦ (fun a ↦ a == 0 || a.val == k.val + 1,
      if t.2.1 = k then t.2.2 else 0))

/-- The length of the path of a leaf pair in a quartet is the sum of the nonnegative lengths of
those edges whose deletion separates the two leaves. An equal pair has path length zero.
Sources: Aliatimis et al. (2026), Figure 2 and equation (3). -/
def Quartet.path (t : Quartet) (p : Fin 4 × Fin 4) : ℝ≥0 :=
  t.edges.foldr (fun e v ↦ if e.1 p.1 != e.1 p.2 then v + e.2 else v) 0

/-- The overlap of two paths in a quartet sums the lengths of the edges separating both pairs.
This includes disjoint paths (overlap zero) and the diagonal (overlap the full path length).
Sources: Aliatimis et al. (2026), Proposition 3 and Figure 2. -/
def Quartet.shared (t : Quartet) (p q : Fin 4 × Fin 4) : ℝ≥0 :=
  t.edges.foldr (fun e v ↦ if (e.1 p.1 != e.1 p.2) && (e.1 q.1 != e.1 q.2) then v + e.2 else v) 0

private lemma path_eq (t : Quartet) (p : Pair) : t.path p = lengthOn p (edgesAt layout t) := rfl

private lemma shared_eq (t : Quartet) (p q : Pair) :
    t.shared p q = common p q (edgesAt layout t) := rfl

/-- The one-column law on a quartet with conventional substitution rate `r ≥ 0`: sample the
root uniformly from the four bases. Independently on each edge of length `s`, sample a four-state
increment with mass `jcProb r s 0 k` and XOR it into every descendant. Translating by the parent
state gives exactly its JC row. Length zero gives the identity transition, so the two inactive
splits have no effect. This construction accepts all three splits and arbitrary pendant lengths.
Sources: Aliatimis et al. (2026), Proposition 3, Figure 2 and Appendix A, equations (A21)–(A26). -/
@[no_expose] def quartetColumnLaw (r : ℝ≥0) (t : Quartet) : PMF (Fin 4 → Fin 4) :=
  columnPMF (4 * r / 3) (edgesAt layout t)

private lemma standard_rate (r : ℝ≥0) : 3 * ((4 * r / 3 : ℝ≥0) : ℝ) / 4 = (r : ℝ) := by
  push_cast
  ring

private lemma apart_coe (es : List Edge) (p q : Pair) :
    (↑(lengthOn p es) : ℝ) - ↑(common p q es) = ↑(apart p q es) := by
  rw [length_parts es p q, NNReal.coe_add]; ring

/-- On any quartet, with a uniform root and independent four-state Jukes–Cantor transitions
of conventional rate `r ≥ 0`, the probability that the two leaf bases agree is
`1/4 + 3/4 exp(-4 r d/3)`, where `d` is the sum of the separating edge lengths.
Sources: Aliatimis et al. (2026), Appendix A, equation (A22), with the rate convention of
Jukes and Cantor (1969). -/
theorem quartet_agreement (r : ℝ≥0) (t : Quartet) (p : Fin 4 × Fin 4) :
    (∫ χ, agreement p χ ∂(quartetColumnLaw r t).toMeasure) =
      1 / 4 + 3 / 4 * exp (-4 * r * t.path p / 3) := by
  rw [PMF.integral_eq_sum]
  change mean (columnPMF (4 * r / 3) (edgesAt layout t)) (agreement p) = _
  rw [single_raw, row, standard_rate]
  simp [jcProb, path_eq]

/-- On a quartet with a uniform root, nonnegative branch lengths and independent JC transitions
at conventional rate `r ≥ 0`, let `d` be the shared length of two leaf paths. The probability
of both agreements is the sum over the four shared increments of the product of the JC rows
on `d`, `g₁-d`, and `g₂-d`. This includes repeated leaves, the diagonal and disjoint paths.
Sources: Aliatimis et al. (2026), Proposition 3 and Appendix A, equations (A23)–(A26). -/
theorem quartet_jointAgreement (r : ℝ≥0) (t : Quartet) (p q : Fin 4 × Fin 4) :
    (∫ χ, agreement p χ * agreement q χ ∂(quartetColumnLaw r t).toMeasure) =
      ∑ k : Fin 4, jcProb r (t.shared p q) 0 k *
        jcProb r ((t.path p : ℝ) - t.shared p q) 0 k *
        jcProb r ((t.path q : ℝ) - t.shared p q) 0 k := by
  rw [PMF.integral_eq_sum]
  change mean (columnPMF (4 * r / 3) (edgesAt layout t)) _ = _
  rw [joint_raw]
  simp only [row, standard_rate, path_eq, shared_eq, apart_coe]
  rw [common_symm p q, apart_coe]

private lemma measurable_column (μ : ℝ≥0) (bs : List Branch) (χ : Base → Base) :
    Measurable (fun t ↦ columnPMF μ (edgesAt bs t) χ) := by
  classical
  induction bs generalizing χ with
  | nil => exact measurable_const
  | cons b bs ih =>
    simp only [edgesAt, List.map_cons, columnPMF, PMF.bind_apply, PMF.map_apply, tsum_fintype]
    apply Finset.measurable_fun_sum
    intro x _
    apply (ih x).mul
    apply Finset.measurable_fun_sum
    intro k _
    split_ifs
    · simp only [edgePMF, PMF.ofFintype_apply, row, jc_step]
      have hb := b.measurable_time
      split_ifs <;> fun_prop
    · exact measurable_const

private def quartetKernel (r : ℝ≥0) : Kernel Quartet (Fin 4 → Fin 4) where
  toFun t := (quartetColumnLaw r t).toMeasure
  measurable' := by
    classical
    apply Measure.measurable_of_measurable_coe
    intro s _
    simp only [PMF.toMeasure_apply_fintype]
    apply Finset.measurable_fun_sum
    intro χ _
    by_cases h : χ ∈ s
    · simp only [Set.indicator_of_mem h, quartetColumnLaw]
      exact measurable_column (4 * r / 3) layout χ
    · simp [Set.indicator_of_notMem h, measurable_const]

private instance (r : ℝ≥0) : IsMarkovKernel (quartetKernel r) :=
  ⟨fun t ↦ (inferInstance : IsProbabilityMeasure (quartetColumnLaw r t).toMeasure)⟩

open scoped unitInterval

private def drawQuartet (r : ℝ≥0) : Quartet → I → (Fin 4 → Fin 4) :=
  (quartetKernel r).exists_measurable_map_eq_unitInterval.choose

private lemma draw_spec (r : ℝ≥0) : Measurable (Function.uncurry (drawQuartet r)) ∧
    ∀ t, volume.map (drawQuartet r t) = (quartetColumnLaw r t).toMeasure :=
  (quartetKernel r).exists_measurable_map_eq_unitInterval.choose_spec

private lemma draw_integral (r : ℝ≥0) (t : Quartet) (F : (Fin 4 → Fin 4) → ℝ) :
    (∫ u, F (drawQuartet r t u)) = ∫ χ, F χ ∂(quartetColumnLaw r t).toMeasure := by
  rw [← (draw_spec r).2 t, integral_map (draw_spec r).1.of_uncurry_left.aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable (f := F))]

/-- The `SiteModel` induced by the uniform-root quartet JC experiment with substitution rate
`r ≥ 0` (exponential rate `4r/3`). Conditional on a quartet, a uniform seed in `[0,1]` realizes
its exact joint column law. Genealogies can therefore have any probability distribution over
all splits and all nonnegative lengths in `covariance_distance`, without one-site moment
hypotheses. Both agreement identities are proved from the independent edge transitions.
Sources: Aliatimis et al. (2026), Propositions 3 and 5, equations (3), (4) and (8)–(11). -/
@[no_expose] def quartetSiteModel (r : ℝ≥0) : SiteModel (Fin 4) Quartet I volume (4 * r / 3) where
  base := Function.uncurry (drawQuartet r)
  measurable_base _ := (draw_spec r).1.eval
  path p t := t.path p
  overlap p q t := t.shared p q
  overlap_le p q t := by
    apply le_min
    · rw [shared_eq, path_eq, length_parts _ p q]
      exact le_add_self
    · rw [shared_eq, path_eq, common_symm p q, length_parts _ q p]
      exact le_add_self
  single p t := by
    change (∫ u, agreement p (drawQuartet r t u)) = _
    rw [draw_integral, quartet_agreement, standard_rate]
    simp [jcProb]
  joint p q t := by
    change (∫ u, (fun χ ↦ agreement p χ * agreement q χ) (drawQuartet r t u)) = _
    rw [draw_integral r t (fun χ ↦ agreement p χ * agreement q χ),
      quartet_jointAgreement, standard_rate]

/-- At each quartet and each conventional JC rate `r ≥ 0`, the whole simulated column, not
just its first two agreement moments, has the uniform-root independent-edge Markov law.
Sources: Aliatimis et al. (2026), “Gene tree reconstruction from base sequences” and Appendix A. -/
theorem quartetSiteModel_law (r : ℝ≥0) (t : Quartet) :
    volume.map (fun u ↦ (quartetSiteModel r).base (t, u)) = (quartetColumnLaw r t).toMeasure :=
  (draw_spec r).2 t

/-- **Sampling covariance for the quartet Markov experiment.** Let `P` be any probability
law on quartet genealogies, `r ≥ 0` the conventional JC rate, and `m,K > 0` the numbers of
independent loci and conditionally independent sites per locus. With `λ = 4r/3`, the covariance
of the two observed METAL distances is the tree covariance of their exponential path lengths
scaled by `9/(16m)`, plus the expected substitution term scaled by `3/(16mK)`. No hypothesis
on the marginal or joint agreement probabilities is required.
Sources: Aliatimis et al. (2026), Propositions 3 and 5, equations (4) and (8)–(11). -/
theorem quartet_covariance_distance (P : Measure Quartet) [IsProbabilityMeasure P] (r : ℝ≥0)
    {m K : ℕ} (hm : 0 < m) (hK : 0 < K) (p q : Fin 4 × Fin 4) :
    let rate : ℝ := 4 * r / 3
    let M := quartetSiteModel r
    cov[fun z ↦ distance p (fun (i : Fin m) (j : Fin K) ↦ M.base ((z i).1, (z i).2 j)),
        fun z ↦ distance q (fun i j ↦ M.base ((z i).1, (z i).2 j));
        Measure.pi (fun _ ↦ P.prod (Measure.pi (fun _ ↦ (volume : Measure I))))] =
      1 / m * (9 / 16 * cov[fun t ↦ exp (-rate * t.path p), fun t ↦ exp (-rate * t.path q); P]) +
      1 / ((m : ℝ) * K) * (3 / 16 * ∫ t, exp (-rate * ((t.path p : ℝ) + t.path q)) *
        (exp (2 * rate * t.shared p q) + 2 * exp (rate * t.shared p q) - 3) ∂P) :=
  covariance_distance P (quartetSiteModel r) hm hK p q

end Phylogenetics.Metal
