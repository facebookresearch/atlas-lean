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
open scoped NNReal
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
  PMF.ofFintype (fun _ ↦ (1 / 4 : ℝ≥0∞)) (by norm_num [Fin.sum_univ_four])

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
  simp [mean, PMF.pure_apply]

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
      _ = _ := e.sum_comp _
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
      simp [apart, common, width, hp, hq, ih, add_right_comm]

private lemma common_symm (p q : Pair) : common p q = common q p := by
  simp only [common, Bool.and_comm (cross _ p)]

private lemma twoPathMean (μ : ℝ≥0) (es : List Edge) (p q : Pair) (F : Pair → ℝ) :
    mean (columnPMF μ es) (fun χ ↦ F (delta χ p, delta χ q)) =
      step μ (common p q es) (true, true) (step μ (apart p q es) (true, false)
        (step μ (apart q p es) (false, true) F)) (0, 0) := by
  induction es generalizing F with
  | nil =>
    have h : ∀ r : Base, r ^^^ r = 0 := by decide
    simp [columnPMF, mean_map, delta, h, common, apart, width, step_zero, mean, rootPMF,
      PMF.ofFintype_apply, Fin.sum_univ_four]
    <;> ring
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

end Phylogenetics.Metal
