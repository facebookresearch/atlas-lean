/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Tactic

/-!
# Lévy's equivalence for independent ordered products

Separate the first hit from the unused increments to bound a finite-window hitting
probability. Applied to late blocks, this promotes the Cauchy criterion in probability to
an almost-sure Cauchy criterion. Products are taken in their original order.
-/

noncomputable section
namespace ProbabilityTheory.LevyEquivalence
open MeasureTheory Filter Set Topology
open scoped ENNReal
variable {Ω G : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Monoid G] [MetricSpace G] [mG : MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [ContinuousMul G]
private abbrev S (X : ℕ → Ω → G) (k : ℕ) (ω : Ω) := (List.ofFn fun i : Fin k ↦ X i.val ω).prod
private abbrev coord (X : ℕ → Ω → G) (i : ℕ) := mG.comap (X i)
private abbrev info (X : ℕ → Ω → G) (t : Set ℕ) := ⨆ i ∈ t, coord X i
omit mΩ in
private lemma meas_block {m : MeasurableSpace Ω} (X : ℕ → Ω → G) (k : ℕ)
    (h : ∀ i < k, Measurable[m] (X i)) : Measurable[m] (S X k) := by
  let fs := List.ofFn fun i : Fin k ↦ X i.val
  have hfs : ∀ f ∈ fs, Measurable[m] f := by
    intro f hf; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf; exact h _ i.isLt
  simpa only [fs, List.map_ofFn, Function.comp_def, S] using fs.measurable_fun_prod hfs
omit mΩ [MetricSpace G] mG [BorelSpace G] [SecondCountableTopology G] [ContinuousMul G] in
private lemma split_at (X : ℕ → Ω → G) (k j : ℕ) (ω : Ω) :
    S X (k + j) ω = S X k ω * S (fun i ↦ X (k + i)) j ω := by
  simp [S, List.ofFn_add, List.prod_append]
omit mΩ [Monoid G] [MetricSpace G] [BorelSpace G] [SecondCountableTopology G] [ContinuousMul G] in
private lemma visible (X : ℕ → Ω → G) {i : ℕ} {t : Set ℕ} (hi : i ∈ t) :
    Measurable[info X t] (X i) :=
  measurable_iff_comap_le.2 (le_iSup_of_le i (le_iSup_of_le hi le_rfl))

private abbrev hit (X : ℕ → Ω → G) (A : Set G) (m k : ℕ) :=
  {ω | S X k ω ∈ A ∧ ∀ j, m ≤ j → j < k → S X j ω ∉ A}
omit mΩ in
private lemma meas_hit (X : ℕ → Ω → G) {A : Set G} (hA : MeasurableSet A) (m k : ℕ) :
    MeasurableSet[info X (Iio k)] (hit X A m k) := by
  have H (j : ℕ) (hj : j ≤ k) := meas_block X j (fun i hi ↦ visible X (t := Iio k) (hi.trans_le hj))
  unfold hit; rw [Set.ofPred_and]; apply MeasurableSet.inter ((H k le_rfl) hA)
  simp only [Set.ofPred_forall]; apply MeasurableSet.iInter; intro j
  apply MeasurableSet.iInter; intro _; apply MeasurableSet.iInter; intro hj
  exact ((H j hj.le) hA).compl

private lemma maximal (X : ℕ → Ω → G) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hiso : ∀ x : G, Isometry (x * ·)) {m n : ℕ} {A B : Set G} (hA : MeasurableSet A)
    {b c : ℝ} (hs : ∀ k ∈ Finset.Icc m n, c ≤ P.real {ω | dist (S X k ω) (S X n ω) ≤ b})
    (hB : ∀ x ∈ A, ∀ y, dist x y ≤ b → y ∈ B) :
    P.real {ω | ∃ k ∈ Finset.Icc m n, S X k ω ∈ A} * c ≤ P.real (S X n ⁻¹' B) := by
  classical
  let I := Finset.Icc m n
  let F := hit X A m
  let R (k : ℕ) := {ω | dist (S X k ω) (S X n ω) ≤ b}
  have hle (t : Set ℕ) : info X t ≤ mΩ := iSup_le fun i ↦ iSup_le fun _ ↦ (hm i).comap_le
  have hf k : MeasurableSet (F k) := hle _ _ (meas_hit X hA m k)
  have hrem (k) (hk : k ≤ n) : MeasurableSet[info X (Iio k)ᶜ] (R k) := by
    have he (ω) : dist (S X k ω) (S X n ω) = dist 1 (S (fun i ↦ X (k + i)) (n - k) ω) := by
      have hs := split_at X k (n - k) ω; rw [Nat.add_sub_of_le hk] at hs; rw [hs]
      simpa using (hiso (S X k ω)).dist_eq 1 (S (fun i ↦ X (k + i)) (n - k) ω)
    have hme : Measurable[info X (Iio k)ᶜ] (S (fun i ↦ X (k + i)) (n - k)) :=
      meas_block _ _ fun i _ ↦ visible X (t := (Iio k)ᶜ) (show ¬ k + i < k by omega)
    simp only [R, he]
    exact hme (measurableSet_le (measurable_const.dist measurable_id) measurable_const)
  have hd : (↑I : Set ℕ).PairwiseDisjoint F := by
    intro k hk j hj hne; rw [Function.onFun, Set.disjoint_left]; intro ω h₁ h₂
    rcases lt_or_gt_of_ne hne with h | h
    · exact h₂.2 k (Finset.mem_Icc.1 hk).1 h h₁.1
    · exact h₁.2 j (Finset.mem_Icc.1 hj).1 h h₂.1
  have he : {ω | ∃ k ∈ I, S X k ω ∈ A} = ⋃ k ∈ I, F k := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; constructor
    · rintro ⟨j, hj, hω⟩; have hex : ∃ k, k ∈ I ∧ S X k ω ∈ A := ⟨j, hj, hω⟩
      obtain ⟨hk, ha⟩ := Nat.find_spec hex
      exact ⟨Nat.find hex, hk, ha, fun i hmi hik hiA ↦
        Nat.find_min hex hik ⟨Finset.mem_Icc.2
          ⟨hmi, hik.le.trans (Finset.mem_Icc.1 hk).2⟩, hiA⟩⟩
    · rintro ⟨k, hk, h⟩; exact ⟨k, hk, h.1⟩
  rw [he, measureReal_biUnion_finset hd (fun k _ ↦ hf k), Finset.sum_mul]
  -- Independence applies at each deterministic first-hit time, not at a random index.
  have hind k := indep_biSup_compl (fun i ↦ (hm i).comap_le) hi (Iio k)
  have hcomp (k) (hk : k ∈ I) : P.real (F k ∩ R k) = P.real (F k) * P.real (R k) := by
    have he := ((hind k).indepSet_of_measurableSet (meas_hit X hA m k)
      (hrem k (Finset.mem_Icc.1 hk).2)).measure_inter_eq_mul
    change P (F k ∩ R k) = P (F k) * P (R k) at he
    simp only [measureReal_def, he, ENNReal.toReal_mul]
  have hd' : (↑I : Set ℕ).PairwiseDisjoint (fun k ↦ F k ∩ R k) :=
    fun i hi j hj hn ↦ (hd hi hj hn).mono inter_subset_left inter_subset_left
  calc _ ≤ ∑ k ∈ I, P.real (F k ∩ R k) := by
         apply Finset.sum_le_sum; intro k hk; rw [hcomp k hk]
         exact mul_le_mul_of_nonneg_left (hs k hk) measureReal_nonneg
       _ = _ := (measureReal_biUnion_finset hd'
         (fun k hk ↦ (hf k).inter (hle _ _ (hrem k (Finset.mem_Icc.1 hk).2)))).symm
       _ ≤ _ := by
         apply measureReal_mono (μ := P) _ (measure_ne_top _ _); intro ω h
         obtain ⟨k, hk, hf, hr⟩ := Set.mem_iUnion₂.1 h; exact hB _ hf.1 _ hr

/-- **Mogul’skii–Ottaviani–Skorohod bounds for independent products.**
Let $S_k$ be the ordered product of the first $k$ independent measurable increments in a separable
metric monoid with continuous multiplication and isometric left translations, with $S_0=1$.
Fix a center $z$, real numbers $a,b,c$, and nonnegative integers $m,n$.
If $c\le \Pr(d(S_k,S_n)\le b)$ for every $m\le k\le n$, the chance of coming within $a$ of
$z$ during that window, times $c$, is at most $\Pr(d(S_n,z)\le a+b)$. The chance of reaching
distance at least $a$, times $c$, is at most $\Pr(d(S_n,z)\ge a-b)$.

Sources:
- A. Khare and B. Rajaratnam, *Probability inequalities and tail estimates for metric semigroups*,
  [§2, Proposition 2.7, pp. 5–6](https://arxiv.org/pdf/1506.02605v3#page=6), for both inequalities
  for a bi-invariant distance.
- A. Khare, *Probability inequalities for strongly left-invariant metric semigroups/monoids*,
  [Remark 1.2, p. 2](https://arxiv.org/pdf/2307.03125v1#page=2) and
  [§4, Propositions 4.3–4.4, p. 9](https://arxiv.org/pdf/2307.03125v1#page=9). Proposition 4.4
  gives both window bounds for left-invariant monoids, with nonnegative thresholds, $1\le m\le n$,
  and the minimum remainder probability as factor. Here the initial multiplier is the identity,
  the factor can be any lower bound, and real thresholds and time zero are allowed. -/
public theorem _root_.ProbabilityTheory.ottaviani_skorohod_products
    (X : ℕ → Ω → G) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hiso : ∀ x : G, Isometry (x * ·)) (m n : ℕ) (z : G) (a b c : ℝ)
    (hs : ∀ k ∈ Finset.Icc m n, c ≤ P.real {ω | dist ((List.ofFn fun i : Fin k ↦ X i.val ω).prod)
      ((List.ofFn fun i : Fin n ↦ X i.val ω).prod) ≤ b}) :
    let T (j : ℕ) (ω : Ω) := (List.ofFn fun i : Fin j ↦ X i.val ω).prod
    P.real {ω | ∃ k ∈ Finset.Icc m n, dist (T k ω) z ≤ a} * c ≤
      P.real {ω | dist (T n ω) z ≤ a + b} ∧
    P.real {ω | ∃ k ∈ Finset.Icc m n, a ≤ dist (T k ω) z} * c ≤
      P.real {ω | a - b ≤ dist (T n ω) z} := by
  intro T; constructor
  · exact maximal X hm hi hiso (A := {x | dist x z ≤ a})
      (B := {y | dist y z ≤ a + b})
      (measurableSet_le (measurable_id.dist measurable_const) measurable_const)
      hs fun x hx y hy ↦ by
      change dist x z ≤ a at hx; change dist y z ≤ a + b; linarith [dist_triangle_left y z x]
  · exact maximal X hm hi hiso (A := {x | a ≤ dist x z})
      (B := {y | a - b ≤ dist y z})
      (measurableSet_le measurable_const (measurable_id.dist measurable_const))
      hs fun x hx y hy ↦ by
      change a ≤ dist x z at hx; change a - b ≤ dist y z; linarith [dist_triangle x y z]

private abbrev bad (X : ℕ → Ω → G) (ε : ℝ) := {ω | ∀ N : ℕ, ∃ i ≥ N, ∃ j ≥ N,
  ε ≤ dist (S X i ω) (S X j ω)}
private abbrev cauchyProb (X : ℕ → Ω → G) (P : Measure Ω) :=
  ∀ ε > 0, ∀ η > 0, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, P.real {ω | ε ≤ dist (S X i ω) (S X j ω)} < η

private lemma bad_null (X : ℕ → Ω → G) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hiso : ∀ x : G, Isometry (x * ·)) (h : cauchyProb X P) (ε : ℝ) (hε : 0 < ε) :
    P (bad X ε) = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top P _)).1; apply le_antisymm _ measureReal_nonneg
  apply le_of_forall_pos_le_add; intro η hη
  obtain ⟨N, hN⟩ := h (ε / 4) (by positivity) (min (η / 2) (1 / 2))
    (lt_min (by positivity) (by norm_num))
  let U i := X (N + i)
  let A (n : ℕ) := {ω | ∃ k ∈ Finset.Icc 0 n, ε / 2 ≤ dist (S U k ω) 1}
  have he (k j : ℕ) (ω : Ω) : dist (S X (N + k) ω) (S X (N + j) ω) = dist (S U k ω) (S U j ω) := by
    rw [split_at X N k, split_at X N j]; exact (hiso _).dist_eq ..
  have hz (ω : Ω) : S U 0 ω = 1 := by simp [S]
  have hp (k j : ℕ) : P.real {ω | ε / 4 ≤ dist (S U k ω) (S U j ω)} < min (η / 2) (1 / 2) := by
    simpa only [he] using hN (N + k) (by omega) (N + j) (by omega)
  have hA (n : ℕ) : P.real (A n) ≤ η := by
    have hc (k : ℕ) : 1 / 2 ≤ P.real {ω | dist (S U k ω) (S U n ω) ≤ ε / 4} := by
      let C := {ω | ε / 4 ≤ dist (S U k ω) (S U n ω)}
      have hsm (i) : Measurable (S U i) := meas_block _ _ fun j _ ↦ hm _
      have hC : MeasurableSet C := measurableSet_le measurable_const ((hsm k).dist (hsm n))
      have hcmp : Cᶜ ⊆ {ω | dist (S U k ω) (S U n ω) ≤ ε / 4} := by
        intro ω hh; change ¬ ε / 4 ≤ dist (S U k ω) (S U n ω) at hh; exact (not_le.1 hh).le
      have h₁ := measureReal_mono (μ := P) hcmp; rw [measureReal_compl hC, probReal_univ] at h₁
      have h₂ : P.real C < 1 / 2 := (hp k n).trans_le (min_le_right ..); linarith
    have hmax := (ottaviani_skorohod_products U (fun i ↦ hm _)
      (hi.precomp (fun _ _ hh ↦ Nat.add_left_cancel hh)) hiso
      0 n 1 (ε / 2) (ε / 4) (1 / 2) (fun k _ ↦ hc k)).2
    change P.real (A n) * (1 / 2) ≤ P.real {ω | ε / 2 - ε / 4 ≤ dist (S U n ω) 1} at hmax
    rw [show ε / 2 - ε / 4 = ε / 4 by ring] at hmax
    have hh := (hp n 0).trans_le (min_le_left ..); simp_rw [hz] at hh; linarith
  -- Continuity from below removes the finite horizon before bounding the Cauchy failure.
  have hmono : Monotone A := fun i j hij ω ⟨k, hk, hh⟩ ↦
    ⟨k, Finset.Icc_subset_Icc le_rfl hij hk, hh⟩
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top P (⋃ n, A n))).comp
    (tendsto_measure_iUnion_atTop (μ := P) hmono)
  have hsub : bad X ε ⊆ ⋃ n, A n := by
    intro ω hω; obtain ⟨i, hi', j, hj', hh⟩ := hω N
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi'; obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj'
    rw [he] at hh
    have hd := dist_triangle_right (S U k ω) (S U l ω) 1
    have hor : ε / 2 ≤ dist (S U k ω) 1 ∨ ε / 2 ≤ dist (S U l ω) 1 := by by_contra! hg; linarith
    rcases hor with hg | hg
    · exact Set.mem_iUnion.2 ⟨k, k, Finset.mem_Icc.2 ⟨Nat.zero_le _, le_rfl⟩, hg⟩
    · exact Set.mem_iUnion.2 ⟨l, l, Finset.mem_Icc.2 ⟨Nat.zero_le _, le_rfl⟩, hg⟩
  rw [zero_add]
  exact (measureReal_mono (μ := P) hsub).trans (le_of_tendsto hlim (Eventually.of_forall hA))

private lemma cauchy_ae (X : ℕ → Ω → G) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hiso : ∀ x : G, Isometry (x * ·)) (h : cauchyProb X P) :
    ∀ᵐ ω ∂P, CauchySeq (fun n ↦ S X n ω) := by
  have hh (k : ℕ) := measure_eq_zero_iff_ae_notMem.1
    (bad_null X hm hi hiso h (1 / (k + 1)) (by positivity))
  filter_upwards [ae_all_iff.2 hh] with ω hω; rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hh := hω k
  change ¬ ∀ N : ℕ, ∃ i ≥ N, ∃ j ≥ N, 1 / ((k : ℝ) + 1) ≤ dist (S X i ω) (S X j ω) at hh
  push Not at hh; obtain ⟨N, hN⟩ := hh; exact ⟨N, fun i hi j hj ↦ (hN i hi j hj).trans hk⟩

omit mG [BorelSpace G] [SecondCountableTopology G] [ContinuousMul G] in
private lemma prob_cauchy (X : ℕ → Ω → G) (Y : Ω → G) (h : TendstoInMeasure P (S X) atTop Y) :
    cauchyProb X P := by
  intro ε hε η hη
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendstoInMeasure_iff_measureReal_dist.1 h (ε / 2) (by positivity)).eventually_lt_const
      (half_pos hη))
  refine ⟨N, fun i hi j hj ↦ ?_⟩
  have he : {ω | ε ≤ dist (S X i ω) (S X j ω)} ⊆
      {ω | ε / 2 ≤ dist (S X i ω) (Y ω)} ∪ {ω | ε / 2 ≤ dist (S X j ω) (Y ω)} := by
    intro ω hω; change ε ≤ _ at hω; by_contra hh
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hh
    linarith [dist_triangle_right (S X i ω) (S X j ω) (Y ω)]
  exact (measureReal_mono (μ := P) he).trans_lt
    ((measureReal_union_le _ _).trans_lt (by linarith [hN i hi, hN j hj]))

/-- **Lévy's equivalence for independent products.** For independent measurable increments
in a separable metric monoid with continuous multiplication and isometric left translations,
let $Y$ be any specified map from the sample space to the monoid, not assumed measurable. The
ordered partial products converge in probability to $Y$ if and only if they converge almost
surely to $Y$. Convergence in probability is Mathlib's `TendstoInMeasure`, which measures the
possibly nonmeasurable distance events by outer probability. Neither moments nor identical
distributions are required.

Sources:
- A. Khare and B. Rajaratnam, *Probability inequalities and tail estimates for metric semigroups*,
  [§2, Theorem 2.1, p. 4](https://arxiv.org/pdf/1506.02605v3#page=4), for complete separable
  semigroups with bi-invariant distance.
- A. Khare, *Probability inequalities for strongly left-invariant metric semigroups/monoids*,
  [§4, Theorem 4.1, p. 9](https://arxiv.org/pdf/2307.03125v1#page=9), extends the equivalence
  to the complete left-invariant case. Both sources take the limit to be a random element; the
  statement for an arbitrary, possibly nonmeasurable, specified limit $Y$, without completeness,
  is proved here. -/
public theorem _root_.ProbabilityTheory.levy_independent_product_equivalence
    (X : ℕ → Ω → G) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hiso : ∀ x : G, Isometry (x * ·)) (Y : Ω → G) :
    let T (n : ℕ) (ω : Ω) := (List.ofFn fun i : Fin n ↦ X i.val ω).prod
    TendstoInMeasure P T atTop Y ↔ ∀ᵐ ω ∂P, Tendsto (fun n ↦ T n ω) atTop (𝓝 (Y ω)) := by
  intro T; constructor
  · intro h; obtain ⟨u, hu, hsub⟩ := h.exists_seq_tendsto_ae
    filter_upwards [cauchy_ae X hm hi hiso (prob_cauchy X Y h), hsub] with ω hc hω
    exact tendsto_nhds_of_cauchySeq_of_subseq hc hu.tendsto_atTop hω
  · exact tendstoInMeasure_of_tendsto_ae fun n ↦
      (meas_block X n fun i _ ↦ hm i).aestronglyMeasurable

private abbrev convSet (X : ℕ → Ω → G) := {ω | ∃ y : G, Tendsto (fun n ↦ S X n ω) atTop (𝓝 y)}

/-- **Convergence or divergence of independent ordered products.** In a complete separable
metric monoid with continuous multiplication and isometric left translations, let $S_n$
be the ordered products of independent measurable increments. Exactly one case occurs:
the partial products converge almost surely and in probability to a measurable random
element; or the set of convergent paths is null and the products are not
Cauchy in probability. A positive probability of pathwise convergence already implies the
first case.

Sources:
- A. Khare and B. Rajaratnam, *Probability inequalities and tail estimates for metric semigroups*,
  [§2, Theorem 2.1 and its proof, pp. 4–6](https://arxiv.org/pdf/1506.02605v3#page=4), for the
  bi-invariant case and the zero–one law for convergence.
- A. Khare, *Probability inequalities for strongly left-invariant metric semigroups/monoids*,
  [§4, Theorem 4.1, p. 9](https://arxiv.org/pdf/2307.03125v1#page=9), for the complete
  left-invariant case and its almost-sure divergence alternative. Here the convergent branch
  supplies a measurable limit on the original space, and the divergent branch explicitly
  negates the two-index Cauchy criterion in probability. -/
public theorem _root_.ProbabilityTheory.levy_independent_product_dichotomy [CompleteSpace G]
    (X : ℕ → Ω → G) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hiso : ∀ x : G, Isometry (x * ·)) :
    let T (n : ℕ) (ω : Ω) := (List.ofFn fun i : Fin n ↦ X i.val ω).prod
    let C := {ω | ∃ y : G, Tendsto (fun n ↦ T n ω) atTop (𝓝 y)}
    (P C = 1 ∧ ∃ Y : Ω → G, Measurable Y ∧ TendstoInMeasure P T atTop Y ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ T n ω) atTop (𝓝 (Y ω))) ∨
    (P C = 0 ∧ ∃ ε > 0, ∃ η > 0, ∀ N : ℕ, ∃ i ≥ N, ∃ j ≥ N,
      η ≤ P.real {ω | ε ≤ dist (T i ω) (T j ω)}) := by
  intro T C
  have hT (n : ℕ) : Measurable (T n) := meas_block X n fun i _ ↦ hm i
  have hC : MeasurableSet C := measurableSet_exists_tendsto hT
  have htail : MeasurableSet[limsup (coord X) atTop] C := by
    rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]; intro m
    let U i := X (m + i)
    -- Removing a prefix does not change distances between the remaining partial products.
    have he : C = convSet U := by
      ext ω
      have he' : CauchySeq (fun n ↦ S X n ω) ↔ CauchySeq (fun n ↦ S U n ω) := by
        rw [← cauchySeq_shift (u := fun n ↦ S X n ω) m, Metric.cauchySeq_iff, Metric.cauchySeq_iff]
        have hd (i j : ℕ) : dist (S X (i + m) ω) (S X (j + m) ω) = dist (S U i ω) (S U j ω) := by
          rw [Nat.add_comm i m, Nat.add_comm j m, split_at, split_at X m]; exact (hiso _).dist_eq ..
        simp only [hd]
      exact ⟨fun ⟨_, h⟩ ↦ cauchySeq_tendsto_of_complete (he'.1 h.cauchySeq),
        fun ⟨_, h⟩ ↦ cauchySeq_tendsto_of_complete (he'.2 h.cauchySeq)⟩
    have hsm (j) : Measurable[info X (Ici m)] (S U j) :=
      meas_block U j (fun i _ ↦ visible X (t := Ici m) (Nat.le_add_right m i))
    rw [he]
    exact @measurableSet_exists_tendsto ℕ G Ω (info X (Ici m)) _ _ _ _ _ _ atTop _ (S U) hsm
  rcases measure_zero_or_one_of_measurableSet_limsup_atTop
    (fun i ↦ (hm i).comap_le) hi htail with h0 | h1
  · right; refine ⟨h0, ?_⟩
    have hnot : ¬cauchyProb X P := by
      intro h; have hc := cauchy_ae X hm hi hiso h
      have hpos := (mem_ae_iff_prob_eq_one hC).1
        (hc.mono fun ω hω ↦ cauchySeq_tendsto_of_complete hω)
      exact zero_ne_one (h0.symm.trans hpos)
    unfold cauchyProb at hnot; push Not at hnot; exact hnot
  · left; refine ⟨h1, ?_⟩
    let Y (ω : Ω) := atTop.limUnder (fun n ↦ T n ω)
    have hmY : Measurable Y :=
      (StronglyMeasurable.limUnder (l := atTop) (fun n ↦ (hT n).stronglyMeasurable)).measurable
    have hY : ∀ᵐ ω ∂P, Tendsto (fun n ↦ T n ω) atTop (𝓝 (Y ω)) := by
      filter_upwards [(mem_ae_iff_prob_eq_one hC).2 h1] with ω ⟨y, hy⟩
      exact hy.cauchySeq.tendsto_limUnder
    exact ⟨Y, hmY, (levy_independent_product_equivalence X hm hi hiso Y).2 hY, hY⟩

end ProbabilityTheory.LevyEquivalence
