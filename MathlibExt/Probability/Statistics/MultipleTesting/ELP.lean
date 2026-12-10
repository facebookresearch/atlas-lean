/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MultipleTesting.Adaptive.EValues

/-!
# The e-value linear program for non-redundant discoveries

Groups $A_1, \dots, A_n \subseteq \{1, \dots, p\}$ of individual hypotheses, for instance the
groups of several partitions of the hypotheses at different resolutions, each carry an e-value
$e_i$ and a weight $w_i$. The e-value linear program (eLP) of Gablenz and Sabatti rejects a set
$R$ of groups of largest total weight among the sets that are self-consistent at level $\alpha$
(every $i \in R$ has $n \le \alpha |R| e_i$) and whose groups are pairwise disjoint, so that the
discoveries are not redundant. Self-consistency bounds the false discovery proportion by
$(\alpha / n) \sum_{i \in H_0} e_i$, so the false discovery rate is at most $\alpha$ whenever the
null e-values are relaxed e-values, $\sum_{i \in H_0} \mathbb{E}[e_i] \le n$, under any
dependence.

## Main definitions

* `eLPRejections A w e α`: the solutions of the e-value linear program, written as its integer
  program.

## Main results

* `eLPRejections_nonempty_and_mem_iff`: for $\alpha \ge 0$ and nonnegative e-values, the program
  has a solution, and its solutions are the self-consistent sets with pairwise disjoint groups
  whose weight is at least that of every such set.
* `integral_falseDiscoveryProportion_le_of_relaxed`: for $\alpha \ge 0$ and nonnegative, almost
  everywhere measurable null statistics that are relaxed e-values, a self-consistent procedure
  with an almost everywhere measurable false discovery proportion has false discovery rate at
  most $\alpha$.
* `integral_falseDiscoveryProportion_eLPRejections_le`: under the same hypotheses, so does every
  choice of solutions of the program at each outcome.
* `eLPRejections_eq_singleton_eBHRejections`: for pairwise disjoint groups, positive weights,
  $\alpha \ge 0$ and nonnegative e-values, the program has one solution, the e-BH rejection set.

## Implementation notes

* A rejection set is a finite set $R$ of group indices; the program's indicator variables are
  $x_i = 1$ for $i \in R$ and $x_i = 0$ otherwise, so $\sum_k x_k = |R|$.
* Ties are possible, so `eLPRejections` is the set of all solutions; the false discovery rate
  results hold for every choice of a solution at each outcome.
* The definition takes any groups (not necessarily distinct), real weights, real e-values and a
  real level; the results state the hypotheses they use.
* Expectations of the nonnegative null e-values are lower integrals in $[0, \infty]$, as in
  `IsEValue`, so the relaxed condition needs no integrability hypothesis.

## References

* P. Gablenz and C. Sabatti, *Catch me if you can: signal localization with knockoff
  e-values*, Journal of the Royal Statistical Society Series B 87(1) (2025), 56–73,
  <https://doi.org/10.1093/jrsssb/qkae042>, read in its full text on Europe PMC (PMC11809227):
  Section 3 (equation (6), Procedure 1, equations (7a)–(7d) and the paragraph after them,
  Remark 3) and Section 4 (relaxed e-values, Theorem 1). The proof of Theorem 1 is in its online
  Appendix A (not read).
* The same paper as arXiv:2306.09976 (not read).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.MultipleTesting

open MeasureTheory

variable {n p : ℕ}

/-- **The e-value linear program.** Let $n$ and $p$ be natural numbers, let
$A_1, \dots, A_n \subseteq \{1, \dots, p\}$ be groups of individual hypotheses, not necessarily
distinct, and let $w_1, \dots, w_n$ (the weights), $e_1, \dots, e_n$ (the e-values of the groups)
and $\alpha$ (the level) be real numbers. For a set $R \subseteq \{1, \dots, n\}$ of rejected
groups, let $x_i = 1$ if $i \in R$ and $x_i = 0$ otherwise. The set $R$ is feasible if
* $n - \alpha e_i \sum_{k=1}^{n} x_k \le n (1 - x_i)$ for every $i \in \{1, \dots, n\}$, and
* $\sum_{i \,:\, j \in A_i} x_i \le 1$ for every $j \in \{1, \dots, p\}$.

The solutions of the e-value linear program are the feasible sets $R$ whose weight
$\sum_{i=1}^{n} w_i x_i$ is at least the weight of every feasible set.

Source: P. Gablenz and C. Sabatti, "Catch me if you can: signal localization with knockoff
e-values", Journal of the Royal Statistical Society Series B 87(1) (2025), 56–73, Section 3,
Procedure 1, equations (7a)–(7d), stated there, in the setting of Section 2, for the groups of
several partitions of $\{1, \dots, p\}$, positive weights, e-values in $[0, \infty]$ and
$\alpha \in (0, 1)$. -/
def eLPRejections (A : Fin n → Finset (Fin p)) (w e : Fin n → ℝ) (α : ℝ) :
    Set (Finset (Fin n)) :=
  let feasible : Finset (Fin n) → Prop := fun R =>
    (∀ i, (n : ℝ) - α * e i * R.card ≤ n * (1 - if i ∈ R then 1 else 0)) ∧
      ∀ j, (R.filter fun i => j ∈ A i).card ≤ 1
  {R | feasible R ∧ ∀ S, feasible S → ∑ i ∈ S, w i ≤ ∑ i ∈ R, w i}

/-- The constraints of the e-value linear program on a rejection set `R`. -/
private def Feasible (A : Fin n → Finset (Fin p)) (e : Fin n → ℝ) (α : ℝ) (R : Finset (Fin n)) :
    Prop :=
  (∀ i, (n : ℝ) - α * e i * R.card ≤ n * (1 - if i ∈ R then 1 else 0)) ∧
    ∀ j, (R.filter fun i => j ∈ A i).card ≤ 1

private theorem mem_eLPRejections_iff_feasible {A : Fin n → Finset (Fin p)} {w e : Fin n → ℝ}
    {α : ℝ} {R : Finset (Fin n)} :
    R ∈ eLPRejections A w e α ↔
      Feasible A e α R ∧ ∀ S, Feasible A e α S → ∑ i ∈ S, w i ≤ ∑ i ∈ R, w i :=
  Iff.rfl

/-- The second constraint says that the groups of `R` are pairwise disjoint. -/
private theorem card_filter_le_one_iff {A : Fin n → Finset (Fin p)} {R : Finset (Fin n)} :
    (∀ j, (R.filter fun i => j ∈ A i).card ≤ 1) ↔ (R : Set (Fin n)).PairwiseDisjoint A := by
  constructor
  · intro h i hi k hk hik
    refine Finset.disjoint_left.mpr fun {j} hji hjk => hik ?_
    exact Finset.card_le_one.mp (h j) i (by simp [Finset.mem_coe.mp hi, hji]) k
      (by simp [Finset.mem_coe.mp hk, hjk])
  · intro h j
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter] at ha hb
    by_contra hab
    exact Finset.disjoint_left.mp (h (Finset.mem_coe.mpr ha.1) (Finset.mem_coe.mpr hb.1) hab)
      ha.2 hb.2

/-- On a rejected group the first constraint is self-consistency. -/
private theorem isEBHSelfConsistent_of_feasible {A : Fin n → Finset (Fin p)} {e : Fin n → ℝ}
    {α : ℝ} {R : Finset (Fin n)} (h : Feasible A e α R) : IsEBHSelfConsistent α e R := by
  intro i hi
  have hi' := h.1 i
  simp only [hi, ↓reduceIte, sub_self, mul_zero] at hi'
  linarith

/-- For $\alpha \ge 0$ and nonnegative e-values, the constraints are self-consistency and
pairwise disjointness of the groups. -/
private theorem feasible_iff {A : Fin n → Finset (Fin p)} {e : Fin n → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (he : ∀ i, 0 ≤ e i) {R : Finset (Fin n)} :
    Feasible A e α R ↔ IsEBHSelfConsistent α e R ∧ (R : Set (Fin n)).PairwiseDisjoint A := by
  refine ⟨fun h => ⟨isEBHSelfConsistent_of_feasible h, card_filter_le_one_iff.mp h.2⟩,
    fun ⟨hR, hdisj⟩ => ⟨fun i => ?_, card_filter_le_one_iff.mpr hdisj⟩⟩
  by_cases hi : i ∈ R
  · simp only [hi, ↓reduceIte, sub_self, mul_zero]
    have := hR i hi
    linarith
  · simp only [hi, ↓reduceIte, sub_zero, mul_one]
    have := mul_nonneg (mul_nonneg hα (he i)) (Nat.cast_nonneg (α := ℝ) R.card)
    linarith

/-- The empty rejection set is feasible. -/
private theorem feasible_empty (A : Fin n → Finset (Fin p)) (e : Fin n → ℝ) (α : ℝ) :
    Feasible A e α ∅ :=
  ⟨fun i => by simp, fun j => by simp⟩

/-- The e-value linear program has a solution. -/
private theorem eLPRejections_nonempty (A : Fin n → Finset (Fin p)) (w e : Fin n → ℝ) (α : ℝ) :
    (eLPRejections A w e α).Nonempty := by
  classical
  obtain ⟨R, hR, hmax⟩ := (Finset.univ.filter (Feasible A e α)).exists_max_image
    (fun R => ∑ i ∈ R, w i) ⟨∅, by simp [feasible_empty]⟩
  refine ⟨R, mem_eLPRejections_iff_feasible.mpr ⟨(Finset.mem_filter.mp hR).2, fun S hS => ?_⟩⟩
  exact hmax S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- **Solutions of the e-value linear program.** Let $A_1, \dots, A_n \subseteq \{1, \dots, p\}$
be groups, $w_1, \dots, w_n$ real weights, $e_1, \dots, e_n$ nonnegative real numbers (the
e-values) and $\alpha \ge 0$ a real number. Call $R \subseteq \{1, \dots, n\}$ self-consistent if
every $i \in R$ has $n \le \alpha |R| e_i$. The solutions of the e-value linear program are the
sets $R$ of largest weight $\sum_{i \in R} w_i$ among the feasible sets, those that satisfy
$n - \alpha e_i |R| \le n (1 - x_i)$ for every $i$, where $x_i = 1$ if $i \in R$ and $x_i = 0$
otherwise, and that contain at most one group containing $j$, for every $j \in \{1, \dots, p\}$.
Then the program has a solution, and its solutions are exactly the self-consistent sets $R$ whose
groups $A_i$, $i \in R$, are pairwise disjoint and whose weight is at least the weight of every
self-consistent set with pairwise disjoint groups.

Source: P. Gablenz and C. Sabatti, "Catch me if you can: signal localization with knockoff
e-values", Journal of the Royal Statistical Society Series B 87(1) (2025), 56–73, Section 3, the
paragraph after Procedure 1: on a rejected group the constraint (7c) is the self-consistency
condition (6), which they credit to Blanchard and Roquain (2008) for p-values and to Wang and
Ramdas (2022) for e-values; on a group not rejected it holds automatically; and the constraint
(7d) makes the rejected groups disjoint. The existence of a solution is derived here. -/
theorem eLPRejections_nonempty_and_mem_iff (A : Fin n → Finset (Fin p)) (w : Fin n → ℝ)
    {e : Fin n → ℝ} (he : ∀ i, 0 ≤ e i) {α : ℝ} (hα : 0 ≤ α) :
    (eLPRejections A w e α).Nonempty ∧ ∀ R, R ∈ eLPRejections A w e α ↔
      (IsEBHSelfConsistent α e R ∧ (R : Set (Fin n)).PairwiseDisjoint A) ∧
        ∀ S : Finset (Fin n), IsEBHSelfConsistent α e S → (S : Set (Fin n)).PairwiseDisjoint A →
          ∑ i ∈ S, w i ≤ ∑ i ∈ R, w i := by
  refine ⟨eLPRejections_nonempty A w e α, fun R => ?_⟩
  rw [mem_eLPRejections_iff_feasible, feasible_iff hα he]
  refine and_congr_right fun _ => ⟨fun h S hS hSd => h S ((feasible_iff hα he).mpr ⟨hS, hSd⟩),
    fun h S hS => ?_⟩
  obtain ⟨hS, hSd⟩ := (feasible_iff hα he).mp hS
  exact h S hS hSd

/-- **False discovery rate control with relaxed e-values.** Let $n$ be a natural number,
$(\Omega, \mu)$ a measure space, $H_0 \subseteq \{1, \dots, n\}$ the set of true null hypotheses
and $E_1, \dots, E_n$ real functions on $\Omega$, those with $i \in H_0$ nonnegative and almost
everywhere measurable. Suppose they are relaxed e-values: $\sum_{i \in H_0} \mathbb{E}[E_i] \le n$,
the expectations taken as lower integrals in $[0, \infty]$. Let $\alpha \ge 0$ be a real number,
and for each outcome $\omega$ let $R(\omega) \subseteq \{1, \dots, n\}$ be self-consistent at
level $\alpha$ for $E_1(\omega), \dots, E_n(\omega)$: every $i \in R(\omega)$ has
$n \le \alpha |R(\omega)| E_i(\omega)$. If the false discovery proportion
$|R(\omega) \cap H_0| / \max(|R(\omega)|, 1)$ is almost everywhere measurable, it is integrable
and its integral, the false discovery rate, is at most $\alpha$, with no assumption on the joint
law of the $E_i$.

Source: P. Gablenz and C. Sabatti, "Catch me if you can: signal localization with knockoff
e-values", Journal of the Royal Statistical Society Series B 87(1) (2025), 56–73, Section 4,
Theorem 1, stated there for a probability space and e-values in $[0, \infty]$, with relaxed
e-values, which they credit to Ren and Barber (2024), and the self-consistency condition of
Section 3, equation (6), which they credit to Wang and Ramdas (2022) for e-values. The proof of
their online Appendix A was not read; the proof here is derived from the bound
$(\alpha / n) \sum_{i \in H_0} E_i(\omega)$ on the false discovery proportion of a self-consistent
set. -/
theorem integral_falseDiscoveryProportion_le_of_relaxed {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {α : ℝ} (hα : 0 ≤ α) (E : Fin n → Ω → ℝ) (H0 : Finset (Fin n))
    (hnonneg : ∀ i ∈ H0, ∀ ω, 0 ≤ E i ω) (hmeas : ∀ i ∈ H0, AEMeasurable (E i) μ)
    (hrelaxed : ∑ i ∈ H0, ∫⁻ ω, ENNReal.ofReal (E i ω) ∂μ ≤ n)
    (R : Ω → Finset (Fin n)) (hR : ∀ ω, IsEBHSelfConsistent α (fun j => E j ω) (R ω))
    (hRm : AEMeasurable (fun ω => falseDiscoveryProportion H0 (R ω)) μ) :
    Integrable (fun ω => falseDiscoveryProportion H0 (R ω)) μ ∧
      ∫ ω, falseDiscoveryProportion H0 (R ω) ∂μ ≤ α := by
  have hαn : (0 : ℝ) ≤ α / n := div_nonneg hα (Nat.cast_nonneg _)
  have hlint : ∫⁻ ω, ENNReal.ofReal (falseDiscoveryProportion H0 (R ω)) ∂μ ≤
      ENNReal.ofReal α := by
    calc ∫⁻ ω, ENNReal.ofReal (falseDiscoveryProportion H0 (R ω)) ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal (α / n) * ∑ i ∈ H0, ENNReal.ofReal (E i ω) ∂μ := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun i hi => hnonneg i hi ω,
            ← ENNReal.ofReal_mul hαn]
          exact ENNReal.ofReal_le_ofReal (falseDiscoveryProportion_le_of_isEBHSelfConsistent hα
            (hR ω) H0 fun i hi => hnonneg i hi ω)
      _ = ENNReal.ofReal (α / n) * ∑ i ∈ H0, ∫⁻ ω, ENNReal.ofReal (E i ω) ∂μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum' H0 fun i hi => (hmeas i hi).ennreal_ofReal]
      _ ≤ ENNReal.ofReal (α / n) * n := by gcongr
      _ ≤ ENNReal.ofReal α := by
          rcases Nat.eq_zero_or_pos n with hn | hn
          · subst hn
            simp
          · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hαn,
              div_mul_cancel₀ _ (by positivity)]
  exact integrable_and_integral_le_of_lintegral_ofReal_le
    (fun _ => falseDiscoveryProportion_nonneg _ _) hRm hα hlint

/-- **The e-value linear program controls the false discovery rate.** Let
$A_1, \dots, A_n \subseteq \{1, \dots, p\}$ be groups and $w_1, \dots, w_n$ real weights; let
$(\Omega, \mu)$ be a measure space, $H_0 \subseteq \{1, \dots, n\}$ the set of true null
hypotheses and $E_1, \dots, E_n$ real functions on $\Omega$, those with $i \in H_0$ nonnegative,
almost everywhere measurable and relaxed e-values: $\sum_{i \in H_0} \mathbb{E}[E_i] \le n$, the
expectations taken as lower integrals in $[0, \infty]$. Let $\alpha \ge 0$ be a real number, and
for each outcome $\omega$ let $R(\omega)$ be a solution of the e-value linear program for the
groups, the weights, the e-values $E_1(\omega), \dots, E_n(\omega)$ and the level $\alpha$: a set
of largest weight $\sum_{i \in R} w_i$ among the sets $R \subseteq \{1, \dots, n\}$ that satisfy
$n - \alpha E_i(\omega) |R| \le n (1 - x_i)$ for every $i$, where $x_i = 1$ if $i \in R$ and
$x_i = 0$ otherwise, and that contain at most one group containing $j$, for every
$j \in \{1, \dots, p\}$. If the false discovery proportion
$|R(\omega) \cap H_0| / \max(|R(\omega)|, 1)$ is almost everywhere measurable, it is integrable
and the false discovery rate is at most $\alpha$.

Source: P. Gablenz and C. Sabatti, "Catch me if you can: signal localization with knockoff
e-values", Journal of the Royal Statistical Society Series B 87(1) (2025), 56–73, Section 3, the
paragraph after Procedure 1 ("The linear constraint (7c) ensures frequentist FDR control at level
α"), and Section 4, after Theorem 1 ("Theorem 1 guarantees that we can use relaxed e-values as an
input to eLP (Procedure 1)"). -/
theorem integral_falseDiscoveryProportion_eLPRejections_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {α : ℝ} (hα : 0 ≤ α) (A : Fin n → Finset (Fin p)) (w : Fin n → ℝ)
    (E : Fin n → Ω → ℝ) (H0 : Finset (Fin n)) (hnonneg : ∀ i ∈ H0, ∀ ω, 0 ≤ E i ω)
    (hmeas : ∀ i ∈ H0, AEMeasurable (E i) μ)
    (hrelaxed : ∑ i ∈ H0, ∫⁻ ω, ENNReal.ofReal (E i ω) ∂μ ≤ n)
    (R : Ω → Finset (Fin n)) (hR : ∀ ω, R ω ∈ eLPRejections A w (fun j => E j ω) α)
    (hRm : AEMeasurable (fun ω => falseDiscoveryProportion H0 (R ω)) μ) :
    Integrable (fun ω => falseDiscoveryProportion H0 (R ω)) μ ∧
      ∫ ω, falseDiscoveryProportion H0 (R ω) ∂μ ≤ α :=
  integral_falseDiscoveryProportion_le_of_relaxed hα E H0 hnonneg hmeas hrelaxed R
    (fun ω => isEBHSelfConsistent_of_feasible (mem_eLPRejections_iff_feasible.mp (hR ω)).1) hRm

/-- Every self-consistent set lies in the e-BH rejection set, for $\alpha \ge 0$ and nonnegative
e-values. -/
private theorem subset_eBHRejections {e : Fin n → ℝ} (he : ∀ i, 0 ≤ e i) {α : ℝ} (hα : 0 ≤ α)
    {S : Finset (Fin n)} (hS : IsEBHSelfConsistent α e S) : S ⊆ eBHRejections α e := by
  classical
  have hcount : S.card ≤ eBHCount α e S.card := by
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [mul_right_comm] using hS i hi
  have hk : S.card ≤ eBHIndex α e :=
    le_eBHIndex (by simpa using Finset.card_le_univ S) hcount
  intro i hi
  simp only [eBHRejections, Finset.mem_filter, Finset.mem_univ, true_and]
  have hk' : (S.card : ℝ) ≤ eBHIndex α e := by exact_mod_cast hk
  calc (n : ℝ) ≤ α * S.card * e i := hS i hi
    _ = S.card * (α * e i) := by ring
    _ ≤ eBHIndex α e * (α * e i) := mul_le_mul_of_nonneg_right hk' (mul_nonneg hα (he i))
    _ = α * eBHIndex α e * e i := by ring

/-- **For one resolution the e-value linear program is e-BH.** Let
$A_1, \dots, A_n \subseteq \{1, \dots, p\}$ be pairwise disjoint groups, as the groups of a single
resolution, a partition of $\{1, \dots, p\}$, are; let $w_1, \dots, w_n$ be positive weights,
$e_1, \dots, e_n$ nonnegative real numbers (the e-values) and $\alpha \ge 0$ a real number. Then
the e-value linear program, whose solutions are the sets $R \subseteq \{1, \dots, n\}$ of largest
weight $\sum_{i \in R} w_i$ among those that satisfy $n - \alpha e_i |R| \le n (1 - x_i)$ for
every $i$, where $x_i = 1$ if $i \in R$ and $x_i = 0$ otherwise, and that contain at most one
group containing $j$, for every $j \in \{1, \dots, p\}$, has exactly one solution: the e-BH
rejection set. With $\hat k$ the largest $k \in \{0, \dots, n\}$ such that at least $k$ of the
$e_i$ satisfy $n \le \alpha k e_i$, it is the set of the $i$ with $n \le \alpha \hat k e_i$.

Source: P. Gablenz and C. Sabatti, "Catch me if you can: signal localization with knockoff
e-values", Journal of the Royal Statistical Society Series B 87(1) (2025), 56–73, Section 3,
Remark 3 ("For a single level of resolution, that is $|\mathcal M| = 1$, eLP reduces to the e-BH
procedure by Wang and Ramdas (2022)"), asserted there without proof; the proof here is derived,
for any pairwise disjoint groups. -/
theorem eLPRejections_eq_singleton_eBHRejections (A : Fin n → Finset (Fin p))
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {e : Fin n → ℝ} (he : ∀ i, 0 ≤ e i) {α : ℝ} (hα : 0 ≤ α) :
    eLPRejections A w e α = {eBHRejections α e} := by
  have hmem := (eLPRejections_nonempty_and_mem_iff A w he hα).2
  have hdisj : ∀ S : Finset (Fin n), (S : Set (Fin n)).PairwiseDisjoint A :=
    fun S => hA.set_pairwise _
  have hstar := eBHRejections_isEBHSelfConsistent α e
  have hle : ∀ S : Finset (Fin n), IsEBHSelfConsistent α e S →
      ∑ i ∈ S, w i ≤ ∑ i ∈ eBHRejections α e, w i := fun S hS =>
    Finset.sum_le_sum_of_subset_of_nonneg (subset_eBHRejections he hα hS)
      fun i _ _ => (hw i).le
  ext R
  rw [Set.mem_singleton_iff, hmem]
  constructor
  · rintro ⟨⟨hR, -⟩, hmax⟩
    have hsub := subset_eBHRejections he hα hR
    by_contra hne
    obtain ⟨i, hi, hiR⟩ :=
      Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    have hlt : ∑ j ∈ R, w j < ∑ j ∈ eBHRejections α e, w j :=
      Finset.sum_lt_sum_of_subset hsub hi hiR (hw i) fun j _ _ => (hw j).le
    exact absurd (hmax _ hstar (hdisj _)) (not_le.mpr hlt)
  · rintro rfl
    exact ⟨⟨hstar, hdisj _⟩, fun S hS _ => hle S hS⟩

end MathlibExt.Probability.Statistics.MultipleTesting
