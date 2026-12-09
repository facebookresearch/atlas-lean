/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.UpperSetDomination
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Defs
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Characterizations and closure properties of stochastic domination

For measures `ν` and `μ` on a preordered measurable space, `ν.IsStochasticallyDominated μ`
compares their masses on measurable upper sets (`MathlibExt.Probability.UpperSetDomination`).
This module characterizes the relation by monotone test functions, by tails on `ℕ` and by
distribution functions on `ℝ`, and shows that it is preserved by monotone maps, monotone
mixtures, independent sums and monotone couplings.

## Main results

* `isStochasticallyDominated_iff_lintegral_le`: domination is the comparison of the integrals of
  measurable monotone functions with values in `[0, ∞]`, for arbitrary measures.
* `isStochasticallyDominated_iff_integral_le`: for probability measures, domination is the
  comparison of the integrals of measurable monotone real functions integrable for both.
* `isStochasticallyDominated_iff_measure_Ici_le`: on `ℕ`, domination is the comparison of tails.
* `isStochasticallyDominated_iff_cdf_le`: on `ℝ`, for probability measures, domination is the
  reverse comparison of distribution functions.
* `IsStochasticallyDominated.antisymm_nat`, `IsStochasticallyDominated.antisymm_real`: mutual
  domination gives equality on `ℕ` (finite measures) and on `ℝ` (probability measures).
* `IsStochasticallyDominated.map`, `IsStochasticallyDominated.bind`: monotone measurable maps and
  monotone mixtures preserve domination.
* `IsStochasticallyDominated.conv`, `isStochasticallyDominated_map_add_of_indepFun`: so do
  convolutions, the laws of independent sums.
* `isStochasticallyDominated_map_of_ae_le`, `isStochasticallyDominated_of_ae_fst_le_snd`: a
  coupling under which one variable is almost everywhere below the other gives domination.

## Supporting lemmas

* `IsStochasticallyDominated.lintegral_le`, `IsStochasticallyDominated.integral_le`: the forward
  directions of the first two characterizations.
* `IsStochasticallyDominated.measure_le_of_isLowerSet`: for probability measures, domination
  reverses the comparison on measurable lower sets.

## Implementation notes

The test functions of the first characterization take values in `[0, ∞]`; the layer-cake formula
`lintegral_eq_lintegral_meas_lt` is applied to their truncations at `n`, whose superlevel sets are
measurable upper sets, and monotone convergence passes to the limit. For real test functions, the
positive part is monotone and the negative part antitone; the superlevel sets of the latter are
lower sets, on which probability measures compare the other way. On `ℝ`, an upper set is empty,
the whole line, or a ray `(a, ∞)` or `[a, ∞)`, and `[a, ∞)` is the decreasing intersection of the
rays `(a - 1 / (n + 1), ∞)`.

Levin and Peres define stochastic domination on `ℝ` by tails (Section 22.2.1) and on partially
ordered sets by expectations of increasing functions (Section 22.2.2). Their Lemma 22.5 also gives
the converse of the coupling statement on `ℝ`, through quantile functions, and their Theorem 22.6
(Strassen) gives it on finite partially ordered sets; neither converse is stated here.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  2nd ed., American Mathematical Society, 2017,
  [the authors' PDF](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf): Section 22.2.1, p. 306;
  Lemma 22.5, p. 307; Section 22.2.2 and Theorem 22.6, pp. 307–308; Proposition 22.7, p. 308.
-/

@[expose] public section

open scoped ENNReal
open Set Filter Topology ProbabilityTheory

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [Preorder α]

/-! ### Monotone test functions -/

-- The indicator function of an upper set is monotone.
omit [MeasurableSpace α] in
private theorem monotone_indicator_one {M : Type*} [Preorder M] [Zero M] [One M]
    (h01 : (0 : M) ≤ 1) {U : Set α} (hU : IsUpperSet U) : Monotone (U.indicator (1 : α → M)) := by
  intro a b hab
  by_cases ha : a ∈ U
  · simp [ha, hU hab ha]
  · by_cases hb : b ∈ U <;> simp [ha, hb, h01]

-- `ENNReal.ofReal` only sees the positive part.
private theorem ofReal_max_zero (r : ℝ) : ENNReal.ofReal (max r 0) = ENNReal.ofReal r := by
  rcases le_total r 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

-- Layer cake: the integral of the positive part of a measurable real function `f` is the integral
-- of the masses of the superlevel sets of `max f 0`.
omit [Preorder α] in
private theorem lintegral_ofReal_eq (ρ : Measure α) {f : α → ℝ} (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂ρ = ∫⁻ t in Ioi 0, ρ {x | t < max (f x) 0} := by
  have h := lintegral_eq_lintegral_meas_lt ρ (f := fun x => max (f x) 0)
    (Eventually.of_forall fun x => le_max_right (f x) 0) (hf.max measurable_const).aemeasurable
  simpa only [ofReal_max_zero] using h

-- For probability measures, stochastic domination reverses the comparison on measurable lower
-- sets.
theorem IsStochasticallyDominated.measure_le_of_isLowerSet {ν μ : Measure α}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (h : ν.IsStochasticallyDominated μ)
    {L : Set α} (hL : MeasurableSet L) (hLl : IsLowerSet L) : μ L ≤ ν L := by
  have h1 := measure_add_measure_compl (μ := μ) hL
  have h2 := measure_add_measure_compl (μ := ν) hL
  rw [measure_univ] at h1 h2
  refine ENNReal.le_of_add_le_add_right (measure_ne_top μ Lᶜ) ?_
  calc μ L + μ Lᶜ = ν L + ν Lᶜ := by rw [h1, h2]
    _ ≤ ν L + μ Lᶜ := add_le_add_right (h Lᶜ hL.compl hLl.compl) _

private theorem lintegral_ofReal_le_of_monotone {ν μ : Measure α}
    (h : ν.IsStochasticallyDominated μ) {f : α → ℝ} (hf : Measurable f) (hmono : Monotone f) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  rw [lintegral_ofReal_eq ν hf, lintegral_ofReal_eq μ hf]
  exact lintegral_mono fun t => h _ (measurableSet_lt measurable_const (hf.max measurable_const))
    fun a b hab ha => lt_of_lt_of_le ha (max_le_max (hmono hab) le_rfl)

private theorem lintegral_ofReal_le_of_antitone {ν μ : Measure α} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (h : ν.IsStochasticallyDominated μ) {f : α → ℝ} (hf : Measurable f)
    (hanti : Antitone f) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν := by
  rw [lintegral_ofReal_eq ν hf, lintegral_ofReal_eq μ hf]
  exact lintegral_mono fun t => h.measure_le_of_isLowerSet
    (measurableSet_lt measurable_const (hf.max measurable_const))
    fun a b hab ha => lt_of_lt_of_le ha (max_le_max (hanti hab) le_rfl)

-- The forward direction of `isStochasticallyDominated_iff_lintegral_le`.
theorem IsStochasticallyDominated.lintegral_le {ν μ : Measure α}
    (h : ν.IsStochasticallyDominated μ) {f : α → ℝ≥0∞} (hf : Measurable f) (hmono : Monotone f) :
    ∫⁻ x, f x ∂ν ≤ ∫⁻ x, f x ∂μ := by
  have hfin : ∀ (n : ℕ) x, f x ⊓ (n : ℝ≥0∞) ≠ ∞ := fun n x =>
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) inf_le_right
  have hmeas : ∀ n : ℕ, Measurable fun x => f x ⊓ (n : ℝ≥0∞) := fun n =>
    (hf.min measurable_const : Measurable fun x => min (f x) (n : ℝ≥0∞))
  have htrunc : ∀ n : ℕ, ∫⁻ x, f x ⊓ (n : ℝ≥0∞) ∂ν ≤ ∫⁻ x, f x ⊓ (n : ℝ≥0∞) ∂μ := fun n => by
    have := lintegral_ofReal_le_of_monotone h (f := fun x => (f x ⊓ (n : ℝ≥0∞)).toReal)
      (hmeas n).ennreal_toReal
      fun a b hab => ENNReal.toReal_mono (hfin n b) (inf_le_inf_right _ (hmono hab))
    simpa only [ENNReal.ofReal_toReal (hfin n _)] using this
  have hsup : ∀ x, f x = ⨆ n : ℕ, f x ⊓ (n : ℝ≥0∞) := fun x => by
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have hmono' : Monotone fun (n : ℕ) x => f x ⊓ (n : ℝ≥0∞) := fun n m hnm x =>
    inf_le_inf_left _ (Nat.cast_le.2 hnm)
  calc ∫⁻ x, f x ∂ν = ∫⁻ x, ⨆ n : ℕ, f x ⊓ (n : ℝ≥0∞) ∂ν := lintegral_congr hsup
    _ = ⨆ n : ℕ, ∫⁻ x, f x ⊓ (n : ℝ≥0∞) ∂ν := lintegral_iSup hmeas hmono'
    _ ≤ ⨆ n : ℕ, ∫⁻ x, f x ⊓ (n : ℝ≥0∞) ∂μ := iSup_mono htrunc
    _ = ∫⁻ x, ⨆ n : ℕ, f x ⊓ (n : ℝ≥0∞) ∂μ := (lintegral_iSup hmeas hmono').symm
    _ = ∫⁻ x, f x ∂μ := (lintegral_congr hsup).symm

/-- **Stochastic domination by monotone test functions.** Let $\alpha$ be a preordered set with a
$\sigma$-algebra and let $\nu, \mu$ be measures on $\alpha$. Then $\nu$ is stochastically dominated
by $\mu$ (its mass on every measurable upper set is at most that of $\mu$) exactly when
$\int f\,d\nu \le \int f\,d\mu$ for every measurable monotone function $f$ on $\alpha$ with values
in $[0, \infty]$.

Source: D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical
Society, 2017, the authors' PDF: Section 22.2.2, p. 307, which defines the stochastic domination of
probability measures on a partially ordered set by the expectations of increasing real functions;
derived here: the equivalence with the comparison on measurable upper sets, for arbitrary measures
on a preordered set and test functions with values in $[0, \infty]$. -/
theorem isStochasticallyDominated_iff_lintegral_le {ν μ : Measure α} :
    ν.IsStochasticallyDominated μ ↔
      ∀ f : α → ℝ≥0∞, Measurable f → Monotone f → ∫⁻ x, f x ∂ν ≤ ∫⁻ x, f x ∂μ := by
  refine ⟨fun h f hf hmono => h.lintegral_le hf hmono, fun h U hU hUu => ?_⟩
  have := h (U.indicator 1) (measurable_one.indicator hU) (monotone_indicator_one zero_le_one hUu)
  simpa only [lintegral_indicator_one hU] using this

-- The forward direction of `isStochasticallyDominated_iff_integral_le`.
theorem IsStochasticallyDominated.integral_le {ν μ : Measure α} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (h : ν.IsStochasticallyDominated μ) {f : α → ℝ} (hf : Measurable f)
    (hmono : Monotone f) (hν : Integrable f ν) (hμ : Integrable f μ) :
    ∫ x, f x ∂ν ≤ ∫ x, f x ∂μ := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hν,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hμ]
  have hneg : Integrable (fun x => -f x) ν := hν.neg
  have h1 := ENNReal.toReal_mono hμ.lintegral_lt_top.ne (lintegral_ofReal_le_of_monotone h hf hmono)
  have h2 := ENNReal.toReal_mono hneg.lintegral_lt_top.ne
    (lintegral_ofReal_le_of_antitone h hf.neg fun a b hab => neg_le_neg (hmono hab))
  linarith

/-- **Stochastic domination by monotone integrable functions.** Let $\nu, \mu$ be probability
measures on a preordered set $\alpha$ with a $\sigma$-algebra. Then $\nu$ is stochastically
dominated by $\mu$ exactly when $\int f\,d\nu \le \int f\,d\mu$ for every measurable monotone real
function $f$ on $\alpha$ that is integrable for both $\nu$ and $\mu$.

Source: D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical
Society, 2017, the authors' PDF: Lemma 22.5, (i) ⇔ (iii), p. 307, for probability measures on
$\mathbb R$ and continuous nondecreasing functions, and Section 22.2.2, p. 307, which takes the
comparison of expectations of increasing functions as the definition on partially ordered sets;
derived here: the equivalence with the comparison on measurable upper sets on a preordered set. -/
theorem isStochasticallyDominated_iff_integral_le {ν μ : Measure α} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] :
    ν.IsStochasticallyDominated μ ↔ ∀ f : α → ℝ, Measurable f → Monotone f → Integrable f ν →
      Integrable f μ → ∫ x, f x ∂ν ≤ ∫ x, f x ∂μ := by
  refine ⟨fun h f hf hmono hν hμ => h.integral_le hf hmono hν hμ, fun h U hU hUu => ?_⟩
  have := h (U.indicator 1) (measurable_one.indicator hU) (monotone_indicator_one zero_le_one hUu)
    ((integrable_const (1 : ℝ)).indicator hU) ((integrable_const (1 : ℝ)).indicator hU)
  rw [integral_indicator_one hU, integral_indicator_one hU, measureReal_def, measureReal_def]
    at this
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 this

/-! ### Tails on `ℕ` and distribution functions on `ℝ` -/

-- Every nonempty upper set of `ℕ` is the ray `[n, ∞)` from its least element `n`.
private theorem nat_isUpperSet_eq_Ici {U : Set ℕ} (hU : IsUpperSet U) (hne : U.Nonempty) :
    ∃ n, U = Ici n := by
  classical
  exact ⟨Nat.find hne, Subset.antisymm (fun x hx => Nat.find_min' hne hx)
    fun x hx => hU hx (Nat.find_spec hne)⟩

/-- **Stochastic domination on the natural numbers.** Measures $\nu, \mu$ on $\mathbb N$ satisfy
$\nu \preceq_{\mathrm{st}} \mu$ exactly when $\nu([n, \infty)) \le \mu([n, \infty))$ for every
natural number $n$.

Source: derived here, for measures on $\mathbb N$, from the definition of D. A. Levin and Y. Peres,
*Markov Chains and Mixing Times*, 2nd ed., American Mathematical Society, 2017, the authors' PDF:
Section 22.2.1, p. 306, which compares the tails $\mu(t, \infty)$ of probability measures on
$\mathbb R$. -/
theorem isStochasticallyDominated_iff_measure_Ici_le {ν μ : Measure ℕ} :
    ν.IsStochasticallyDominated μ ↔ ∀ n : ℕ, ν (Ici n) ≤ μ (Ici n) := by
  refine ⟨fun h n => h _ .of_discrete (IsUpperSet.Ici n), fun h U _ hU => ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨n, rfl⟩ := nat_isUpperSet_eq_Ici hU hne
    exact h n

/-- **Mutual domination on the natural numbers.** If finite measures $\nu, \mu$ on $\mathbb N$
dominate each other stochastically, then $\nu = \mu$.

Source: derived here. -/
theorem IsStochasticallyDominated.antisymm_nat {ν μ : Measure ℕ} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] (h₁ : ν.IsStochasticallyDominated μ) (h₂ : μ.IsStochasticallyDominated ν) :
    ν = μ := by
  have hIci : ∀ n : ℕ, ν (Ici n) = μ (Ici n) := fun n =>
    le_antisymm (isStochasticallyDominated_iff_measure_Ici_le.1 h₁ n)
      (isStochasticallyDominated_iff_measure_Ici_le.1 h₂ n)
  refine ext_iff_singleton.2 fun n => ?_
  have hs : ({n} : Set ℕ) = Ici n \ Ici (n + 1) := by
    ext x
    simp only [mem_singleton_iff, Set.mem_sdiff, mem_Ici, not_le]
    omega
  have hsub : Ici (n + 1) ⊆ Ici n := Ici_subset_Ici.2 (Nat.le_succ n)
  rw [hs, measure_sdiff hsub MeasurableSet.of_discrete.nullMeasurableSet (measure_ne_top _ _),
    measure_sdiff hsub MeasurableSet.of_discrete.nullMeasurableSet (measure_ne_top _ _), hIci,
    hIci]

-- Every upper set of `ℝ` is empty, all of `ℝ`, or a ray `(a, ∞)` or `[a, ∞)`.
private theorem real_isUpperSet_cases {U : Set ℝ} (hU : IsUpperSet U) :
    U = ∅ ∨ U = univ ∨ ∃ a, U = Ioi a ∨ U = Ici a := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact Or.inl rfl
  by_cases hb : BddBelow U
  · refine Or.inr (Or.inr ⟨sInf U, ?_⟩)
    have h1 : Ioi (sInf U) ⊆ U := fun x hx => by
      obtain ⟨u, hu, hux⟩ := exists_lt_of_csInf_lt hne hx
      exact hU hux.le hu
    have h2 : U ⊆ Ici (sInf U) := fun x hx => csInf_le hb hx
    by_cases ha : sInf U ∈ U
    · refine Or.inr (Subset.antisymm h2 fun x hx => ?_)
      rcases (mem_Ici.1 hx).eq_or_lt with h | h
      · exact h ▸ ha
      · exact h1 h
    · exact Or.inl (Subset.antisymm (fun x hx => lt_of_le_of_ne (h2 hx) fun h => ha (h ▸ hx)) h1)
  · refine Or.inr (Or.inl (eq_univ_of_forall fun x => ?_))
    obtain ⟨u, hu, hux⟩ := not_bddBelow_iff.1 hb x
    exact hU hux.le hu

/-- **Stochastic domination on the real line.** Probability measures $\nu, \mu$ on $\mathbb R$
satisfy $\nu \preceq_{\mathrm{st}} \mu$ exactly when their distribution functions satisfy
$F_\mu(x) \le F_\nu(x)$ for every real $x$, where $F_\mu(x) = \mu((-\infty, x])$.

Source: D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical
Society, 2017, the authors' PDF: Section 22.2.1, p. 306, which defines the stochastic domination of
probability measures on $\mathbb R$ by $\nu(t, \infty) \le \mu(t, \infty)$ for all real $t$;
derived here: the equivalence with the comparison on measurable upper sets. -/
theorem isStochasticallyDominated_iff_cdf_le {ν μ : Measure ℝ} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] :
    ν.IsStochasticallyDominated μ ↔ ∀ x, cdf μ x ≤ cdf ν x := by
  constructor
  · intro h x
    rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (h.measure_le_of_isLowerSet measurableSet_Iic (IsLowerSet.Iic x))
  · intro h
    have hIic : ∀ x, μ (Iic x) ≤ ν (Iic x) := fun x => by
      have := h x
      rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def] at this
      exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 this
    have hIoi : ∀ x, ν (Ioi x) ≤ μ (Ioi x) := fun x => by
      rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
        prob_compl_eq_one_sub measurableSet_Iic]
      exact tsub_le_tsub_left (hIic x) 1
    intro U _ hU
    rcases real_isUpperSet_cases hU with rfl | rfl | ⟨a, rfl | rfl⟩
    · simp
    · simp
    · exact hIoi a
    · set s : ℕ → Set ℝ := fun n => Ioi (a - 1 / ((n : ℝ) + 1)) with hs_def
      have hanti : Antitone s := fun m n hmn => Ioi_subset_Ioi (by
        have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        linarith)
      have hinter : (⋂ n, s n) = Ici a := by
        ext x
        simp only [hs_def, mem_iInter, mem_Ioi, mem_Ici]
        constructor
        · intro hx
          by_contra hlt
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hlt))
          have := hx n
          linarith
        · intro hx n
          have : 0 < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      have tν := tendsto_measure_iInter_atTop (μ := ν)
        (fun n => measurableSet_Ioi.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
      have tμ := tendsto_measure_iInter_atTop (μ := μ)
        (fun n => measurableSet_Ioi.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
      rw [hinter] at tν tμ
      exact le_of_tendsto_of_tendsto' tν tμ fun n => hIoi _

/-- **Mutual domination on the real line.** If probability measures $\nu, \mu$ on $\mathbb R$
dominate each other stochastically, then $\nu = \mu$.

Source: derived here. -/
theorem IsStochasticallyDominated.antisymm_real {ν μ : Measure ℝ} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (h₁ : ν.IsStochasticallyDominated μ)
    (h₂ : μ.IsStochasticallyDominated ν) : ν = μ :=
  eq_of_cdf ν μ (StieltjesFunction.ext fun x =>
    le_antisymm (isStochasticallyDominated_iff_cdf_le.1 h₂ x)
      (isStochasticallyDominated_iff_cdf_le.1 h₁ x))

/-! ### Closure properties -/

variable [MeasurableSpace β] [Preorder β]

/-- **Monotone maps preserve stochastic domination.** Let $\nu \preceq_{\mathrm{st}} \mu$ be
measures on a preordered measurable space $\alpha$ and let $g$ be a measurable monotone map from
$\alpha$ to a preordered measurable space. Then the image measures satisfy
$g_*\nu \preceq_{\mathrm{st}} g_*\mu$.

Source: derived here. -/
theorem IsStochasticallyDominated.map {ν μ : Measure α} (h : ν.IsStochasticallyDominated μ)
    {g : α → β} (hg : Measurable g) (hmono : Monotone g) :
    (ν.map g).IsStochasticallyDominated (μ.map g) := fun V hV hVu => by
  rw [map_apply hg hV, map_apply hg hV]
  exact h _ (hg hV) (hVu.preimage hmono)

/-- **Monotone mixtures preserve stochastic domination.** Let $\nu \preceq_{\mathrm{st}} \mu$ be
measures on a preordered measurable space $\alpha$, and let $\eta, \kappa$ be kernels from $\alpha$
to a preordered measurable space such that $\eta(x) \preceq_{\mathrm{st}} \kappa(x)$ for every
$x$ and $\kappa(x) \preceq_{\mathrm{st}} \kappa(y)$ whenever $x \le y$. Then the mixtures satisfy
$\int \eta(x)\,d\nu(x) \preceq_{\mathrm{st}} \int \kappa(x)\,d\mu(x)$.

Source: D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical
Society, 2017, the authors' PDF: Proposition 22.7, (i) ⇒ (ii), p. 308, which states for one
monotone transition matrix $P$ on a finite partially ordered set that $\mu \preceq \nu$ implies
$\mu P \preceq \nu P$; derived here: the statement for two kernels on preordered measurable spaces.
-/
theorem IsStochasticallyDominated.bind {ν μ : Measure α} (h : ν.IsStochasticallyDominated μ)
    {η κ : Kernel α β} (hηκ : ∀ x, (η x).IsStochasticallyDominated (κ x))
    (hκ : ∀ ⦃x y : α⦄, x ≤ y → (κ x).IsStochasticallyDominated (κ y)) :
    (ν.bind η).IsStochasticallyDominated (μ.bind κ) := fun U hU hUu => by
  rw [bind_apply hU η.measurable.aemeasurable, bind_apply hU κ.measurable.aemeasurable]
  calc ∫⁻ x, η x U ∂ν ≤ ∫⁻ x, κ x U ∂ν := lintegral_mono fun x => hηκ x U hU hUu
    _ ≤ ∫⁻ x, κ x U ∂μ := h.lintegral_le (κ.measurable_coe hU) fun x y hxy => hκ hxy U hU hUu

section Sum

variable {M : Type*} [AddMonoid M] [MeasurableSpace M] [MeasurableAdd₂ M] [Preorder M]
  [AddLeftMono M] [AddRightMono M]

/-- **Convolution preserves stochastic domination.** Let $M$ be a monoid, written additively, with
a preorder for which addition is monotone in each argument and a $\sigma$-algebra for which
addition is measurable. If $\nu_1 \preceq_{\mathrm{st}} \mu_1$ and
$\nu_2 \preceq_{\mathrm{st}} \mu_2$ are measures on $M$, with $\nu_2$ and $\mu_2$ s-finite, then
the convolutions satisfy
$\nu_1 * \nu_2 \preceq_{\mathrm{st}} \mu_1 * \mu_2$.

Source: derived here. -/
theorem IsStochasticallyDominated.conv {ν₁ μ₁ ν₂ μ₂ : Measure M} [SFinite ν₂] [SFinite μ₂]
    (h₁ : ν₁.IsStochasticallyDominated μ₁) (h₂ : ν₂.IsStochasticallyDominated μ₂) :
    (ν₁ ∗ ν₂).IsStochasticallyDominated (μ₁ ∗ μ₂) := by
  intro U hU hUu
  have hind : Measurable (U.indicator (1 : M → ℝ≥0∞)) := measurable_one.indicator hU
  have hmono := monotone_indicator_one (M := ℝ≥0∞) zero_le_one hUu
  rw [← lintegral_indicator_one (μ := ν₁ ∗ ν₂) hU, ← lintegral_indicator_one (μ := μ₁ ∗ μ₂) hU,
    lintegral_conv hind, lintegral_conv hind]
  calc ∫⁻ x, ∫⁻ y, U.indicator 1 (x + y) ∂ν₂ ∂ν₁
      ≤ ∫⁻ x, ∫⁻ y, U.indicator 1 (x + y) ∂μ₂ ∂ν₁ :=
        lintegral_mono fun x => h₂.lintegral_le (hind.comp (measurable_const_add x))
          fun y z hyz => hmono (add_le_add_right hyz x)
    _ ≤ ∫⁻ x, ∫⁻ y, U.indicator 1 (x + y) ∂μ₂ ∂μ₁ :=
        h₁.lintegral_le (hind.comp measurable_add).lintegral_prod_right'
          fun x z hxz => lintegral_mono fun y => hmono (add_le_add_left hxz y)

/-- **Independent sums preserve stochastic domination.** Let $M$ be a monoid, written additively,
with a preorder for which addition is monotone in each argument and a $\sigma$-algebra for which
addition is measurable. Let $X_1, X_2$ be independent almost everywhere measurable maps from a
finite measure space to $M$, and let $Y_1, Y_2$ be independent almost everywhere measurable maps
from another finite measure space to $M$. If the law of $Y_1$ is stochastically dominated by the
law of $X_1$ and the law of $Y_2$ by the law of $X_2$, then the law of $Y_1 + Y_2$ is
stochastically dominated by the law of $X_1 + X_2$.

Source: derived here. -/
theorem isStochasticallyDominated_map_add_of_indepFun {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P]
    [IsFiniteMeasure P'] {X₁ X₂ : Ω → M} {Y₁ Y₂ : Ω' → M} (hX₁ : AEMeasurable X₁ P)
    (hX₂ : AEMeasurable X₂ P) (hY₁ : AEMeasurable Y₁ P') (hY₂ : AEMeasurable Y₂ P')
    (hX : IndepFun X₁ X₂ P) (hY : IndepFun Y₁ Y₂ P')
    (h₁ : (P'.map Y₁).IsStochasticallyDominated (P.map X₁))
    (h₂ : (P'.map Y₂).IsStochasticallyDominated (P.map X₂)) :
    (P'.map (Y₁ + Y₂)).IsStochasticallyDominated (P.map (X₁ + X₂)) := by
  rw [hY.map_add_eq_map_conv_map₀ hY₁ hY₂, hX.map_add_eq_map_conv_map₀ hX₁ hX₂]
  exact h₁.conv h₂

end Sum

/-- **Couplings give stochastic domination.** Let $X$ and $Y$ be almost everywhere measurable maps
from a measure space $(\Omega, P)$ to a preordered measurable space with $Y \le X$ almost
everywhere. Then the law of $Y$ is stochastically dominated by the law of $X$.

Source: D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical
Society, 2017, the authors' PDF: Lemma 22.5, (ii) ⇒ (i), p. 307, for probability measures on
$\mathbb R$, and the proof of sufficiency in Theorem 22.6, p. 308, for probability measures on a
finite partially ordered set; derived here: the statement on preordered measurable spaces. -/
theorem isStochasticallyDominated_map_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → α} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hYX : ∀ᵐ ω ∂P, Y ω ≤ X ω) :
    (P.map Y).IsStochasticallyDominated (P.map X) := fun U hU hUu => by
  rw [map_apply_of_aemeasurable hY hU, map_apply_of_aemeasurable hX hU]
  exact measure_mono_ae (hYX.mono fun ω hω hYω => hUu hω hYω)

/-- **Monotone couplings give stochastic domination.** Let $\pi$ be a measure on pairs of points of
a preordered measurable space, with first marginal $\nu$ and second marginal $\mu$, under which
the first coordinate is almost everywhere at most the second. Then
$\nu \preceq_{\mathrm{st}} \mu$.

Source: D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical
Society, 2017, the authors' PDF: the proof of sufficiency in Theorem 22.6, p. 308, for probability
measures on a finite partially ordered set; derived here: the statement on preordered measurable
spaces. -/
theorem isStochasticallyDominated_of_ae_fst_le_snd {ν μ : Measure α} {π : Measure (α × α)}
    (hfst : π.fst = ν) (hsnd : π.snd = μ) (hle : ∀ᵐ p ∂π, p.1 ≤ p.2) :
    ν.IsStochasticallyDominated μ := by
  rw [← hfst, ← hsnd]
  exact isStochasticallyDominated_map_of_ae_le measurable_snd.aemeasurable
    measurable_fst.aemeasurable hle

end MeasureTheory.Measure
