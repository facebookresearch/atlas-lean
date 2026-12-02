/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import MathlibExt.Probability.Statistics.MultipleTesting.Basic
import MathlibExt.Probability.DistributionalTransform
import MathlibExt.Probability.Statistics.MultipleTesting.Bonferroni

/-!
# p-value merging functions

A p-variable on a probability space `(Ω, μ)` is a random variable `P` with `μ (P ≤ ε) ≤ ε` for
every `ε ∈ (0, 1)` (Vovk and Wang 2020, Eq. (4)). This is a valid p-value, `IsValidPValue μ P`,
which asks it for every `t ∈ [0, 1]`: under a probability measure the two conditions agree
(`isValidPValue_iff_forall_mem_Ioo`). A merging function is an increasing Borel function
`F : [0, 1]^K → [0, ∞)` such that `F(U_1, …, U_K)` is a p-variable for every family of random
variables `U_1, …, U_K` on a common probability space, each uniform on `[0, 1]`, with arbitrary
dependence. We write `[0, 1]^K` as `Fin K → unitInterval`, with the coordinatewise order and the
product σ-algebra, and take `F` real-valued with nonnegative values.

## Main definitions

* `IsMergingFunction F`: `F : (Fin K → unitInterval) → ℝ` is a merging function.
* `mergingSup F ε`: the supremum of `ℙ(F(U_1, …, U_K) ≤ ε)` over all probability spaces in
  `Type` and all families of random variables `U_k` with values in `[0, 1]`, each uniform on
  `[0, 1]`: the left side of Eq. (5) of the source.
* `IsPreciseMergingFunction F`: a merging function with `mergingSup F ε = ε` for every
  `ε ∈ (0, 1)` (Eq. (6)).
* `IsAsymptoticallyPreciseFamily F`: each `F K` with `K ≥ 2` is a merging function, and for every
  `a ∈ (0, 1)`, `a * F K` is not a merging function for all large enough `K`.

## Main results

* `isValidPValue_iff_forall_mem_Ioo`: for a probability measure or the zero measure, validity
  for every `t ∈ [0, 1]` is equivalent to validity for every `ε ∈ (0, 1)`.
* `isMergingFunction_iff_mergingSup_le`: `F` is a merging function if and only if it is
  increasing, measurable and nonnegative and `mergingSup F ε ≤ ε` for every `ε ∈ (0, 1)`
  (Eq. (5)).
* `IsMergingFunction.isValidPValue_of_hasLaw`: a merging function applied to random variables
  with values in `[0, 1]`, each uniform on `[0, 1]`, on a probability space in any universe gives
  a valid p-value.
* `IsMergingFunction.isValidPValue_comp`: a merging function applied to almost everywhere
  measurable valid p-values with values in `[0, 1]`, on one probability space and with arbitrary
  dependence, gives a valid p-value. `IsMergingFunction.isValidPValue_comp_projIcc` does the same
  for real-valued valid p-values, each replaced by `1` where it exceeds `1`.
* `isMergingFunction_bonferroni`: for `K ≥ 1`, the Bonferroni function `K · min(p_1, …, p_K)` is
  a merging function.

## References

* V. Vovk and R. Wang, *Combining p-values via averaging*, Biometrika 107 (2020),
  <https://doi.org/10.1093/biomet/asaa027>: Eq. (1) (the Bonferroni function, the case
  `r = -∞` of Proposition 8), Section 2 (Eq. (4)–(6) and the comparison of a p-variable with its
  distributional transform) and Section 3.2 (asymptotic precision). Numbering follows the
  preprint <https://arxiv.org/abs/1212.4966>, version 5.
* L. Rüschendorf, *On the distributional transform, Sklar's theorem, and the empirical copula
  process*, J. Statist. Plann. Inference 139 (2009), 3921–3927, Proposition 2.1.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.MultipleTesting

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval ENNReal

variable {K : ℕ}

/-- **Valid p-values: the open unit interval suffices.** Let $\mu$ be a probability measure or
the zero measure. A real random variable $X$ is a valid p-value under $\mu$, that is
$\mu(X \le t) \le t$ for every $t \in [0, 1]$, if and only if
$\mu(X \le \varepsilon) \le \varepsilon$ for every $\varepsilon \in (0, 1)$: the defining
condition (4) of a p-variable in Vovk and Wang (2020). -/
theorem isValidPValue_iff_forall_mem_Ioo {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsZeroOrProbabilityMeasure μ] {X : Ω → ℝ} :
    IsValidPValue μ X ↔ ∀ ε ∈ Ioo (0 : ℝ) 1, μ {ω | X ω ≤ ε} ≤ ENNReal.ofReal ε := by
  refine ⟨fun h ε hε => h ε (Ioo_subset_Icc_self hε), fun h t ht => ?_⟩
  rcases ht.2.eq_or_lt with rfl | ht1
  · simpa using prob_le_one
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [ENNReal.ofReal_zero]
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
    have hε : min (δ : ℝ) (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min (by exact_mod_cast hδ) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    calc μ {ω | X ω ≤ 0} ≤ μ {ω | X ω ≤ min (δ : ℝ) (1 / 2)} :=
          measure_mono fun ω (hω : X ω ≤ 0) => hω.trans hε.1.le
      _ ≤ ENNReal.ofReal (min (δ : ℝ) (1 / 2)) := h _ hε
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ = 0 + δ := by rw [ENNReal.ofReal_coe_nnreal, zero_add]
  · exact h t ⟨ht0, ht1⟩

/-- **p-value merging function** (Vovk and Wang 2020, Section 2). Let $K \in \mathbb{N}$. A
function $F : [0, 1]^K \to \mathbb{R}$ (here `Fin K → unitInterval`, with the coordinatewise
order and the product σ-algebra, which is the Borel σ-algebra of $[0, 1]^K$) is a merging
function if

* $F$ is increasing: $F(p) \le F(q)$ whenever $p_k \le q_k$ for every $k$;
* $F$ is Borel measurable;
* $F(p) \ge 0$ for every $p$, so that $F$ maps $[0, 1]^K$ to $[0, \infty)$;
* for every probability space $(\Omega, \mathbb{P})$ with $\Omega$ in `Type` and all random
  variables $U_1, \dots, U_K : \Omega \to [0, 1]$, each uniformly distributed on $[0, 1]$ and
  with arbitrary dependence, $F(U_1, \dots, U_K)$ is a p-variable:
  $\mathbb{P}(F(U_1, \dots, U_K) \le t) \le t$ for every $t \in [0, 1]$ (`IsValidPValue`), which
  under a probability measure is the same as for every $t \in (0, 1)$
  (`isValidPValue_iff_forall_mem_Ioo`).

Restricting $\Omega$ to `Type` loses nothing: `IsMergingFunction.isValidPValue_of_hasLaw` gives
the last condition on probability spaces in every universe. Given the first three conditions, the
last one holds if and only if, for each $\varepsilon \in (0, 1)$, the supremum of
$\mathbb{P}(F(U_1, \dots, U_K) \le \varepsilon)$ over all such families is at most
$\varepsilon$ (Eq. (5); `isMergingFunction_iff_mergingSup_le`). -/
def IsMergingFunction (F : (Fin K → I) → ℝ) : Prop :=
  Monotone F ∧ Measurable F ∧ (∀ p, 0 ≤ F p) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (U : Fin K → Ω → I),
      (∀ k, HasLaw (fun ω => (U k ω : ℝ)) (volume.restrict (Icc (0 : ℝ) 1)) μ) →
        IsValidPValue μ fun ω => F fun k => U k ω

-- The supremum of `ℙ(F(U_1, …, U_K) ≤ ε)` over all probability spaces `Ω : Type` and all
-- families of random variables `U k : Ω → [0, 1]`, each uniform on `[0, 1]`: the left side of
-- Eq. (5) of Vovk and Wang (2020).
noncomputable def mergingSup (F : (Fin K → I) → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (U : Fin K → Ω → I)
    (_ : ∀ k, HasLaw (fun ω => (U k ω : ℝ)) (volume.restrict (Icc (0 : ℝ) 1)) μ),
    μ {ω | F (fun k => U k ω) ≤ ε}

-- A merging function is precise when the supremum in Eq. (5) equals `ε` for every
-- `ε ∈ (0, 1)` (Eq. (6) of Vovk and Wang 2020).
def IsPreciseMergingFunction (F : (Fin K → I) → ℝ) : Prop :=
  IsMergingFunction F ∧ ∀ ε ∈ Ioo (0 : ℝ) 1, mergingSup F ε = ENNReal.ofReal ε

-- A family `(F K)_{K ≥ 2}` of merging functions is asymptotically precise when, for every
-- `a ∈ (0, 1)`, `a * F K` is not a merging function for all large enough `K` (Vovk and Wang
-- 2020, Section 3.2). The values `F 0` and `F 1` play no role.
def IsAsymptoticallyPreciseFamily (F : (K : ℕ) → (Fin K → I) → ℝ) : Prop :=
  (∀ K, 2 ≤ K → IsMergingFunction (F K)) ∧
    ∀ a ∈ Ioo (0 : ℝ) 1, ∀ᶠ K in Filter.atTop, ¬IsMergingFunction fun p => a * F K p

/-- **p-value merging functions through the worst case over dependence** (Vovk and Wang 2020,
Eq. (5)). A function $F : [0, 1]^K \to \mathbb{R}$ is a merging function if and only if it is
increasing, Borel measurable and nonnegative and, for every $\varepsilon \in (0, 1)$, the
supremum of $\mathbb{P}(F(U_1, \dots, U_K) \le \varepsilon)$ is at most $\varepsilon$, the
supremum taken over all probability spaces $(\Omega, \mathbb{P})$ with $\Omega$ in `Type` and
all random variables $U_1, \dots, U_K : \Omega \to [0, 1]$, each uniformly distributed on
$[0, 1]$, with arbitrary dependence (`mergingSup`). -/
theorem isMergingFunction_iff_mergingSup_le {F : (Fin K → I) → ℝ} :
    IsMergingFunction F ↔ Monotone F ∧ Measurable F ∧ (∀ p, 0 ≤ F p) ∧
      ∀ ε ∈ Ioo (0 : ℝ) 1, mergingSup F ε ≤ ENNReal.ofReal ε := by
  simp only [IsMergingFunction, mergingSup, iSup_le_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h ε hε Ω _ μ _ U hU
    exact isValidPValue_iff_forall_mem_Ioo.1 (h Ω μ U hU) ε hε
  · intro h Ω _ μ _ U hU
    exact isValidPValue_iff_forall_mem_Ioo.2 fun ε hε => h ε hε Ω _ μ inferInstance U hU

namespace IsMergingFunction

variable {F : (Fin K → I) → ℝ}

theorem monotone (hF : IsMergingFunction F) : Monotone F :=
  hF.1

theorem measurable (hF : IsMergingFunction F) : Measurable F :=
  hF.2.1

theorem nonneg (hF : IsMergingFunction F) (p : Fin K → I) : 0 ≤ F p :=
  hF.2.2.1 p

-- The last clause of `IsMergingFunction` on a probability space in any universe: a merging
-- function of random variables `U k : Ω → [0, 1]`, each uniform on `[0, 1]`, is a valid p-value.
-- The joint law of the `U k` lives on `Fin K → [0, 1]`, a space in `Type`.
theorem isValidPValue_of_hasLaw (hF : IsMergingFunction F) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Fin K → Ω → I}
    (hU : ∀ k, HasLaw (fun ω => (U k ω : ℝ)) (volume.restrict (Icc (0 : ℝ) 1)) μ) :
    IsValidPValue μ fun ω => F fun k => U k ω := by
  have hUk (k : Fin K) : AEMeasurable (U k) μ :=
    unitInterval.measurableEmbedding_coe.aemeasurable_comp_iff.1 (hU k).aemeasurable
  have hV : AEMeasurable (fun ω k => U k ω) μ := AEMeasurable.of_eval hUk
  have hcoord (k : Fin K) : HasLaw (fun p : Fin K → I => (p k : ℝ))
      (volume.restrict (Icc (0 : ℝ) 1)) (μ.map fun ω k => U k ω) := by
    have hm : Measurable fun p : Fin K → I => (p k : ℝ) :=
      measurable_subtype_coe.comp (measurable_pi_apply k)
    refine ⟨hm.aemeasurable, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hV]
    exact (hU k).map_eq
  intro t ht
  have h := hF.2.2.2 (Fin K → I) (μ.map fun ω k => U k ω) (fun k p => p k) hcoord t ht
  rwa [Measure.map_apply_of_aemeasurable hV (measurableSet_le hF.measurable measurable_const)]
    at h

/-- **p-value merging functions merge arbitrarily dependent p-variables** (Vovk and Wang 2020,
Section 2). Let $F : [0, 1]^K \to \mathbb{R}$ be a merging function and let
$P_1, \dots, P_K : \Omega \to [0, 1]$ be p-variables on one probability space
$(\Omega, \mu)$, with arbitrary dependence: each $P_k$ is almost everywhere measurable and
$\mu(P_k \le t) \le t$ for every $t \in [0, 1]$. Then $F(P_1, \dots, P_K)$ is a p-variable:
$\mu(F(P_1, \dots, P_K) \le t) \le t$ for every $t \in [0, 1]$.

On $\Omega \times [0, 1]$, with $\Theta$ uniform on $[0, 1]$ and independent of
$P_1, \dots, P_K$, the distributional transform
$U_k = \mu(P_k < P_k(\omega)) + \Theta \cdot \mu(P_k = P_k(\omega))$ is uniform on $[0, 1]$
(`MathlibExt.Probability.hasLaw_distribTransform`) and
$U_k \le \mu(P_k \le P_k(\omega)) \le P_k(\omega)$; as $F$ is increasing,
$F(U_1, \dots, U_K) \le F(P_1, \dots, P_K)$. -/
theorem isValidPValue_comp (hF : IsMergingFunction F) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Fin K → Ω → I}
    (hPm : ∀ k, AEMeasurable (P k) μ) (hP : ∀ k, IsValidPValue μ fun ω => (P k ω : ℝ)) :
    IsValidPValue μ fun ω => F fun k => P k ω := by
  have hX (k : Fin K) : AEMeasurable (fun ω => (P k ω : ℝ)) μ :=
    measurable_subtype_coe.comp_aemeasurable (hPm k)
  -- The distributional transform of `P k`, on `Ω × [0, 1]`.
  let U : Fin K → Ω × I → I := fun k q =>
    ⟨MathlibExt.Probability.distribTransform (μ.map fun ω => (P k ω : ℝ)) (P k q.1) q.2,
      MathlibExt.Probability.distribTransform_nonneg _ _ q.2.2.1,
      (MathlibExt.Probability.distribTransform_le_cdf _ _ q.2.2.2).trans (cdf_le_one _ _)⟩
  have hU (k : Fin K) : HasLaw (fun q => (U k q : ℝ)) (volume.restrict (Icc (0 : ℝ) 1))
      (μ.prod volume) :=
    MathlibExt.Probability.hasLaw_distribTransform (hX k)
  have hle (q : Ω × I) (k : Fin K) : U k q ≤ P k q.1 := by
    change MathlibExt.Probability.distribTransform (μ.map fun ω => (P k ω : ℝ)) (P k q.1) q.2
      ≤ (P k q.1 : ℝ)
    calc MathlibExt.Probability.distribTransform (μ.map fun ω => (P k ω : ℝ)) (P k q.1) q.2
        ≤ cdf (μ.map fun ω => (P k ω : ℝ)) (P k q.1) :=
          MathlibExt.Probability.distribTransform_le_cdf _ _ q.2.2.2
      _ = μ.real {ω | (P k ω : ℝ) ≤ P k q.1} := by
          rw [ProbabilityTheory.cdf_eq_real, measureReal_def, measureReal_def,
            Measure.map_apply_of_aemeasurable (hX k) measurableSet_Iic]
          rfl
      _ ≤ P k q.1 := valid_measureReal_le (hP k) (P k q.1).2.1 (P k q.1).2.2
  have hval := hF.isValidPValue_of_hasLaw hU
  intro t ht
  calc μ {ω | F (fun k => P k ω) ≤ t}
      = (μ.prod (volume : Measure I)) ({ω | F (fun k => P k ω) ≤ t} ×ˢ univ) := by
        rw [Measure.prod_prod, measure_univ, mul_one]
    _ ≤ (μ.prod (volume : Measure I)) {q | F (fun k => U k q) ≤ t} :=
        measure_mono fun q hq => (hF.monotone fun k => hle q k).trans hq.1
    _ ≤ ENNReal.ofReal t := hval t ht

-- Real-valued p-variables: a value above `1` is replaced by `1` before merging (as after Eq. (1)
-- of Vovk and Wang 2020), through the clamp `projIcc 0 1` to `[0, 1]`, which is the identity on
-- `[0, 1]`.
theorem isValidPValue_comp_projIcc (hF : IsMergingFunction F) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Fin K → Ω → ℝ}
    (hPm : ∀ k, AEMeasurable (P k) μ) (hP : ∀ k, IsValidPValue μ (P k)) :
    IsValidPValue μ fun ω => F fun k => projIcc 0 1 zero_le_one (P k ω) := by
  refine hF.isValidPValue_comp (fun k => continuous_projIcc.measurable.comp_aemeasurable (hPm k))
    fun k t ht => ?_
  rcases ht.2.eq_or_lt with rfl | ht1
  · simpa using prob_le_one
  · calc μ {ω | (projIcc 0 1 zero_le_one (P k ω) : ℝ) ≤ t} = μ {ω | P k ω ≤ t} := by
          congr 1
          ext ω
          simp only [mem_ofPred_eq, coe_projIcc, max_le_iff, min_le_iff, ht.1, true_and,
            not_le.2 ht1, false_or]
      _ ≤ ENNReal.ofReal t := hP k t ht

end IsMergingFunction

/-- **The Bonferroni p-value merging function.** For $K \ge 1$, the function
$p \mapsto K \cdot \min(p_1, \dots, p_K)$ on $[0, 1]^K$ is a merging function: for random
variables $U_1, \dots, U_K$, each uniform on $[0, 1]$, with arbitrary dependence,
$\mathbb{P}(K \cdot \min_k U_k \le t) \le \sum_k \mathbb{P}(U_k \le t / K) = K \cdot (t / K) = t$
for every $t \in [0, 1]$ (Vovk and Wang 2020, Eq. (1), and the case $r = -\infty$ of their
Proposition 8). -/
theorem isMergingFunction_bonferroni (hK : K ≠ 0) :
    IsMergingFunction fun p : Fin K → I => K * ⨅ k, (p k : ℝ) := by
  have : Nonempty (Fin K) := ⟨⟨0, Nat.pos_of_ne_zero hK⟩⟩
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  refine ⟨fun p q hpq => ?_, ?_, fun p => ?_, fun Ω _ μ _ U hU => ?_⟩
  · exact mul_le_mul_of_nonneg_left (ciInf_mono (Finite.bddBelow_range _) fun k => hpq k)
      hKpos.le
  · exact measurable_const.mul
      (Measurable.iInf fun k => measurable_subtype_coe.comp (measurable_pi_apply k))
  · exact mul_nonneg hKpos.le (le_ciInf fun k => (p k).2.1)
  · intro t ht
    have hset : {ω | (K : ℝ) * ⨅ k, (U k ω : ℝ) ≤ t} =
        {ω | ∃ k ∈ (Finset.univ : Finset (Fin K)), (U k ω : ℝ) ≤ t / K} := by
      ext ω
      simp only [mem_ofPred_eq, Finset.mem_univ, true_and]
      rw [← le_div_iff₀' hKpos]
      obtain ⟨k, hk⟩ := exists_eq_ciInf_of_finite (f := fun k => (U k ω : ℝ))
      constructor
      · intro h
        exact ⟨k, hk ▸ h⟩
      · rintro ⟨j, hj⟩
        exact (ciInf_le (Finite.bddBelow_range _) j).trans hj
    have hc : t / K ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hKpos.le,
        (div_le_one hKpos).2 (ht.2.trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hK))⟩
    rw [hset]
    calc _ ≤ ENNReal.ofReal ((Finset.univ : Finset (Fin K)).card * (t / K)) :=
          measure_exists_mem_le_le μ (fun k ω => (U k ω : ℝ)) Finset.univ
            (fun k _ => isValidPValue_of_hasLaw_uniform (hU k)) hc
      _ = ENNReal.ofReal t := by
          rw [Finset.card_univ, Fintype.card_fin]
          congr 1
          field_simp

end MathlibExt.Probability.Statistics.MultipleTesting
