/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Survival.ProcessAsymptotics

/-!
# Tests for the process-level survival limits

* Grid step paths: values at the grid times, including the start (`0`) and the horizon (`τ`).
* Nelson–Aalen increments: on the risk set the error and martingale increments agree; with an
  empty risk set and a positive hazard they differ (so the support hypothesis is needed).
* Concrete Kaplan–Meier and Aalen–Johansen values through the grid maps, the single-cause
  reduction of Aalen–Johansen to `1 - Ŝ`, and `ajDeriv` at `x = 0` (cumulative sums).
* A satisfiable instance of the J1 Nelson–Aalen theorem (all hypotheses discharged, degenerate
  data), and satisfiable instances of the Kaplan–Meier and Aalen–Johansen grid theorems.
* The covariance theorems applied in boundary cases.
* No support bounds on the grid: `hΛ` admits `ΔΛ = 2` with `S = -1`, and gives only `S ≠ 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open MathlibExt.Probability.Statistics.ProcessAsymptotics MathlibExt.Probability.Martingale
open MathlibExt.Probability.Statistics.CountingProcess (nelsonAalenProcess stochasticIntegral
  aalenCompensator)
open MathlibExt.Probability.Statistics.FunctionalDelta (prodIntegral duhamelDeriv gridIncrements
  gridIncrements_apply)
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.Statistics.Survival.ProcessAsymptotics

/-! ### Grid step paths -/

example (a b : ℝ) : gridPath 1 2 ![a, b] (gridTime zero_le_one 2 0 (by norm_num)) = 0 := by
  rw [gridPath_apply_gridTime one_pos]
  simp

example (a b : ℝ) : gridPath 1 2 ![a, b] (gridTime zero_le_one 2 1 (by norm_num)) = a := by
  rw [gridPath_apply_gridTime one_pos]
  simp [Finset.sum_filter]

/-- At the horizon `τ = 2 τ / 2` the step path has collected every increment. -/
example (a b : ℝ) : gridPath 1 2 ![a, b] (gridTime zero_le_one 2 2 le_rfl) = a + b := by
  rw [gridPath_apply_gridTime one_pos]
  simp [Finset.sum_filter, Fin.sum_univ_two]

example (y z : Fin 3 → ℝ) : edist (gridPath 2 3 y) (gridPath 2 3 z) ≤ 3 * edist y z := by
  simpa using lipschitzWith_gridPath 2 3 y z

/-! ### Nelson–Aalen increments and paths -/

/-- One death per step among one subject at risk, hazard increments `1/2`: the error increment
`√n (1 - 1/2)` equals the martingale increment. -/
example (n i : ℕ) :
    naErrorIncrement n (fun k (_ : Unit) => (k : ℝ)) (fun _ _ => 1) (fun k => (k : ℝ) / 2) i () =
      naMartingaleIncrement n (fun k (_ : Unit) => (k : ℝ)) (fun _ _ => 1)
        (fun k => (k : ℝ) / 2) i () :=
  naErrorIncrement_eq_naMartingaleIncrement (by norm_num)

/-- **The support hypothesis is needed**: with nobody at risk and a unit hazard increment, the
error increment is `-√n · 1 = -1` (for `n = 1`) while the martingale increment is `0`. -/
example :
    naErrorIncrement 1 (fun _ (_ : Unit) => (0 : ℝ)) (fun _ _ => 0) (fun k => (k : ℝ)) 0 () = -1 ∧
      naMartingaleIncrement 1 (fun _ (_ : Unit) => (0 : ℝ)) (fun _ _ => 0)
        (fun k => (k : ℝ)) 0 () = 0 := by
  simp [naErrorIncrement, naMartingaleIncrement, nelsonAalenProcess, stochasticIntegral]

/-- The error path at a grid time is `√n (Â_k - (α_k - α_0))`. -/
example (n : ℕ) :
    naErrorPath 1 2 n (fun k (_ : Unit) => (k : ℝ)) (fun _ _ => 1) (fun k => (k : ℝ) / 2) ()
        (gridTime zero_le_one 2 2 le_rfl) = √(n : ℝ) * (2 - 1) := by
  rw [naErrorPath_apply_gridTime one_pos]
  simp [nelsonAalenProcess, stochasticIntegral]

example (n : ℕ) :
    naErrorPath 1 3 n (fun k (_ : Unit) => (k : ℝ)) (fun _ _ => 2) (fun k => (k : ℝ) / 2) () =
      naMartingalePath 1 3 n (fun k (_ : Unit) => (k : ℝ)) (fun _ _ => 2)
        (fun k => (k : ℝ) / 2) () :=
  naErrorPath_eq_naMartingalePath fun _ _ => by norm_num

/-! ### A satisfiable instance of the J1 Nelson–Aalen theorem -/

/-- Degenerate data (no deaths, one subject at risk, zero hazard) on `[0, 1]`: every hypothesis
of `tendstoInDistribution_naErrorPath` is discharged, including tightness and the support
condition, and the conclusion is J1 convergence to the zero path. -/
example :
    TendstoInDistribution
      (fun n => naErrorPath 1 1 n (fun _ (_ : Unit) => (0 : ℝ)) (fun _ _ => 1) (fun _ => 0))
      atTop (fun _ : Unit => SkorokhodSpace.ofContinuous 0)
      (fun _ => Measure.dirac ()) (Measure.dirac ()) := by
  have hpath : ∀ n (ω : Unit) t, naMartingalePath 1 1 n (fun _ (_ : Unit) => (0 : ℝ))
      (fun _ _ => 1) (fun _ => 0) ω t = 0 := by
    intro n ω t
    have hinc : ∀ i, naMartingaleIncrement n (fun _ (_ : Unit) => (0 : ℝ)) (fun _ _ => 1)
        (fun _ => 0) i ω = 0 := by
      intro i
      simp [naMartingaleIncrement, aalenCompensator, stochasticIntegral]
    change gridPathFun 1 1 (fun i => naMartingaleIncrement n (fun _ (_ : Unit) => (0 : ℝ))
      (fun _ _ => 1) (fun _ => 0) i ω) t = 0
    simp [gridPathFun, hinc]
  refine tendstoInDistribution_naErrorPath (τ := 1) one_pos (fun _ => 1)
    (fun _ _ _ => 0) (fun _ _ _ => 1) (fun _ _ => 0) (fun _ _ => measurable_const)
    (fun _ _ => measurable_const) ?_ (fun _ _ => 0) (fun _ => 0) (fun _ => aemeasurable_const)
    ?_ ?_ ?_
  · simp
  · rw [Set.range_const, isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨{0}, isCompact_singleton, fun μ hμ => ?_⟩
    rw [Set.mem_singleton_iff] at hμ
    subst hμ
    rw [Measure.map_const, measure_univ, one_smul,
      Measure.dirac_apply' _ isClosed_singleton.measurableSet.compl]
    simp
  · intro I
    exact tendstoInDistribution_const (l := atTop) aemeasurable_const
  · intro ε hε
    refine ⟨fun _ => ∅, fun _ => MeasurableSet.empty, by simp, fun n ω _ t => ?_⟩
    rw [hpath]
    simp [hε.le]

/-- The Brownian wrapper gives an AE-measurable limit for an arbitrary continuous path-valued `Z`,
without taking path-level AE measurability as an input. -/
example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {τ : ℝ} (hτ : 0 < τ)
    (K : ℕ → ℕ) (N Y : ℕ → ℕ → Ω → ℝ) (α : ℕ → ℕ → ℝ)
    (hN : ∀ n k, Measurable (N n k)) (hY : ∀ n k, Measurable (Y n k))
    (hsupp : Tendsto (fun n => P.real {ω | ∃ i < K n, Y n (i + 1) ω = 0}) atTop (𝓝 0))
    (V : ℕ → Ω → C(Set.Icc (0 : ℝ) τ, ℝ)) (Z : Ω' → C(Set.Icc (0 : ℝ) τ, ℝ))
    (hV : ∀ n, AEMeasurable (V n) P)
    (htight : IsTightMeasureSet (Set.range fun n => P.map (V n)))
    (hfdd : ∀ I : Finset (Set.Icc (0 : ℝ) τ),
      TendstoInDistribution (fun n ω => I.restrict (fun t => V n ω t)) atTop
        (fun ω => I.restrict (fun t => Z ω t)) (fun _ => P) P')
    (hjump : ∀ ε : ℝ, 0 < ε → ∃ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) ∧
      Tendsto (fun n => P.real (A n)) atTop (𝓝 0) ∧
      ∀ n, ∀ ω ∉ A n, ∀ t, |naMartingalePath τ (K n) n (N n) (Y n) (α n) ω t - V n ω t| ≤ ε)
    {B : ℝ≥0 → Ω' → ℝ} (hB : IsBrownianReal B P') {σsq : Set.Icc (0 : ℝ) τ → ℝ≥0}
    (hσ : Monotone σsq) (hZB : ∀ᵐ ω' ∂P', ∀ t, Z ω' t = B (σsq t) ω') :
    AEMeasurable (fun ω' => SkorokhodSpace.ofContinuous (Z ω')) P' :=
  (tendstoInDistribution_naErrorPath_timeChangedBrownian hτ K N Y α hN hY hsupp V Z hV htight
    hfdd hjump hB hσ hZB).1.aemeasurable_limit

/-- The time-changed Brownian covariance formula at the two endpoints. -/
example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {τ : ℝ} (hτ : 0 < τ)
    {B : ℝ≥0 → Ω' → ℝ} (hB : IsPreBrownianReal B P') {σsq : Set.Icc (0 : ℝ) τ → ℝ≥0}
    (hσ : Monotone σsq) {Z : Ω' → C(Set.Icc (0 : ℝ) τ, ℝ)}
    (hZB : ∀ᵐ ω' ∂P', ∀ t, Z ω' t = B (σsq t) ω') :
    cov[fun ω' => Z ω' ⟨0, le_rfl, hτ.le⟩, fun ω' => Z ω' ⟨τ, hτ.le, le_rfl⟩; P'] =
      σsq ⟨0, le_rfl, hτ.le⟩ := by
  rw [covariance_timeChangedBrownian hB hσ hZB]
  congr
  exact min_eq_left (Subtype.mk_le_mk.2 hτ.le)

/-! ### Kaplan–Meier on the grid -/

/-- One step, one death among two at risk: `Ŝ_1 = 1/2`, via the product-integral bridge. -/
example : kmGridVector 1 (fun k (_ : Unit) => (k : ℝ)) (fun _ _ => 2) () 0 = 1 / 2 := by
  rw [kmGridVector_eq_prodIntegral]
  have h : Iic (0 : Fin 1) = {0} := by decide
  simp [prodIntegral, h, gridIncrements_naGridVector, nelsonAalenProcess,
    stochasticIntegral]
  norm_num

example : naGridVector 2 (fun k (_ : Unit) => (k : ℝ)) (fun _ _ => 2) () 1 = 1 := by
  simp [naGridVector, nelsonAalenProcess, stochasticIntegral]

/-- The closed Greenwood form of the Kaplan–Meier limit functional, one grid point. -/
example (x h : Fin 1 → ℝ) (hx : 1 + x 0 ≠ 0) :
    (-duhamelDeriv x h) 0 = -h 0 := by
  rw [neg_duhamelDeriv_apply_eq_sum x h (fun i => by fin_cases i; exact hx)]
  have h1 : Iic (0 : Fin 1) = {0} := by decide
  simp [h1, prodIntegral, hx]

/-- The Kaplan–Meier grid theorem has satisfiable hypotheses: with no deaths the Nelson–Aalen
vector is `0`, and the conclusion is convergence to `0`. -/
example (v : Fin 2 → ℝ) :
    TendstoInDistribution
      (fun (n : ℕ) ω => √(n : ℝ) • (kmGridVector 2 (fun _ (_ : Fin 2 → ℝ) => (0 : ℝ))
        (fun _ _ => 1) ω - prodIntegral (-gridIncrements 0)))
      atTop (fun _ => -duhamelDeriv (-gridIncrements 0)
        (gridIncrements (0 : Fin 2 → ℝ)))
      (fun _ => Measure.dirac v) (Measure.dirac v) :=
  tendstoInDistribution_kmGridVector (fun _ _ _ => 0) (fun _ _ _ => 1) (Λ := 0) (G := fun _ => 0)
    ((tendstoInDistribution_const (l := atTop) (Z := (0 : (Fin 2 → ℝ) → Fin 2 → ℝ))
      aemeasurable_const).congr (fun n => ae_of_all _ fun ω => by
        ext j
        simp [naGridVector, nelsonAalenProcess, stochasticIntegral])
      (ae_of_all _ fun _ => rfl))

/-- Boundary case of the covariance theorems: deterministic (zero) increments have zero
variance, and both the Nelson–Aalen and Greenwood covariances vanish. -/
example (Λ : Fin 2 → ℝ) (hΛ : ∀ i, gridIncrements Λ i ≠ 1) (a b : Fin 2) :
    cov[fun _ : Unit => (-duhamelDeriv (-gridIncrements Λ)
        (0 : Fin 2 → ℝ)) a,
      fun _ => (-duhamelDeriv (-gridIncrements Λ)
        (0 : Fin 2 → ℝ)) b; Measure.dirac ()] = 0 := by
  rw [covariance_kmGridLimit (P' := Measure.dirac ()) Λ (fun _ => 0) 0
    (fun _ => memLp_const 0) (fun _ _ => by simp) hΛ]
  simp

example (a b : Fin 3) :
    cov[fun _ : Unit => ∑ _i ∈ Iic a, (0 : ℝ), fun _ => ∑ _i ∈ Iic b, (0 : ℝ);
      Measure.dirac ()] = ∑ i ∈ Iic (min a b), (0 : Fin 3 → ℝ) i :=
  covariance_naGridLimit (fun _ _ => 0) 0 (fun _ => memLp_const 0)
    (fun _ _ => by simp) a b

/-! ### Aalen–Johansen on the grid -/

/-- Two grid points, one cause: `F(t₁) = a + (1 - a) b`, the complement of the Kaplan–Meier
survival `(1 - a)(1 - b)`. -/
example (a b : ℝ) : ajIncidence ![![a], ![b]] 1 0 = a + (1 - a) * b := by
  have h1 : Iic (1 : Fin 2) = {0, 1} := by decide
  have h2 : Iio (0 : Fin 2) = ∅ := by decide
  have h3 : Iio (1 : Fin 2) = {0} := by decide
  simp [ajIncidence, h1, h2, h3]

/-- Two causes at one grid point: each cause contributes its own hazard increment. -/
example (a b : ℝ) : ajIncidence ![![a, b]] 0 1 = b := by
  have h1 : Iic (0 : Fin 1) = {0} := by decide
  simp [ajIncidence, h1]

/-- At `x = 0` the Aalen–Johansen derivative is the cumulative sum of the perturbation. -/
example {K r : ℕ} (h : Fin K → Fin r → ℝ) (j : Fin K) (c : Fin r) :
    ajDeriv 0 h j c = ∑ i ∈ Iic j, h i c := by
  simp [ajDeriv_apply]

example (i : Fin 2) (c : Fin 3) (y : Fin 2 → Fin 3 → ℝ) : ajCoord i c y = y i c := rfl

open MathlibExt.Probability.Statistics.CompetingRisks in
/-- One grid time, one failure of cause `0` and one censoring among two at risk:
`F̂_0(t₀) = 1/2`, via the grid-map bridge. -/
example : let D : CompetingRiskData 1 1 :=
      ⟨fun _ => 0, Subsingleton.strictMono _, fun _ _ => 1, fun _ => 1⟩
    D.cumulativeIncidence 0 (D.time 0) = 1 / 2 := by
  intro D
  rw [cumulativeIncidence_time_eq_ajIncidence]
  have hr : D.atRisk 0 = 2 := by decide
  have h1 : Iic (0 : Fin 1) = {0} := by decide
  have h2 : Iio (0 : Fin 1) = ∅ := by decide
  simp [ajIncidence, h1, h2, hr, D]

/-- The Aalen–Johansen grid theorem has satisfiable hypotheses (constant hazard estimates). -/
example (v : Fin 2 → ℝ) (x : Fin 2 → Fin 3 → ℝ) :
    TendstoInDistribution
      (fun (n : ℕ) (_ : Fin 2 → ℝ) => √(n : ℝ) • (ajIncidence x - ajIncidence x))
      atTop (fun _ => ajDeriv x 0) (fun _ => Measure.dirac v) (Measure.dirac v) :=
  tendstoInDistribution_ajIncidence (xhat := fun _ _ => x) (G := fun _ => 0)
    ((tendstoInDistribution_const (l := atTop) aemeasurable_const).congr
      (fun n => ae_of_all _ fun ω => by simp) (ae_of_all _ fun _ => rfl))

/-- Boundary case of the Aalen–Johansen covariance: zero covariance matrix gives zero. -/
example (x : Fin 2 → Fin 2 → ℝ) (j j' : Fin 2) (c c' : Fin 2) :
    cov[fun _ : Unit => ajDeriv x 0 j c, fun _ => ajDeriv x 0 j' c'; Measure.dirac ()] = 0 := by
  rw [covariance_ajLimit (P' := Measure.dirac ()) x (fun _ => 0) 0 (fun _ => memLp_const 0)
    (fun _ _ => by simp)]
  simp

/-! ### Covariance theorems with non-zero variance -/

/-- The uniform law on `Bool`. -/
noncomputable def μB : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure μB :=
  ⟨by simpa [μB, ← two_mul] using ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

/-- A Rademacher variable: `±1` with probability `1/2` each. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma μB_real_singleton (b : Bool) : μB.real {b} = 1 / 2 := by
  cases b <;> simp [μB, Measure.real]

lemma memLp_sgn_mul (a : ℝ) : MemLp (fun b => a * sgn b) 2 μB :=
  MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable |a|
    (ae_of_all _ fun b => by cases b <;> simp [sgn])

/-- The Rademacher variable has variance `1`. -/
lemma covariance_sgn : cov[sgn, sgn; μB] = 1 := by
  have hint : ∀ f : Bool → ℝ, Integrable f μB := fun f => Integrable.of_finite
  have hmean : μB[sgn] = 0 := by
    rw [integral_fintype (hint _)]
    simp [μB_real_singleton, sgn]
  unfold covariance
  rw [hmean, integral_fintype (hint _)]
  simp [μB_real_singleton, sgn]
  norm_num

/-- **Greenwood covariance, non-degenerate instance.** One grid point with hazard jump `1/2`
and a Rademacher Nelson–Aalen increment (variance `1`): the Kaplan–Meier limit is
`-S₀ W / (1 - 1/2) = -W`, with variance `S₀² · 1 / (1 - 1/2)² = 1`. -/
example :
    cov[fun b => (-duhamelDeriv (-gridIncrements (![1 / 2] : Fin 1 → ℝ))
        (fun _ => sgn b)) 0,
      fun b => (-duhamelDeriv (-gridIncrements (![1 / 2] : Fin 1 → ℝ)) (fun _ => sgn b)) 0;
      μB] = 1 := by
  have hΔ : ∀ i : Fin 1, gridIncrements (![1 / 2] : Fin 1 → ℝ) i = 1 / 2 := fun i => by
    fin_cases i
    simp [gridIncrements_apply]
  rw [covariance_kmGridLimit (P' := μB) ![1 / 2] (fun b _ => sgn b) 1
    (fun _ => by simp)
    (fun i i' => by fin_cases i; fin_cases i'; simp [covariance_sgn])
    (fun i => by rw [hΔ]; norm_num)]
  have h1 : Iic (0 : Fin 1) = {0} := by decide
  simp only [prodIntegral, h1, Finset.prod_singleton, Pi.neg_apply, hΔ]
  norm_num

/-- **The grid theorems carry no support bounds.** The hazard jump `ΔΛ 0 = 2` satisfies the
Greenwood hypothesis `hΛ` (no jump equals `1`), yet the survival value is `S 0 = -1`: `hΛ` gives
only `S ≠ 0`, not `S > 0`. -/
example : (∀ i, gridIncrements (![2] : Fin 1 → ℝ) i ≠ 1) ∧
    prodIntegral (-gridIncrements (![2] : Fin 1 → ℝ)) 0 = -1 := by
  have hΔ : ∀ i : Fin 1, gridIncrements (![2] : Fin 1 → ℝ) i = 2 := fun i => by
    fin_cases i
    simp [gridIncrements_apply]
  have h1 : Iic (0 : Fin 1) = {0} := by decide
  refine ⟨fun i => by rw [hΔ]; norm_num, ?_⟩
  simp only [prodIntegral, h1, Finset.prod_singleton, Pi.neg_apply, hΔ]
  norm_num

/-- What `hΛ` does give: no hazard jump equal to `1` makes every survival value nonzero. -/
example {K : ℕ} (Λ : Fin K → ℝ) (hΛ : ∀ i, gridIncrements Λ i ≠ 1) (j : Fin K) :
    prodIntegral (-gridIncrements Λ) j ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => by
    rw [Pi.neg_apply, ← sub_eq_add_neg]
    exact sub_ne_zero.2 (hΛ i).symm

/-- **Aalen–Johansen covariance with tied causes, non-degenerate instance.** One grid time,
two causes whose limits are perfectly negatively correlated (`G₀ = W`, `G₁ = -W`, `W`
Rademacher), the multinomial-type covariance `Γ p q = s p s q`. At one grid time `ajDeriv x h 0 c
= h 0 c`, so the cross-cause covariance of the Aalen–Johansen limit is `-1`. -/
example (x : Fin 1 → Fin 2 → ℝ) :
    cov[fun b => ajDeriv x (fun _ c => ![1, -1] c * sgn b) 0 0,
      fun b => ajDeriv x (fun _ c => ![1, -1] c * sgn b) 0 1; μB] = -1 := by
  rw [covariance_ajLimit (P' := μB) x (fun b _ c => ![1, -1] c * sgn b)
    (fun p q => ![1, -1] p.2 * ![1, -1] q.2) (fun p => memLp_sgn_mul _)
    (fun p q => by
      change cov[fun b => ![1, -1] p.2 * sgn b, fun b => ![1, -1] q.2 * sgn b; μB] = _
      rw [covariance_const_mul_left, covariance_const_mul_right, covariance_sgn, mul_one])]
  have h1 : Iic (0 : Fin 1) = {0} := by decide
  have h2 : Iio (0 : Fin 1) = ∅ := by decide
  simp [ajDeriv_apply, h1, h2, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.single_apply]

end MathlibExtTest.Probability.Statistics.Survival.ProcessAsymptotics
