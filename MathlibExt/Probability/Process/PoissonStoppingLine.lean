/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonCountableCut
public import MathlibExt.Probability.Process.PoissonPathSplit
public import MathlibExt.Probability.Process.StabilizingPathLaw

/-! # Poisson futures at rectangular cuts -/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal MeasureTheory Topology

namespace ProbabilityTheory.PoissonStoppingLine

-- Extend each observed prefix constantly beyond its cut, so all histories share a codomain.
@[nolint docBlame] noncomputable def past {ι Ω : Type*} (N : ι → ℝ≥0 → Ω → ℕ)
    (s : ι → ℝ≥0) (ω : Ω) (i : ι) (t : ℝ≥0) : ℕ := N i (min (s i) t) ω

@[nolint docBlame] def future {ι Ω : Type*} (N : ι → ℝ≥0 → Ω → ℕ)
    (s : ι → ℝ≥0) (ω : Ω) (i : ι) (t : ℝ≥0) : ℕ := N i (s i + t) ω - N i (s i) ω

-- The rectangle's observed past, with a separate cutoff for each counting path.
@[instance_reducible, nolint docBlame]
noncomputable def rectanglePast {ι Ω : Type*} (N : ι → ℝ≥0 → Ω → ℕ)
    (s : ι → ℝ≥0) : MeasurableSpace Ω := MeasurableSpace.comap (past N s) inferInstance

lemma measurable_past {ι Ω : Type*} [MeasurableSpace Ω] {N : ι → ℝ≥0 → Ω → ℕ}
    (hm : ∀ i t, Measurable (N i t)) (s : ι → ℝ≥0) : Measurable (past N s) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun t ↦ hm i (min (s i) t)

lemma measurable_future {ι Ω : Type*} [MeasurableSpace Ω] {N : ι → ℝ≥0 → Ω → ℕ}
    (hm : ∀ i t, Measurable (N i t)) (s : ι → ℝ≥0) : Measurable (future N s) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun t ↦ (hm i (s i + t)).sub (hm i (s i))

lemma rectanglePast_le {ι Ω : Type*} [m : MeasurableSpace Ω] {N : ι → ℝ≥0 → Ω → ℕ}
    (hm : ∀ i t, Measurable (N i t)) (s : ι → ℝ≥0) : rectanglePast N s ≤ m :=
  (measurable_past hm s).comap_le

lemma rectanglePast_mono {ι Ω : Type*} (N : ι → ℝ≥0 → Ω → ℕ) {s t : ι → ℝ≥0}
    (hst : s ≤ t) : rectanglePast N s ≤ rectanglePast N t := by
  let restrict (w : ι → ℝ≥0 → ℕ) (i : ι) (u : ℝ≥0) := w i (min (s i) u)
  have hm : Measurable restrict := Measurable.of_eval fun i ↦ Measurable.of_eval fun u ↦
    (measurable_pi_apply (min (s i) u)).comp (measurable_pi_apply i)
  have he : past N s = restrict ∘ past N t := by
    funext ω i u
    change N i (min (s i) u) ω = N i (min (t i) (min (s i) u)) ω
    rw [min_eq_right ((min_le_left _ _).trans (hst i))]
  unfold rectanglePast
  rw [he, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hm.comap_le

-- A single law for the full array of independent future paths, regardless of cut times.
@[nolint docBlame] noncomputable def driversLaw {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (P : Measure Ω) (N : ι → ℝ≥0 → Ω → ℕ) : Measure (ι → ℝ≥0 → ℕ) :=
  Measure.pi fun i ↦ P.map fun ω t ↦ N i t ω

instance {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ι → ℝ≥0 → Ω → ℕ) : IsProbabilityMeasure (driversLaw P N) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun i ↦ P.map fun ω t ↦ N i t ω))

lemma measure_inter_future_at_rectangle {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ι → ℝ≥0 → Ω → ℕ} {r : ι → ℝ≥0}
    (hN : ∀ i, IsPoissonProcess (N i) (r i) P) (hm : ∀ i t, Measurable (N i t))
    (hi : iIndepFun (fun i ω t ↦ N i t ω) P) {s : ι → ℝ≥0}
    {B : Set Ω} (hB : MeasurableSet[rectanglePast N s] B)
    {A : Set (ι → ℝ≥0 → ℕ)} (hA : MeasurableSet A) :
    P (B ∩ future N s ⁻¹' A) = P B * driversLaw P N A := by
  obtain ⟨U, hU, hu⟩ := MeasurableSpace.measurableSet_comap.mp hB
  have h := (hasLaw_poisson_paths_at_deterministic_cuts r hN hm hi s).measure_eq
    (p := fun x ↦ x ∈ U ×ˢ A) (hU.prod hA)
  change P (past N s ⁻¹' U ∩ future N s ⁻¹' A) =
    ((P.map (past N s)).prod (driversLaw P N)) (U ×ˢ A) at h
  rw [Measure.prod_prod, Measure.map_apply (measurable_past hm s) hU, hu] at h
  exact h

-- Future Poisson path law at a countably valued rectangular cut. Each possible cut is an array of
-- deterministic clock readings. If the slice of an event at each possible cut is measurable in
-- that rectangle's past, the joint law of all shifted future paths factors on the event and is
-- the product of the original Poisson path laws. The clocks need not be cut at the same time.
--
-- Source: derived here from the deterministic product law and countable additivity.
theorem measure_inter_future_at_countable_cut {ι Ω J : Type*} [Fintype ι] [Countable J]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ι → ℝ≥0 → Ω → ℕ} {r : ι → ℝ≥0}
    (hN : ∀ i, IsPoissonProcess (N i) (r i) P) (hm : ∀ i t, Measurable (N i t))
    (hi : iIndepFun (fun i ω t ↦ N i t ω) P)
    (cut : Ω → J) (s : J → ι → ℝ≥0) (hc : ∀ j, MeasurableSet {ω | cut ω = j})
    {B : Set Ω} (hB : MeasurableSet B)
    (hBc : ∀ j, MeasurableSet[rectanglePast N (s j)] (B ∩ {ω | cut ω = j}))
    {A : Set (ι → ℝ≥0 → ℕ)} (hA : MeasurableSet A) :
    P (B ∩ (fun ω ↦ future N (s (cut ω)) ω) ⁻¹' A) = P B * driversLaw P N A :=
  measure_select_countable_factor cut (fun j ↦ future N (s j)) hc
    (fun j ↦ measurable_future hm (s j)) hB
    (fun j _ hA' ↦ measure_inter_future_at_rectangle hN hm hi (hBc j) hA') hA

-- Flatten the finitely many clocks and the observation times into one cylinder index type.
@[nolint docBlame] def flattenPaths (ι : Type*) :
    (ι → ℝ≥0 → ℕ) ≃ᵐ ((ι × ℝ≥0) → ℕ) where
  toEquiv := (Equiv.curry ι ℝ≥0 ℕ).symm
  measurable_toFun := Measurable.of_eval fun j ↦
    (measurable_pi_apply j.2).comp (measurable_pi_apply j.1)
  measurable_invFun := Measurable.of_eval fun i ↦ Measurable.of_eval fun t ↦
    measurable_pi_apply (i, t)

private lemma eventually_future_coordinate_eq {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (ω : Ω)
    (hR : IsRightContinuous fun t ↦ N t ω) {q : ℕ → ℝ≥0} {v : ℝ≥0}
    (hq : Tendsto q atTop (𝓝 v)) (hle : ∀ᶠ n in atTop, v ≤ q n) (t : ℝ≥0) :
    ∀ᶠ n in atTop, N (q n + t) ω - N (q n) ω = N (v + t) ω - N v ω := by
  have h (a : ℝ≥0) : ∀ᶠ n in atTop, N (q n + a) ω = N (v + a) ω := by
    have h₁ : Tendsto (fun n ↦ q n + a) atTop (𝓝 (v + a)) := hq.add tendsto_const_nhds
    have h₂ : ∀ᶠ n in atTop, q n + a ∈ Ici (v + a) :=
      hle.mono fun _ hn ↦ add_le_add_left hn a
    have h₃ : Tendsto (fun u ↦ N u ω) (𝓝[Ici (v + a)] (v + a)) (𝓝 (N (v + a) ω)) :=
      (isRightContinuous_iff_continuousWithinAt_Ici.mp hR) (v + a)
    exact (h₃.comp (tendsto_nhdsWithin_iff.mpr ⟨h₁, h₂⟩)).eventually
      (mem_nhds_discrete.mpr (mem_singleton _))
  filter_upwards [h 0, h t] with n h₀ ht
  simp only [add_zero] at h₀
  rw [h₀, ht]

private theorem future_and_factor_of_cut_approx_core {ι Ω J : Type*} [Countable J]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ι → ℝ≥0 → Ω → ℕ} (hm : ∀ i t, Measurable (N i t))
    (hR : ∀ᵐ ω ∂P, ∀ i, IsRightContinuous (fun t ↦ N i t ω))
    (τ : Ω → ι → ℝ≥0) (cut : ℕ → Ω → J) (s : ℕ → J → ι → ℝ≥0)
    (hc : ∀ n j, MeasurableSet {ω | cut n ω = j}) {B : Set Ω} (hB : MeasurableSet B)
    (ν : Measure (ι → ℝ≥0 → ℕ))
    (hF : ∀ n A, MeasurableSet A →
      P (B ∩ (fun ω ↦ future N (s n (cut n ω)) ω) ⁻¹' A) = P B * ν A)
    (hlim : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n ↦ s n (cut n ω) i) atTop (𝓝 (τ ω i)) ∧
      ∀ᶠ n in atTop, τ ω i ≤ s n (cut n ω) i) :
    AEMeasurable (fun ω ↦ future N (τ ω) ω) P ∧
      ∀ A, MeasurableSet A →
        P (B ∩ (fun ω ↦ future N (τ ω) ω) ⁻¹' A) = P B * ν A := by
  let e := flattenPaths ι
  let X (n : ℕ) (ω : Ω) := e (future N (s n (cut n ω)) ω)
  let Y (ω : Ω) := e (future N (τ ω) ω)
  let Q := ν.map e
  have hX (n : ℕ) : Measurable (X n) :=
    e.measurable.comp (measurable_select_countable (cut n) (fun j ↦ future N (s n j))
      (hc n) (fun j ↦ measurable_future hm (s n j)))
  have hY : ∀ᵐ ω ∂P, ∀ j, ∀ᶠ n in atTop, X n ω j = Y ω j := by
    filter_upwards [hR, hlim] with ω hRω hω
    intro j
    exact eventually_future_coordinate_eq (N j.1) ω (hRω j.1) (hω j.1).1 (hω j.1).2 j.2
  have hfactor (n : ℕ) (A : Set ((ι × ℝ≥0) → ℕ)) (hA : MeasurableSet A) :
      P (B ∩ X n ⁻¹' A) = P B * Q A := by
    change P (B ∩ (fun ω ↦ future N (s n (cut n ω)) ω) ⁻¹' (e ⁻¹' A)) = P B * Q A
    rw [hF n _ (e.measurable hA)]
    change P B * ν (e ⁻¹' A) = P B * ν.map e A
    rw [Measure.map_apply e.measurable hA]
  obtain ⟨hYm, h⟩ := aemeasurable_and_factor_of_ae_coordinate_stable hB hX hY hfactor
  constructor
  · have he : e.symm ∘ Y = fun ω ↦ future N (τ ω) ω :=
      funext fun ω ↦ e.symm_apply_apply _
    exact he ▸ e.symm.measurable.comp_aemeasurable hYm
  · intro A hA
    have hu := h (e.symm ⁻¹' A) (e.symm.measurable hA)
    change P (B ∩ Y ⁻¹' (e.symm ⁻¹' A)) = P B * ν.map e (e.symm ⁻¹' A) at hu
    rw [Measure.map_apply e.measurable (e.symm.measurable hA)] at hu
    have hpre : e ⁻¹' (e.symm ⁻¹' A) = A := by ext x; simp
    have hpre' : Y ⁻¹' (e.symm ⁻¹' A) = (fun ω ↦ future N (τ ω) ω) ⁻¹' A := by
      ext ω
      change e.symm (e (future N (τ ω) ω)) ∈ A ↔ future N (τ ω) ω ∈ A
      rw [e.symm_apply_apply]
    rwa [hpre, hpre'] at hu

-- Approximate all clock readings from above on the same dyadic mesh.
private noncomputable def gridVector {ι : Type*} (n : ℕ) (j : ι → ℕ) (i : ι) : ℝ≥0 :=
  IsPoissonProcess.gridTime n (j i)

private noncomputable def roundVector {ι : Type*} (n : ℕ) (s : ι → ℝ≥0) (i : ι) : ℕ :=
  IsPoissonProcess.upperIndex n (s i)

private lemma roundVector_le_iff {ι : Type*} (n : ℕ) (v : ι → ℝ≥0) (j : ι → ℕ) :
    roundVector n v ≤ j ↔ v ≤ gridVector n j := by
  constructor
  · intro h i
    exact (IsPoissonProcess.upperIndex_le_iff n (j i) (v i)).mp (h i)
  · intro h i
    exact (IsPoissonProcess.upperIndex_le_iff n (j i) (v i)).mpr (h i)

private lemma gridVector_mono {ι : Type*} (n : ℕ) : Monotone (gridVector (ι := ι) n) := by
  intro a b hab i
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hab i)) zero_le

-- A rounded slice is the rectangle below its upper reading minus its lower-coordinate slices.
private lemma measurableSet_rounded_slice {ι Ω : Type*} [Countable ι]
    {F : (ι → ℝ≥0) → MeasurableSpace Ω} (hF : Monotone F)
    {τ : Ω → ι → ℝ≥0} {B : Set Ω}
    (hB : ∀ u, MeasurableSet[F u] (B ∩ {ω | τ ω ≤ u}))
    (n : ℕ) (j : ι → ℕ) :
    MeasurableSet[F (gridVector n j)] (B ∩ {ω | roundVector n (τ ω) = j}) := by
  classical
  let lower (i : ι) (k : Fin (j i)) := Function.update j i k.val
  have hlo (i : ι) (k : Fin (j i)) : lower i k ≤ j := by
    intro i'
    by_cases h : i' = i
    · subst i'
      simpa only [lower, Function.update_self] using k.isLt.le
    · simp only [lower, Function.update_of_ne h, le_rfl]
  have hset : B ∩ {ω | roundVector n (τ ω) = j} =
      (B ∩ {ω | roundVector n (τ ω) ≤ j}) \
        ⋃ i, ⋃ k : Fin (j i), B ∩ {ω | roundVector n (τ ω) ≤ lower i k} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, mem_iUnion]
    constructor
    · rintro ⟨hw, he⟩
      refine ⟨⟨hw, he.le⟩, ?_⟩
      rintro ⟨i, k, _, hk⟩
      have hki : j i ≤ k.val := by
        have h := hk i
        rw [he] at h
        simpa only [lower, Function.update_self] using h
      exact k.isLt.not_ge hki
    · rintro ⟨⟨hw, hle⟩, hno⟩
      refine ⟨hw, funext fun i ↦ le_antisymm (hle i) ?_⟩
      by_contra! hlt
      let k : Fin (j i) := ⟨roundVector n (τ ω) i, hlt⟩
      apply hno
      refine ⟨i, k, hw, fun i' ↦ ?_⟩
      by_cases h : i' = i
      · subst i'
        simp only [lower, Function.update_self, k, le_rfl]
      · simpa only [lower, Function.update_of_ne h] using hle i'
  rw [hset]
  simp_rw [roundVector_le_iff]
  refine (hB (gridVector n j)).diff
    (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun k ↦ ?_)
  exact (MeasurableSpace.le_def.mp
    (hF (gridVector_mono n (hlo i k)))) _ (hB (gridVector n (lower i k)))

private theorem future_aemeasurable_and_factor_at_stopping_line_core {ι Ω : Type*} [Finite ι]
    [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ι → ℝ≥0 → Ω → ℕ} (hm : ∀ i t, Measurable (N i t))
    (hR : ∀ᵐ ω ∂P, ∀ i, IsRightContinuous (fun t ↦ N i t ω))
    {F : (ι → ℝ≥0) → MeasurableSpace Ω} (hF : Monotone F) (hFm : ∀ s, F s ≤ m)
    (ν : Measure (ι → ℝ≥0 → ℕ))
    (hdet : ∀ s B, MeasurableSet[F s] B → ∀ A, MeasurableSet A →
      P (B ∩ future N s ⁻¹' A) = P B * ν A)
    (τ : Ω → ι → ℝ≥0) (hτ : ∀ u, MeasurableSet[F u] {ω | τ ω ≤ u})
    {B : Set Ω} (hB : MeasurableSet B)
    (hBτ : ∀ u, MeasurableSet[F u] (B ∩ {ω | τ ω ≤ u})) :
    AEMeasurable (fun ω ↦ future N (τ ω) ω) P ∧
      ∀ A, MeasurableSet A →
        P (B ∩ (fun ω ↦ future N (τ ω) ω) ⁻¹' A) = P B * ν A := by
  let cut (n : ℕ) (ω : Ω) := roundVector n (τ ω)
  have hcut (n : ℕ) (j : ι → ℕ) : MeasurableSet {ω | cut n ω = j} := by
    have h : MeasurableSet[F (gridVector n j)] {ω | cut n ω = j} := by
      simpa only [univ_inter] using
        (measurableSet_rounded_slice hF (B := Set.univ) (fun u ↦ by
          simpa only [univ_inter] using hτ u) n j)
    exact (MeasurableSpace.le_def.mp (hFm (gridVector n j))) _ h
  refine future_and_factor_of_cut_approx_core hm hR τ cut gridVector hcut hB ν
    (fun n A hA ↦ ?_) ?_
  · refine measure_select_countable_factor (cut n) (fun j ↦ future N (gridVector n j))
      (hcut n) (fun j ↦ measurable_future hm (gridVector n j)) hB (fun j U hU ↦ ?_) hA
    exact hdet _ _ (measurableSet_rounded_slice hF hBτ n j) U hU
  · exact Eventually.of_forall fun ω i ↦
      ⟨IsPoissonProcess.tendsto_gridTime_upperIndex (τ ω i),
        Eventually.of_forall fun n ↦ (roundVector_le_iff n (τ ω) (cut n ω)).mp le_rfl i⟩

/-- **Joint Poisson future at a rectangular stopping line.** On a probability space with
measure $P$, let $(N_i)_i$ be finitely many independent Poisson count paths, of rates $r_i$.
Their evaluations are measurable and their paths are almost surely right-continuous. Write
$\mathcal F_u$ for the sigma-algebra generated by all $N_i(v)$ with $0\leq v\leq u_i$,
where $u$ is a deterministic nonnegative vector. Let $\tau$ be a vector of finite
nonnegative times, and let $B$ be an ambient measurable event. Assume both $\{\tau\leq u\}$
and $B\cap\{\tau\leq u\}$ belong to $\mathcal F_u$ for every $u$, with the inequality
understood coordinatewise. Put $V_i(t)=N_i(\tau_i+t)-N_i(\tau_i)$ for $t\geq 0$,
using truncated count subtraction. Then $V$ is almost everywhere measurable and
$P(B\cap\{V\in A\})=P(B)\nu(A)$ for every evaluation-measurable event $A$ of the array,
where $\nu$ is the product of the original individual count-path laws.

Source: derived here by rounding each cut upwards and using the deterministic-cut laws. -/
theorem future_aemeasurable_and_factor_at_stopping_line {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ι → ℝ≥0 → Ω → ℕ} {r : ι → ℝ≥0}
    (hN : ∀ i, IsPoissonProcess (N i) (r i) P) (hm : ∀ i t, Measurable (N i t))
    (hi : iIndepFun (fun i ω t ↦ N i t ω) P)
    (hR : ∀ᵐ ω ∂P, ∀ i, IsRightContinuous (fun t ↦ N i t ω))
    (τ : Ω → ι → ℝ≥0)
    (hτ : ∀ u, MeasurableSet[rectanglePast N u] {ω | τ ω ≤ u})
    {B : Set Ω} (hB : MeasurableSet B)
    (hBτ : ∀ u, MeasurableSet[rectanglePast N u] (B ∩ {ω | τ ω ≤ u})) :
    AEMeasurable (fun ω ↦ future N (τ ω) ω) P ∧
      ∀ A, MeasurableSet A →
        P (B ∩ (fun ω ↦ future N (τ ω) ω) ⁻¹' A) = P B * driversLaw P N A :=
  future_aemeasurable_and_factor_at_stopping_line_core hm hR (fun _ _ h ↦ rectanglePast_mono N h)
    (rectanglePast_le hm) (driversLaw P N)
    (fun _ _ hU _ hA ↦ measure_inter_future_at_rectangle hN hm hi hU hA) τ hτ hB hBτ

-- Independent shifted drivers at a stopping line. At a finite stopping line for a finite family
-- of independent, right-continuous Poisson count paths, the joint shifted path has the product of
-- the original Poisson path laws. In particular the shifted paths are independent. The
-- stopped-past factorization is `future_aemeasurable_and_factor_at_stopping_line`.
--
-- Source: derived here by taking the full event in the stopped-past factorization and projecting
-- the resulting product law.
theorem hasLaw_and_iIndepFun_future_at_stopping_line {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ι → ℝ≥0 → Ω → ℕ} {r : ι → ℝ≥0}
    (hN : ∀ i, IsPoissonProcess (N i) (r i) P) (hm : ∀ i t, Measurable (N i t))
    (hi : iIndepFun (fun i ω t ↦ N i t ω) P)
    (hR : ∀ᵐ ω ∂P, ∀ i, IsRightContinuous (fun t ↦ N i t ω))
    (τ : Ω → ι → ℝ≥0)
    (hτ : ∀ u, MeasurableSet[rectanglePast N u] {ω | τ ω ≤ u}) :
    HasLaw (fun ω ↦ future N (τ ω) ω) (driversLaw P N) P ∧
      iIndepFun (fun i ω ↦ future N (τ ω) ω i) P := by
  obtain ⟨hmF, h⟩ := future_aemeasurable_and_factor_at_stopping_line hN hm hi hR τ hτ
    (B := Set.univ) MeasurableSet.univ (fun u ↦ by simpa only [univ_inter] using hτ u)
  have hl : HasLaw (fun ω ↦ future N (τ ω) ω) (driversLaw P N) P := by
    refine ⟨hmF, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply_of_aemeasurable hmF hA]
    simpa only [univ_inter, measure_univ, one_mul] using h A hA
  let μ (i : ι) := P.map fun ω t ↦ N i t ω
  let (i : ι) : IsProbabilityMeasure (μ i) := inferInstanceAs
    (IsProbabilityMeasure (P.map fun ω t ↦ N i t ω))
  have hl' : HasLaw (fun ω ↦ future N (τ ω) ω) (Measure.pi μ) P := hl
  have hsingle (i : ι) : HasLaw (fun ω ↦ future N (τ ω) ω i) (μ i) P :=
    (measurePreserving_eval μ i).hasLaw.comp hl'
  exact ⟨hl, (iIndepFun_iff_hasLaw_pi_pi hsingle).mpr hl'⟩

-- The σ-algebra generated by the initial data and the observed rectangle of the clocks.
@[instance_reducible, nolint docBlame]
noncomputable def rectanglePastWithInitial {ι Ω E : Type*} [MeasurableSpace E]
    (I : Ω → E) (N : ι → ℝ≥0 → Ω → ℕ) (s : ι → ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω ↦ (I ω, past N s ω)) inferInstance

lemma rectanglePastWithInitial_le {ι Ω E : Type*} [m : MeasurableSpace Ω] [MeasurableSpace E]
    {I : Ω → E} {N : ι → ℝ≥0 → Ω → ℕ} (hI : Measurable I)
    (hm : ∀ i t, Measurable (N i t)) (s : ι → ℝ≥0) : rectanglePastWithInitial I N s ≤ m :=
  (hI.prodMk (measurable_past hm s)).comap_le

lemma rectanglePastWithInitial_mono {ι Ω E : Type*} [MeasurableSpace E]
    (I : Ω → E) (N : ι → ℝ≥0 → Ω → ℕ) : Monotone (rectanglePastWithInitial I N) := by
  intro s t hst
  let restrict (w : ι → ℝ≥0 → ℕ) (i : ι) (u : ℝ≥0) := w i (min (s i) u)
  have hm : Measurable restrict := Measurable.of_eval fun i ↦ Measurable.of_eval fun u ↦
    (measurable_pi_apply (min (s i) u)).comp (measurable_pi_apply i)
  have he : (fun ω ↦ (I ω, past N s ω)) =
      Prod.map id restrict ∘ (fun ω ↦ (I ω, past N t ω)) := by
    funext ω
    congr 1
    funext i u
    change N i (min (s i) u) ω = N i (min (t i) (min (s i) u)) ω
    rw [min_eq_right ((min_le_left _ _).trans (hst i))]
  unfold rectanglePastWithInitial
  rw [he, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_id.prodMap hm).comap_le

lemma hasLaw_initial_past_future_at_rectangle {ι Ω E : Type*}
    [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Ω → E} {N : ι → ℝ≥0 → Ω → ℕ} {r : ι → ℝ≥0}
    (hI : Measurable I) (hInd : IndepFun I (fun ω i t ↦ N i t ω) P)
    (hN : ∀ i, IsPoissonProcess (N i) (r i) P) (hm : ∀ i t, Measurable (N i t))
    (hi : iIndepFun (fun i ω t ↦ N i t ω) P) (s : ι → ℝ≥0) :
    HasLaw (fun ω ↦ ((I ω, past N s ω), future N s ω))
      ((P.map (fun ω ↦ (I ω, past N s ω))).prod (driversLaw P N)) P := by
  let C := ι → ℝ≥0 → ℕ
  let p (w : C) (i : ι) (t : ℝ≥0) := w i (min (s i) t)
  let f (w : C) (i : ι) (t : ℝ≥0) := w i (s i + t) - w i (s i)
  have hp : Measurable p := Measurable.of_eval fun i ↦ Measurable.of_eval fun t ↦
    (measurable_pi_apply _).comp (measurable_pi_apply i)
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro t
    change Measurable (fun w : C ↦ w i (s i + t) - w i (s i))
    have hEval (u : ℝ≥0) : Measurable (fun w : C ↦ w i u) :=
      (measurable_pi_apply u).comp (measurable_pi_apply i)
    exact (hEval (s i + t)).sub (hEval (s i))
  have hind : IndepFun I (fun ω ↦ (past N s ω, future N s ω)) P :=
    hInd.comp measurable_id (hp.prodMk hf)
  have hiLaw : HasLaw I (P.map I) P := hasLaw_map hI.aemeasurable
  have hPF : HasLaw (fun ω ↦ (past N s ω, future N s ω))
      ((P.map (past N s)).prod (driversLaw P N)) P :=
    hasLaw_poisson_paths_at_deterministic_cuts r hN hm hi s
  have hl := hind.hasLaw_prod hiLaw hPF
  have hinitPast : HasLaw (fun ω ↦ (I ω, past N s ω))
      ((P.map I).prod (P.map (past N s))) P :=
    (hInd.comp measurable_id hp).hasLaw_prod hiLaw
      (hasLaw_map (measurable_past hm s).aemeasurable)
  have hass := (measurePreserving_prodAssoc (P.map I) (P.map (past N s)) (driversLaw P N)).symm
    MeasurableEquiv.prodAssoc
  have h : HasLaw (fun ω ↦ ((I ω, past N s ω), future N s ω))
      (((P.map I).prod (P.map (past N s))).prod (driversLaw P N)) P := hass.hasLaw.comp hl
  rw [← hinitPast.map_eq] at h
  exact h

lemma measure_inter_future_at_rectangleWithInitial {ι Ω E : Type*}
    [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Ω → E} {N : ι → ℝ≥0 → Ω → ℕ} {r : ι → ℝ≥0}
    (hI : Measurable I) (hInd : IndepFun I (fun ω i t ↦ N i t ω) P)
    (hN : ∀ i, IsPoissonProcess (N i) (r i) P) (hm : ∀ i t, Measurable (N i t))
    (hi : iIndepFun (fun i ω t ↦ N i t ω) P) {s : ι → ℝ≥0}
    {B : Set Ω} (hB : MeasurableSet[rectanglePastWithInitial I N s] B)
    {A : Set (ι → ℝ≥0 → ℕ)} (hA : MeasurableSet A) :
    P (B ∩ future N s ⁻¹' A) = P B * driversLaw P N A := by
  obtain ⟨U, hU, hu⟩ := MeasurableSpace.measurableSet_comap.mp hB
  have h := (hasLaw_initial_past_future_at_rectangle hI hInd hN hm hi s).measure_eq
    (p := fun x ↦ x ∈ U ×ˢ A) (hU.prod hA)
  change P ((fun ω ↦ (I ω, past N s ω)) ⁻¹' U ∩ future N s ⁻¹' A) =
    ((P.map fun ω ↦ (I ω, past N s ω)).prod (driversLaw P N)) (U ×ˢ A) at h
  rw [Measure.prod_prod, Measure.map_apply (hI.prodMk (measurable_past hm s)) hU, hu] at h
  exact h

-- The joint future Poisson law with independent initial data. Allow the rectangular stopping line
-- and each stopped-past event to use a measurable initial random variable independent of all
-- Poisson drivers. The joint shifted future law still factors on every such event and is the
-- product of the original laws.
--
-- Source: derived here by adjoining the independent initial data to the past of each rectangle.
theorem future_aemeasurable_and_factor_at_stopping_line_with_initial {ι Ω E : Type*}
    [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Ω → E} {N : ι → ℝ≥0 → Ω → ℕ} {r : ι → ℝ≥0}
    (hI : Measurable I) (hInd : IndepFun I (fun ω i t ↦ N i t ω) P)
    (hN : ∀ i, IsPoissonProcess (N i) (r i) P) (hm : ∀ i t, Measurable (N i t))
    (hi : iIndepFun (fun i ω t ↦ N i t ω) P)
    (hR : ∀ᵐ ω ∂P, ∀ i, IsRightContinuous (fun t ↦ N i t ω))
    (τ : Ω → ι → ℝ≥0)
    (hτ : ∀ u, MeasurableSet[rectanglePastWithInitial I N u] {ω | τ ω ≤ u})
    {B : Set Ω} (hB : MeasurableSet B)
    (hBτ : ∀ u, MeasurableSet[rectanglePastWithInitial I N u] (B ∩ {ω | τ ω ≤ u})) :
    AEMeasurable (fun ω ↦ future N (τ ω) ω) P ∧
      ∀ A, MeasurableSet A →
        P (B ∩ (fun ω ↦ future N (τ ω) ω) ⁻¹' A) = P B * driversLaw P N A :=
  future_aemeasurable_and_factor_at_stopping_line_core hm hR (rectanglePastWithInitial_mono I N)
    (rectanglePastWithInitial_le hI hm) (driversLaw P N)
    (fun _ _ hU _ hA ↦ measure_inter_future_at_rectangleWithInitial hI hInd hN hm hi hU hA)
    τ hτ hB hBτ

-- Close the history σ-algebra under replacing an event by an ambient almost-sure equal event.
@[instance_reducible, nolint docBlame]
def historyUpToNull {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (m : MeasurableSpace Ω) :
    MeasurableSpace Ω where
  MeasurableSet' B := ∃ A : Set Ω, MeasurableSet[m] A ∧ A =ᵐ[P] B
  measurableSet_empty := ⟨∅, @MeasurableSet.empty Ω m, Eventually.of_forall fun _ ↦ Iff.rfl⟩
  measurableSet_compl B h := by
    obtain ⟨A, hA, he⟩ := h
    exact ⟨Aᶜ, hA.compl, he.compl⟩
  measurableSet_iUnion f hf := by
    choose A hA he using hf
    refine ⟨⋃ n, A n, MeasurableSet.iUnion hA, ?_⟩
    filter_upwards [ae_all_iff.mpr he] with ω hω
    simp only [mem_iUnion]
    exact exists_congr fun n ↦ hω n

lemma historyUpToNull_mono {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    {m n : MeasurableSpace Ω} (h : m ≤ n) :
    @historyUpToNull Ω mΩ P m ≤ @historyUpToNull Ω mΩ P n := by
  intro B hB
  obtain ⟨A, hA, he⟩ := hB
  exact ⟨A, h _ hA, he⟩

lemma measurable_upperIndex (n : ℕ) : Measurable (IsPoissonProcess.upperIndex n) := by
  apply measurable_of_Iic
  intro j
  have h : IsPoissonProcess.upperIndex n ⁻¹' Iic j = Iic (IsPoissonProcess.gridTime n j) :=
    Set.ext fun t ↦ IsPoissonProcess.upperIndex_le_iff n j t
  rw [h]
  exact measurableSet_Iic

/-- **Poisson future factorization with almost-sure rectangular observations.** Let $(N_i)_i$
be finitely many independent Poisson count paths on a probability space with measure $P$.
Their evaluations are measurable and their paths are almost surely right-continuous. Let $I$
be a measurable initial input independent of the entire array, let $\tau$ be a measurable
vector of finite nonnegative times, and let $B$ be ambient measurable. For every deterministic
nonnegative vector $u$, assume $B\cap\{\tau\leq u\}$ agrees $P$-almost surely with an event
measurable from $I$ and the counts $N_i(v)$ for $0\leq v\leq u_i$. Write
$V_i(t)=N_i(\tau_i+t)-N_i(\tau_i)$ for $t\geq 0$, using truncated count subtraction. Then
$V$ is almost everywhere measurable, and $P(B\cap\{V\in A\})=P(B)\nu(A)$ for each event
$A$ in the array's evaluation sigma-algebra, where $\nu$ is the product of the original
individual count-path laws.

Source: derived here by taking measurable representatives in each countable rounding slice. -/
theorem future_aemeasurable_and_factor_at_ae_stopping_line {ι Ω E : Type*}
    [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Ω → E} {N : ι → ℝ≥0 → Ω → ℕ} {r : ι → ℝ≥0}
    (hI : Measurable I) (hInd : IndepFun I (fun ω i t ↦ N i t ω) P)
    (hN : ∀ i, IsPoissonProcess (N i) (r i) P) (hm : ∀ i t, Measurable (N i t))
    (hi : iIndepFun (fun i ω t ↦ N i t ω) P)
    (hR : ∀ᵐ ω ∂P, ∀ i, IsRightContinuous (fun t ↦ N i t ω))
    {τ : Ω → ι → ℝ≥0} (hτ : Measurable τ) {B : Set Ω} (hB : MeasurableSet B)
    (hBτ : ∀ u, MeasurableSet[historyUpToNull P (rectanglePastWithInitial I N u)]
      (B ∩ {ω | τ ω ≤ u})) :
    AEMeasurable (fun ω ↦ future N (τ ω) ω) P ∧
      ∀ A, MeasurableSet A →
        P (B ∩ (fun ω ↦ future N (τ ω) ω) ⁻¹' A) = P B * driversLaw P N A := by
  let cut (n : ℕ) (ω : Ω) := roundVector n (τ ω)
  have hmcut (n : ℕ) : Measurable (cut n) := Measurable.of_eval fun i ↦
    (measurable_upperIndex n).comp ((measurable_pi_apply i).comp hτ)
  have hcut (n : ℕ) (j : ι → ℕ) : MeasurableSet {ω | cut n ω = j} :=
    hmcut n (measurableSet_singleton j)
  have hM : Monotone (fun u ↦ historyUpToNull P (rectanglePastWithInitial I N u)) :=
    fun _ _ h ↦ historyUpToNull_mono P (rectanglePastWithInitial_mono I N h)
  refine future_and_factor_of_cut_approx_core hm hR τ cut gridVector hcut hB (driversLaw P N)
    (fun n A hA ↦ ?_) ?_
  · refine measure_select_countable_factor (cut n) (fun j ↦ future N (gridVector n j))
      (hcut n) (fun j ↦ measurable_future hm (gridVector n j)) hB (fun j U hU ↦ ?_) hA
    have h := measurableSet_rounded_slice hM hBτ n j
    obtain ⟨D, hD, he⟩ := h
    change D =ᵐ[P] (B ∩ {ω | cut n ω = j}) at he
    have hF := measure_inter_future_at_rectangleWithInitial hI hInd hN hm hi hD hU
    have he' := measure_congr (he.inter (s' := future N (gridVector n j) ⁻¹' U) .rfl)
    rw [he', measure_congr he] at hF
    exact hF
  · exact Eventually.of_forall fun ω i ↦
      ⟨IsPoissonProcess.tendsto_gridTime_upperIndex (τ ω i),
        Eventually.of_forall fun n ↦ (roundVector_le_iff n (τ ω) (cut n ω)).mp le_rfl i⟩

end ProbabilityTheory.PoissonStoppingLine
