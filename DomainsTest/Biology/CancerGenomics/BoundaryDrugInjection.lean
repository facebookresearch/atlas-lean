/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BoundaryDrugInjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Tests for the boundary drug injection model.

* Values of the four reaction terms at all-one rate constants (`rates₁`), including cases above
  the carrying capacity and with immune kill, where the terms are negative; `rates₁` is positive
  and the zero constants are not.
* `Real.smoothTransition` is a Heaviside-type switch of width `1`; the zero function is not.
* The immune comparison function starts at `0` and stays below its limit `2` at `t = 1`.
* On the open unit ball `Ω₁` of `ℝ¹`, `model₀` (unit diffusivities and rates, no immune source,
  zero initial data, switch level `1/2`) satisfies `Model.Hypotheses 1 1 1 1`, and the same model
  with zero diffusivities does not.
* The zero state is a weak solution, globally, for the zero injection rate
  (`isWeakSolution_state₀`); this joint witness is degenerate (zero data, zero source). A state
  with `N ≡ 1` is not, since its initial value is not `N₀ = 0`.
* Input bounds, input decay, Hölder diffusivities and Lipschitz consumption: positive cases for
  constant data, negative cases for a negative source, a constant injection rate, a diffusivity
  with a jump in time and a consumption rate with a jump in `N`.
* Admissible rates, the cost, the mass constraints, an optimal rate (the zero rate, when the
  switch level is `0`, so the zero state is also a solution for the rate `1`) and a non-optimal
  one, and the linearized system (zero solution, and a nonzero initial value rejected).
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.BoundaryDrugInjection

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl
  (surfaceMeasure cylMeasure lateralMeasure IsH1 IsTrace IsTimeTest IsL2H1 IsL2H1Trace IsContL2)
open Domains.Biology.CancerGenomics.BoundaryDrugInjection

local notation "Ω₁" => Metric.ball (0 : E 1) 1

/-! ### Rate constants and reaction terms -/

/-- All rate constants equal to `1`. -/
def rates₁ : Rates := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩

theorem rates₁_isPositive : rates₁.IsPositive := by
  constructor <;> simp [rates₁]

theorem not_isPositive_zero : ¬ (⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ : Rates).IsPositive :=
  fun h => lt_irrefl _ h.a₁_pos

theorem normalRate_half : normalRate rates₁ 1 (1 / 2) 0 0 = 1 / 4 := by
  norm_num [normalRate, rates₁]

theorem normalRate_two : normalRate rates₁ 1 2 0 0 = -2 := by
  norm_num [normalRate, rates₁]

theorem tumourRate_half : tumourRate rates₁ 1 0 (1 / 2) 0 0 = 1 / 4 := by
  norm_num [tumourRate, rates₁]

theorem tumourRate_half_immune : tumourRate rates₁ 1 0 (1 / 2) 1 0 = -1 / 4 := by
  norm_num [tumourRate, rates₁]

theorem immuneRate_source : immuneRate rates₁ 1 1 0 0 0 = 1 := by
  norm_num [immuneRate, rates₁]

theorem immuneRate_one : immuneRate rates₁ 1 0 1 1 0 = -3 / 2 := by
  norm_num [immuneRate, rates₁]

theorem drugRate_two_three : drugRate 2 3 = -6 := by
  norm_num [drugRate]

theorem drugRate_two_zero : drugRate 2 0 = 0 := drugRate_zero 2

/-! ### The switch and the immune comparison function -/

theorem isHeavisideLike_smoothTransition : IsHeavisideLike 1 Real.smoothTransition :=
  ⟨one_pos, Real.smoothTransition.contDiff, Real.smoothTransition.monotone,
    fun _ hs => Real.smoothTransition.zero_of_nonpos hs,
    fun _ hs => Real.smoothTransition.one_of_one_le hs⟩

theorem not_isHeavisideLike_zero : ¬ IsHeavisideLike 1 (fun _ => 0) := fun h => by
  have := h.eq_one 1 le_rfl
  norm_num at this

theorem immuneFloor_two_one_zero : immuneFloor 2 1 0 = 0 := immuneFloor_zero 2 1

theorem immuneFloor_two_one_one : immuneFloor 2 1 1 = 2 * (1 - Real.exp (-1)) := by
  norm_num [immuneFloor]

theorem immuneFloor_two_one_one_lt : immuneFloor 2 1 1 < 2 := by
  rw [immuneFloor_two_one_one]
  have := Real.exp_pos (-1)
  linarith

/-! ### Measures on the unit ball of `ℝ¹` -/

theorem volume_ball_pos : 0 < volume Ω₁ := Metric.measure_ball_pos volume 0 one_pos

theorem restrict_ball_ne_zero : volume.restrict Ω₁ ≠ 0 := by
  rw [Ne, Measure.restrict_eq_zero]
  exact volume_ball_pos.ne'

theorem cylMeasure_ne_zero {τ : ℝ} (hτ : 0 < τ) : cylMeasure τ Ω₁ ≠ 0 := by
  rw [cylMeasure, Ne, Measure.restrict_eq_zero, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo]
  exact mul_ne_zero (by simpa using hτ) volume_ball_pos.ne'

theorem one_le_surfaceMeasure_ball : 1 ≤ surfaceMeasure Ω₁ univ := by
  have hfr : (frontier Ω₁).Nonempty := by
    rw [frontier_ball (0 : E 1) one_ne_zero]
    exact NormedSpace.sphere_nonempty.2 zero_le_one
  have h1 := Measure.one_le_hausdorffMeasure_zero_of_nonempty hfr
  simpa [surfaceMeasure] using h1

theorem frontier_ball_subset :
    frontier Ω₁ ⊆ {EuclideanSpace.single 0 1, -EuclideanSpace.single 0 1} := by
  rw [frontier_ball (0 : E 1) one_ne_zero]
  intro x hx
  have hx1 : ‖x‖ = 1 := by simpa using hx
  have hn : ‖x‖ = |x 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have h0 : |x 0| = 1 := by rw [← hn]; exact hx1
  rcases (abs_eq zero_le_one).1 h0 with h | h
  · left
    exact PiLp.ext fun i => by fin_cases i; simp [h]
  · right
    exact PiLp.ext fun i => by fin_cases i; simp [h]

theorem surfaceMeasure_ball_univ_lt_top : surfaceMeasure Ω₁ univ < ⊤ := by
  have h2 : μH[0] (frontier Ω₁) ≤ 2 := by
    calc μH[0] (frontier Ω₁)
        ≤ μH[0] ({EuclideanSpace.single 0 1} ∪ {-EuclideanSpace.single 0 1} : Set (E 1)) :=
          measure_mono fun x hx => by
            rcases frontier_ball_subset hx with h | h
            · exact Or.inl h
            · exact Or.inr h
      _ ≤ μH[0] {EuclideanSpace.single 0 1} + μH[0] {-EuclideanSpace.single 0 1} :=
          measure_union_le _ _
      _ = 2 := by simp [one_add_one_eq_two]
  simp only [surfaceMeasure, smul_apply, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, smul_eq_mul, Nat.cast_one, sub_self]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt h2 (by norm_num))

instance isFiniteMeasure_surfaceMeasure_ball : IsFiniteMeasure (surfaceMeasure Ω₁) :=
  ⟨surfaceMeasure_ball_univ_lt_top⟩

theorem lateralMeasure_pos {τ a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ τ) :
    0 < lateralMeasure τ Ω₁ (Ioo a b ×ˢ univ) := by
  rw [lateralMeasure, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.2 (Ioo_subset_Ioo ha hb), Real.volume_Ioo]
  exact ENNReal.mul_pos (by simpa using hab)
    (lt_of_lt_of_le one_pos one_le_surfaceMeasure_ball).ne'

theorem lateralMeasure_ne_zero {τ : ℝ} (hτ : 0 < τ) : lateralMeasure τ Ω₁ ≠ 0 := fun h => by
  have := lateralMeasure_pos le_rfl hτ le_rfl
  rw [h] at this
  simp at this

/-! ### The model on the unit ball -/

/-- Unit diffusivities, growth and consumption rates, no immune source, zero initial data, the
switch `Real.smoothTransition` of width `1` and the level `a₀ = 1/2`. -/
noncomputable def model₀ : Model 1 where
  Ω := Ω₁
  rates := rates₁
  d := fun _ _ _ _ => 1
  r := fun _ _ _ _ => 1
  k₂ := fun _ _ _ => 1
  s := fun _ _ => 0
  H := Real.smoothTransition
  δ := 1
  a₀ := 1 / 2
  init := fun _ _ => 0

theorem model₀_hypotheses : model₀.Hypotheses 1 1 1 1 := by
  refine ⟨MathlibExt.Analysis.PDE.NeumannCylinder.isSmoothBoundedDomain_ball, rates₁_isPositive,
    isHeavisideLike_smoothTransition, by norm_num [model₀, rates₁], fun _ => measurable_const,
    fun _ _ _ => contDiffOn_const, fun _ _ _ => ⟨1, fun _ _ _ _ _ _ => by simp [model₀]⟩,
    ⟨one_pos, fun _ _ _ _ _ _ _ => le_rfl⟩, fun _ => measurable_const,
    fun _ _ _ => ⟨0, fun _ _ _ _ _ _ _ _ => by simp [model₀]⟩,
    ⟨one_pos, fun _ _ _ _ _ _ _ => ⟨le_rfl, le_rfl⟩⟩, fun _ => memLp_top_const 0,
    fun _ => ae_of_all _ fun _ => le_rfl, measurable_const,
    ⟨one_pos, fun _ => ⟨1, fun _ _ _ _ _ _ => ⟨le_rfl, le_rfl⟩⟩⟩⟩

/-- `model₀` with zero diffusivities. -/
noncomputable def modelDiffZero : Model 1 := { model₀ with d := fun _ _ _ _ => 0 }

theorem not_hypotheses_modelDiffZero (δ₀ r₀ R₀ k₀ : ℝ) :
    ¬ modelDiffZero.Hypotheses δ₀ r₀ R₀ k₀ := by
  intro h
  have h0 := h.d_ge.2 0 0 le_rfl 0 (Metric.mem_ball_self one_pos) 0 le_rfl
  have h1 := h.d_ge.1
  simp only [modelDiffZero] at h0
  linarith

theorem reaction_normal : model₀.reaction 0 0 ![1 / 2, 0, 0, 0] 0 = 1 / 4 := by
  norm_num [Model.reaction, model₀, normalRate, rates₁]

theorem reaction_tumour : model₀.reaction 0 0 ![0, 1, 1, 0] 1 = -1 := by
  norm_num [Model.reaction, model₀, tumourRate, rates₁]

theorem reaction_drug : model₀.reaction 0 0 ![0, 0, 0, 1] 3 = -1 := by
  norm_num [Model.reaction, model₀, drugRate]

/-! ### States and the generic function classes -/

/-- The zero state. -/
def state₀ (n : ℕ) : State n where
  N := fun _ _ => 0
  T := fun _ _ => 0
  I := fun _ _ => 0
  U := fun _ _ => 0
  DN := fun _ _ _ => 0
  DT := fun _ _ _ => 0
  DI := fun _ _ _ => 0
  DU := fun _ _ _ => 0
  NΓ := fun _ _ => 0

/-- The zero state with `N ≡ 1`. -/
def state₁ : State 1 := { state₀ 1 with N := fun _ _ => 1 }

/-- The zero state with `N(t, x) = t`. -/
def stateGrowing : State 1 := { state₀ 1 with N := fun t _ => t }

theorem densities_state₀ {n : ℕ} (t : ℝ) (x : E n) : (state₀ n).densities t x = 0 := by
  ext j
  fin_cases j <;> rfl

theorem densities_state₁ : state₁.densities 0 0 0 = 1 := rfl

theorem boundedBy_state₀ {n : ℕ} (Ω : Set (E n)) : (state₀ n).BoundedBy Ω 0 :=
  fun t _ => ae_of_all _ fun x j => by simp [densities_state₀]

theorem not_boundedBy_stateGrowing (C : ℝ) : ¬ stateGrowing.BoundedBy Ω₁ C := by
  intro h
  have : (ae (volume.restrict Ω₁)).NeBot := ae_neBot.2 restrict_ball_ne_zero
  obtain ⟨x, hx⟩ := (h (|C| + 1) (by positivity)).exists
  have h0 : |C| + 1 ≤ C := hx 0
  linarith [le_abs_self C]

theorem isWeakPartialDerivOn_zero {n : ℕ} (Ω : Set (E n)) (i : Fin n) :
    IsWeakPartialDerivOn Ω i (fun _ => 0) (fun _ => 0) := by
  intro φ _
  simp

theorem isH1_zero {n : ℕ} (Ω : Set (E n)) : IsH1 Ω (fun _ => 0) (fun _ _ => 0) :=
  ⟨MemLp.zero', fun i => ⟨MemLp.zero', isWeakPartialDerivOn_zero Ω i⟩⟩

theorem isTrace_zero {n : ℕ} (Ω : Set (E n)) :
    IsTrace Ω (fun _ => 0) (fun _ _ => 0) (fun _ => 0) := by
  refine ⟨MemLp.zero', fun _ _ => 0, fun _ => ⟨contDiff_const, HasCompactSupport.zero⟩, ?_,
    fun i => ?_, ?_⟩
  · simp
  · have h : partialDeriv i (fun _ : E n => (0 : ℝ)) = fun _ => 0 :=
      funext fun x => by simp [partialDeriv]
    simp [h]
  · simp

theorem isL2H1_zero {n : ℕ} (τ : ℝ) (Ω : Set (E n)) :
    IsL2H1 τ Ω (fun _ _ => 0) (fun _ _ _ => 0) :=
  ⟨MemLp.zero', fun _ => MemLp.zero', ae_of_all _ fun _ i => isWeakPartialDerivOn_zero Ω i⟩

theorem isL2H1Trace_zero {n : ℕ} (τ : ℝ) (Ω : Set (E n)) :
    IsL2H1Trace τ Ω (fun _ _ => 0) (fun _ _ _ => 0) (fun _ _ => 0) :=
  ⟨isL2H1_zero τ Ω, MemLp.zero', ae_of_all _ fun _ => isTrace_zero Ω⟩

theorem isContL2_zero {n : ℕ} (τ : ℝ) (Ω : Set (E n)) : IsContL2 τ Ω (fun _ _ => 0) :=
  ⟨fun _ _ => MemLp.zero', fun _ _ => by simpa using tendsto_const_nhds⟩

theorem isWeakEquation_zero {n : ℕ} (τ : ℝ) (Ω : Set (E n)) (a : ℝ → E n → ℝ) :
    IsWeakEquation τ Ω a (fun _ _ => 0) (fun _ _ _ => 0) (fun _ => 0) (fun _ _ => 0)
      (fun _ _ => 0) := by
  refine ⟨isL2H1_zero τ Ω, isContL2_zero τ Ω, Filter.EventuallyEq.rfl, ?_⟩
  intro θ _ ζ Dζ ζΓ _ _
  simp

theorem isWeakEquation_of_eq_zero {n : ℕ} {τ : ℝ} {Ω : Set (E n)} {a Z : ℝ → E n → ℝ}
    {DZ : Fin n → ℝ → E n → ℝ} {Z₀ : E n → ℝ} {F g : ℝ → E n → ℝ} (hZ : Z = fun _ _ => 0)
    (hDZ : DZ = fun _ _ _ => 0) (hZ₀ : Z₀ = fun _ => 0) (hF : F = fun _ _ => 0)
    (hg : g = fun _ _ => 0) : IsWeakEquation τ Ω a Z DZ Z₀ F g := by
  subst hZ hDZ hZ₀ hF hg
  exact isWeakEquation_zero τ Ω a

theorem not_isWeakEquation_one (τ : ℝ) :
    ¬ IsWeakEquation τ Ω₁ (fun _ _ => 1) (fun _ _ => 1) (fun _ _ _ => 0) (fun _ => 0)
      (fun _ _ => 0) (fun _ _ => 0) := by
  intro h
  have : (ae (volume.restrict Ω₁)).NeBot := ae_neBot.2 restrict_ball_ne_zero
  obtain ⟨x, hx⟩ := h.2.2.1.exists
  norm_num at hx

/-! ### Weak solutions -/

theorem reaction_zero {n : ℕ} (M : Model n) (hs : M.s = fun _ _ => 0) (t : ℝ) (x : E n) :
    M.reaction t x 0 = 0 := by
  ext j
  fin_cases j <;> simp [Model.reaction, normalRate, tumourRate, immuneRate, drugRate, hs]

theorem isWeakSolution_state₀ {n : ℕ} (M : Model n) (hs : M.s = fun _ _ => 0)
    (hinit : M.init = fun _ _ => 0) (v : ℝ → E n → ℝ) (hflux : ∀ t x, v t x * M.H (0 - M.a₀) = 0)
    (τ : ℝ) : M.IsWeakSolution v τ (state₀ n) := by
  have hF : ∀ j, (fun t x => M.reaction t x ((state₀ n).densities t x) j) = fun _ _ => 0 :=
    fun j => funext fun t => funext fun x => by
      simp only [densities_state₀, reaction_zero M hs, Pi.zero_apply]
  refine ⟨fun t _ => ae_of_all _ fun x j => by simp [densities_state₀],
    ⟨0, fun t _ => ae_of_all _ fun x j => by simp [densities_state₀]⟩, isL2H1Trace_zero τ M.Ω,
    isWeakEquation_of_eq_zero rfl rfl (by rw [hinit]) (hF 0) rfl,
    isWeakEquation_of_eq_zero rfl rfl (by rw [hinit]) (hF 1) rfl,
    isWeakEquation_of_eq_zero rfl rfl (by rw [hinit]) (hF 2) rfl,
    isWeakEquation_of_eq_zero rfl rfl (by rw [hinit]) (hF 3)
      (funext fun t => funext fun x => hflux t x)⟩

theorem isGlobalWeakSolution_state₀ :
    model₀.IsGlobalWeakSolution (fun _ _ => 0) (state₀ 1) :=
  fun τ _ => isWeakSolution_state₀ model₀ rfl rfl _ (fun _ _ => zero_mul _) τ

theorem not_isWeakSolution_state₁ (τ : ℝ) :
    ¬ model₀.IsWeakSolution (fun _ _ => 0) τ state₁ := by
  intro h
  have h0 : ∀ᵐ x ∂volume.restrict Ω₁, (1 : ℝ) = 0 := h.2.2.2.1.2.2.1
  have : (ae (volume.restrict Ω₁)).NeBot := ae_neBot.2 restrict_ball_ne_zero
  obtain ⟨x, hx⟩ := h0.exists
  norm_num at hx

theorem not_isGlobalWeakSolution_state₁ :
    ¬ model₀.IsGlobalWeakSolution (fun _ _ => 0) state₁ :=
  fun h => not_isWeakSolution_state₁ 1 (h 1 one_pos)

/-! ### Inputs and coefficients -/

theorem inputBound_zero (τ : ℝ) : model₀.InputBound (fun _ _ => 0) τ 0 := by
  have h0 : Function.uncurry (fun _ _ => (0 : ℝ) : ℝ → E 1 → ℝ) = 0 := rfl
  have hs : Function.uncurry model₀.s = 0 := rfl
  refine ⟨aestronglyMeasurable_const, aestronglyMeasurable_const, ae_of_all _ fun _ => le_rfl,
    ae_of_all _ fun _ => le_rfl, ?_⟩
  rw [h0, hs]
  simp

/-- `model₀` with the immune source `s ≡ -1`. -/
noncomputable def modelNegSource : Model 1 := { model₀ with s := fun _ _ => -1 }

theorem not_inputBound_modelNegSource {τ A : ℝ} (hτ : 0 < τ) :
    ¬ modelNegSource.InputBound (fun _ _ => 0) τ A := by
  intro h
  have : (ae (cylMeasure τ modelNegSource.Ω)).NeBot := ae_neBot.2 (cylMeasure_ne_zero hτ)
  obtain ⟨z, hz⟩ := h.2.2.2.1.exists
  norm_num [modelNegSource] at hz

theorem inputVanishes_zero : model₀.InputVanishes (fun _ _ => 0) :=
  fun ε hε => ⟨0, fun _ => ae_of_all _ fun _ _ => by simp [hε.le]⟩

theorem not_inputVanishes_one : ¬ model₀.InputVanishes (fun _ _ => 1) := by
  intro h
  obtain ⟨t₁, ht⟩ := h (1 / 2) (by norm_num)
  set a := max t₁ 0 with ha
  have hpos := lateralMeasure_pos (τ := a + 1) (le_max_right t₁ 0) (lt_add_one a) le_rfl
  have hae := ht (a + 1)
  rw [ae_iff] at hae
  have hsub : Ioo a (a + 1) ×ˢ (univ : Set (E 1)) ⊆
      {z : ℝ × E 1 | ¬(t₁ ≤ z.1 → |(fun _ _ => (1 : ℝ) : ℝ → E 1 → ℝ) z.1 z.2| ≤ 1 / 2)} := by
    rintro ⟨t, x⟩ ⟨ht', -⟩
    change ¬(t₁ ≤ t → |(1 : ℝ)| ≤ 1 / 2)
    intro himp
    have := himp (le_trans (le_max_left t₁ 0) ht'.1.le)
    norm_num at this
  have hle := measure_mono (μ := lateralMeasure (a + 1) model₀.Ω) hsub
  rw [hae] at hle
  exact absurd (lt_of_lt_of_le hpos hle) (lt_irrefl 0)

theorem diffusivityHolder_model₀ : model₀.DiffusivityHolder :=
  fun _ _ _ => ⟨0, 1, one_pos, HolderWith.const.holderOnWith _⟩

/-- `model₀` with diffusivities `1` before time `1/2` and `2` afterwards. -/
noncomputable def modelJump : Model 1 :=
  { model₀ with d := fun _ t _ _ => if t < 1 / 2 then 1 else 2 }

theorem not_diffusivityHolder_modelJump : ¬ modelJump.DiffusivityHolder := by
  intro h
  obtain ⟨C, r, hr, hH⟩ := h 0 0 1
  have hr' : (0 : ℝ) < r := hr
  have ht : Tendsto (fun ε : ℝ => (C : ℝ) * ε ^ (r : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun ε : ℝ => ε ^ (r : ℝ)) 0 :=
      Real.continuousAt_rpow_const 0 r (Or.inr hr'.le)
    have h2 := (h1.tendsto.const_mul (C : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [Real.zero_rpow hr'.ne'] using h2
  obtain ⟨ε, hε1, hε2⟩ := ((ht.eventually (gt_mem_nhds one_pos)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  have hp : ((1 / 2 - ε, (0 : E 1)) : ℝ × E 1) ∈ Icc 0 1 ×ˢ modelJump.Ω :=
    ⟨⟨by linarith [hε2.2], by linarith [hε2.1]⟩, Metric.mem_ball_self one_pos⟩
  have hq : ((1 / 2, (0 : E 1)) : ℝ × E 1) ∈ Icc 0 1 ×ˢ modelJump.Ω :=
    ⟨⟨by norm_num, by norm_num⟩, Metric.mem_ball_self one_pos⟩
  have hd := hH.dist_le hp hq
  have hdist : dist ((1 / 2 - ε, (0 : E 1)) : ℝ × E 1) (1 / 2, 0) = ε := by
    rw [Prod.dist_eq, Real.dist_eq, dist_self]
    have : |1 / 2 - ε - 1 / 2| = ε := by
      rw [show 1 / 2 - ε - 1 / 2 = -ε by ring, abs_neg, abs_of_pos hε2.1]
    rw [this]
    exact max_eq_left hε2.1.le
  rw [hdist] at hd
  have hlt : 1 / 2 - ε < 1 / 2 := by linarith [hε2.1]
  simp only [modelJump, hlt, ↓reduceIte, lt_irrefl, Real.dist_eq] at hd
  norm_num at hd
  linarith

theorem consumptionLipschitz_model₀ : model₀.ConsumptionLipschitz :=
  fun _ _ => ⟨0, fun _ _ _ _ _ _ _ _ => by simp [model₀]⟩

/-- `model₀` with consumption rate `1` for `N ≤ 1/2` and `2` for `N > 1/2`. -/
noncomputable def modelKJump : Model 1 :=
  { model₀ with k₂ := fun _ _ w => if w 0 ≤ 1 / 2 then 1 else 2 }

theorem not_consumptionLipschitz_modelKJump : ¬ modelKJump.ConsumptionLipschitz := by
  intro h
  obtain ⟨L, hL⟩ := h 0 1
  have hLx := hL 0 ⟨le_rfl, le_rfl⟩ 0 (Metric.mem_ball_self one_pos)
  have hL0 : (0 : ℝ) ≤ L := L.2
  set ε : ℝ := 1 / (2 * ((L : ℝ) + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := by
    rw [hε]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let w₁ : Fin 4 → ℝ := fun _ => 1 / 2
  let w₂ : Fin 4 → ℝ := fun j => if j = 0 then 1 / 2 + ε else 1 / 2
  have h1 : w₁ ∈ univ.pi fun _ => Icc (0 : ℝ) 1 := fun j _ => ⟨by norm_num, by norm_num⟩
  have h2 : w₂ ∈ univ.pi fun _ => Icc (0 : ℝ) 1 := fun j _ => by
    by_cases hj : j = 0
    · simp only [w₂, hj, ↓reduceIte]
      constructor <;> linarith
    · simp only [w₂, hj, ↓reduceIte]
      constructor <;> norm_num
  have hd := hLx.dist_le_mul w₂ h2 w₁ h1
  have hdist : dist w₂ w₁ ≤ ε := (dist_pi_le_iff hε0.le).2 fun j => by
    by_cases hj : j = 0
    · simp [w₁, w₂, hj, abs_of_pos hε0]
    · simp [w₁, w₂, hj, hε0.le]
  have hk : dist (modelKJump.k₂ 0 0 w₂) (modelKJump.k₂ 0 0 w₁) = 1 := by
    have hn : ¬ ε ≤ 0 := not_le.2 hε0
    simp [modelKJump, w₁, w₂, hn, Real.dist_eq]
    norm_num
  have hLε : (L : ℝ) * ε < 1 := by
    rw [hε, mul_one_div, div_lt_one (by positivity)]
    linarith
  have := hd.trans (mul_le_mul_of_nonneg_left hdist hL0)
  rw [hk] at this
  linarith

/-! ### The optimal control problem -/

theorem zero_mem_admissibleRates_ball : (fun _ _ => 0 : ℝ → E 1 → ℝ) ∈ admissibleRates Ω₁ 1 1 :=
  zero_mem_admissibleRates Ω₁ zero_le_one 1

theorem two_not_mem_admissibleRates : (fun _ _ => 2 : ℝ → E 1 → ℝ) ∉ admissibleRates Ω₁ 1 1 := by
  intro h
  have : (ae (lateralMeasure 1 Ω₁)).NeBot := ae_neBot.2 (lateralMeasure_ne_zero one_pos)
  obtain ⟨z, hz⟩ := h.2.exists
  norm_num at hz

theorem cost_state₀_zero : cost Ω₁ 2 1 (state₀ 1) (fun _ _ => 0) = 0 := by
  have h0 : Function.uncurry (fun _ _ => (0 : ℝ) : ℝ → E 1 → ℝ) = 0 := rfl
  simp [cost, h0, state₀]

theorem cost_state₀_one : cost Ω₁ 2 1 (state₀ 1) (fun _ _ => 1) = 2 := by
  have h1 : Function.uncurry (fun _ _ => (1 : ℝ) : ℝ → E 1 → ℝ) = fun _ => 1 := rfl
  have h2 : eLpNorm (fun _ : ℝ × E 1 => (1 : ℝ)) ⊤ (lateralMeasure 1 Ω₁) = 1 := by
    rw [eLpNorm_const _ (by simp) (lateralMeasure_ne_zero one_pos)]
    simp
  simp only [cost, h1, h2]
  simp [state₀]

theorem massConstraint_state₀ : MassConstraint Ω₁ 0 0 1 (state₀ 1) :=
  fun t _ => by simp [state₀]

theorem not_massConstraint_state₀ : ¬ MassConstraint Ω₁ 1 0 1 (state₀ 1) := by
  intro h
  have := (h 0 ⟨le_rfl, zero_le_one⟩).1
  norm_num [state₀] at this

/-- `model₀` with the switch level `a₀ = 0`. -/
noncomputable def model₂ : Model 1 := { model₀ with a₀ := 0 }

theorem isWeakSolution_model₂ : model₂.IsWeakSolution (fun _ _ => 0) 1 (state₀ 1) :=
  isWeakSolution_state₀ model₂ rfl rfl _ (fun _ _ => zero_mul _) 1

theorem massConstraint_model₂ : MassConstraint model₂.Ω model₂.a₀ 0 1 (state₀ 1) :=
  massConstraint_state₀

theorem isOptimalRate_zero : model₂.IsOptimalRate 1 1 2 0 (fun _ _ => 0) (state₀ 1) := by
  refine ⟨zero_mem_admissibleRates_ball, isWeakSolution_model₂, massConstraint_model₂, ?_⟩
  intro v Y _ hY _
  have e : model₂.Ω = Ω₁ := rfl
  rw [e, cost_state₀_zero]
  refine cost_nonneg v (by norm_num) ?_
  filter_upwards [hY.1 1 ⟨zero_le_one, le_rfl⟩] with x hx
  exact hx 1

theorem not_isOptimalRate_one : ¬ model₂.IsOptimalRate 1 1 2 0 (fun _ _ => 1) (state₀ 1) := by
  intro h
  have := h.2.2.2 (fun _ _ => 0) (state₀ 1) zero_mem_admissibleRates_ball isWeakSolution_model₂
    massConstraint_model₂
  have e : model₂.Ω = Ω₁ := rfl
  rw [e, cost_state₀_one, cost_state₀_zero] at this
  norm_num at this

theorem isLinearizedSolution_zero (u : ℝ → E 1 → ℝ) :
    model₀.IsLinearizedSolution u (fun _ _ => 0) 1 (state₀ 1) (state₀ 1) := by
  have hF : ∀ j, (fun t x => fderiv ℝ (model₀.reaction t x) ((state₀ 1).densities t x)
      ((state₀ 1).densities t x) j) = fun _ _ => 0 :=
    fun j => funext fun t => funext fun x => by
      simp only [densities_state₀, map_zero, Pi.zero_apply]
  refine ⟨isL2H1Trace_zero 1 _, isWeakEquation_of_eq_zero rfl rfl rfl (hF 0) rfl,
    isWeakEquation_of_eq_zero rfl rfl rfl (hF 1) rfl,
    isWeakEquation_of_eq_zero rfl rfl rfl (hF 2) rfl,
    isWeakEquation_of_eq_zero rfl rfl rfl (hF 3) ?_⟩
  funext t x
  simp [state₀]

theorem not_isLinearizedSolution_state₁ (u : ℝ → E 1 → ℝ) :
    ¬ model₀.IsLinearizedSolution u (fun _ _ => 0) 1 (state₀ 1) state₁ := by
  intro h
  have h0 : ∀ᵐ x ∂volume.restrict Ω₁, (1 : ℝ) = 0 := h.2.1.2.2.1
  have : (ae (volume.restrict Ω₁)).NeBot := ae_neBot.2 restrict_ball_ne_zero
  obtain ⟨x, hx⟩ := h0.exists
  norm_num at hx

end DomainsTest.Biology.CancerGenomics.BoundaryDrugInjection
