/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionCouplingModel
public import MathlibExt.Probability.Process.ReactionClockFutureLaw

/-! # A single time-change equation for the two split-coupled processes -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal BigOperators Topology

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory PoissonStoppingLine

-- The integer lattice embeds measurably into the real state space.
theorem integerVectorEmbedding (d : ℕ) : MeasurableEmbedding (integerVector d) := by
  refine ⟨?_, measurable_of_countable _, fun s _ ↦ ?_⟩
  · intro x y h
    exact integerVector_eq_of_dist_lt_one (by rw [h, dist_self]; exact zero_lt_one)
  · exact ((Set.to_countable s).image (integerVector d)).measurableSet

-- Recover the integer coordinates of a lattice state, with an arbitrary value off the lattice.
noncomputable def readIntegerState (d : ℕ) : (Fin d → ℝ) → Fin d → ℤ :=
  (integerVectorEmbedding d).invFun

lemma measurable_readIntegerState (d : ℕ) : Measurable (readIntegerState d) :=
  (integerVectorEmbedding d).measurable_invFun

lemma integerVector_readIntegerState {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ range (integerVector d)) : integerVector d (readIntegerState d x) = x := by
  obtain ⟨z, rfl⟩ := hx
  exact congrArg (integerVector d) ((integerVectorEmbedding d).leftInverse_invFun z)

-- The two state vectors set side by side.
abbrev jointState {d : ℕ} {E : Type*} (x z : Fin d → E) : Fin (d + d) → E :=
  Fin.addCases x z

-- Left projection of a joint reaction state.
abbrev jointLeft {d : ℕ} {E : Type*} (x : Fin (d + d) → E) : Fin d → E :=
  fun i ↦ x (Fin.castAdd d i)

-- Right projection of a joint reaction state.
abbrev jointRight {d : ℕ} {E : Type*} (x : Fin (d + d) → E) : Fin d → E :=
  fun i ↦ x (Fin.natAdd d i)

@[simp] lemma jointLeft_jointState {d : ℕ} {E : Type*} (x z : Fin d → E) :
    jointLeft (jointState x z) = x := by ext i; simp [jointLeft, jointState]

@[simp] lemma jointRight_jointState {d : ℕ} {E : Type*} (x z : Fin d → E) :
    jointRight (jointState x z) = z := by
  funext i
  exact Fin.addCases_right i

lemma measurable_jointState {α E : Type*} [MeasurableSpace α] [MeasurableSpace E] {d : ℕ}
    {x z : α → Fin d → E} (hx : Measurable x) (hz : Measurable z) :
    Measurable (fun a ↦ jointState (x a) (z a)) := by
  apply Measurable.of_eval
  intro j
  induction j using Fin.addCases with
  | left i =>
    have he : (fun a ↦ jointState (x a) (z a) (Fin.castAdd d i)) = fun a ↦ x a i :=
      funext fun _ ↦ Fin.addCases_left i
    rw [he]
    exact (measurable_pi_apply i).comp hx
  | right i =>
    have he : (fun a ↦ jointState (x a) (z a) (Fin.natAdd d i)) = fun a ↦ z a i :=
      funext fun _ ↦ Fin.addCases_right i
    rw [he]
    exact (measurable_pi_apply i).comp hz

lemma continuous_jointState {α E : Type*} [TopologicalSpace α] [TopologicalSpace E] {d : ℕ}
    {x z : α → Fin d → E} (hx : Continuous x) (hz : Continuous z) :
    Continuous (fun a ↦ jointState (x a) (z a)) := by
  apply continuous_pi
  intro j
  induction j using Fin.addCases with
  | left i =>
    have he : (fun a ↦ jointState (x a) (z a) (Fin.castAdd d i)) = fun a ↦ x a i :=
      funext fun _ ↦ Fin.addCases_left i
    rw [he]
    exact (continuous_apply i).comp hx
  | right i =>
    have he : (fun a ↦ jointState (x a) (z a) (Fin.natAdd d i)) = fun a ↦ z a i :=
      funext fun _ ↦ Fin.addCases_right i
    rw [he]
    exact (continuous_apply i).comp hz

-- The rate of a split driver applied to the joint state vector.
abbrev jointSplitRate {d R : ℕ} (r r' : Fin R → (Fin d → ℝ) → ℝ≥0)
    (i : Fin 3 × Fin R) (x : Fin (d + d) → ℝ) : ℝ≥0 :=
  splitRate d R r r' i.1 i.2 (jointLeft x) (jointRight x)

-- The common jump changes both components; a residual jump changes only its own component.
def jointSplitJump {d R : ℕ} (ζ : Fin R → Fin d → ℤ) (i : Fin 3 × Fin R) : Fin (d + d) → ℤ :=
  jointState (if i.1 = 2 then 0 else ζ i.2) (if i.1 = 1 then 0 else ζ i.2)

lemma measurable_jointSplitRate {d R : ℕ} {r r' : Fin R → (Fin d → ℝ) → ℝ≥0}
    (hr : ∀ k, Measurable (r k)) (hr' : ∀ k, Measurable (r' k)) (i : Fin 3 × Fin R) :
    Measurable (jointSplitRate r r' i) := by
  have h₁ : Measurable (fun x ↦ r i.2 (jointLeft x)) :=
    (hr i.2).comp (Measurable.of_eval fun j ↦ measurable_pi_apply (Fin.castAdd d j))
  have h₂ : Measurable (fun x ↦ r' i.2 (jointRight x)) :=
    (hr' i.2).comp (Measurable.of_eval fun j ↦ measurable_pi_apply (Fin.natAdd d j))
  unfold jointSplitRate splitRate
  split
  · exact h₁.min h₂
  · split
    · exact h₁.sub (h₁.min h₂)
    · exact h₂.sub (h₁.min h₂)

lemma jointSplitRate_le_add {d R : ℕ} (r r' : Fin R → (Fin d → ℝ) → ℝ≥0)
    (i : Fin 3 × Fin R) (x : Fin (d + d) → ℝ) :
    jointSplitRate r r' i x ≤ r i.2 (jointLeft x) + r' i.2 (jointRight x) := by
  unfold jointSplitRate splitRate
  split
  · exact (min_le_left _ _).trans (le_add_of_nonneg_right zero_le)
  · split
    · exact tsub_le_self.trans (le_add_of_nonneg_right zero_le)
    · exact tsub_le_self.trans (le_add_of_nonneg_left zero_le)

lemma measurable_jointReactionEval {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X Z : Ω → ReactionPath d} (hx : Measurable X) (hz : Measurable Z) :
    Measurable (fun p : Ω × ℝ≥0 ↦ jointState (X p.1 p.2) (Z p.1 p.2)) := by
  have h₁ : Measurable (fun p : Ω × ℝ≥0 ↦ X p.1 p.2) :=
    measurable_reactionPath_eval_time.comp ((hx.comp measurable_fst).prodMk measurable_snd)
  have h₂ : Measurable (fun p : Ω × ℝ≥0 ↦ Z p.1 p.2) :=
    measurable_reactionPath_eval_time.comp ((hz.comp measurable_fst).prodMk measurable_snd)
  exact measurable_jointState h₁ h₂

end ProbabilityTheory.ReactionTimeChange

namespace WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory.ReactionTimeChange

open ProbabilityTheory PoissonStoppingLine

-- Joint time-change form for the split model. View the two particle states as one vector. The
-- common and residual split equations then form one integer reaction equation, with finite
-- integrated rates on each compact interval and right-continuous state paths.
--
-- Source: derived here by collecting the three kinds of jumps into one vector equation.
theorem IsSplitCoupling.ae_jointTimeChange {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d R : ℕ} {I : Ω → Fin d → ℤ} {ζ : Fin R → Fin d → ℤ}
    {r r' : Fin R → (Fin d → ℝ) → ℝ≥0} {X Z : Ω → ReactionPath d}
    {N : Fin 3 × Fin R → ℝ≥0 → Ω → ℕ} (h : IsSplitCoupling d R P I ζ r r' X Z N)
    (hr : ∀ k, Measurable (r k)) (hr' : ∀ k, Measurable (r' k)) :
    ∀ᵐ ω ∂P,
      let W (t : ℝ≥0) := jointState (X ω t) (Z ω t)
      IsRightContinuous W ∧
      (∀ T : ℝ≥0, ∀ i, IntegrableOn (fun t : ℝ ↦ (jointSplitRate r r' i (W t.toNNReal) : ℝ))
        (Icc 0 (T : ℝ))) ∧
      ∀ t, W t = integerVector (d + d) (jointState (I ω) (I ω)) +
        ∑ i, N i (intensityClock (jointSplitRate r r' i ∘ W) 0 t) ω •
          integerVector (d + d) (jointSplitJump ζ i) := by
  rcases h with ⟨_, hX, hZ, _, _, hIX, hIZ, hEq⟩
  filter_upwards [hIX, hIZ, hEq] with ω hIX hIZ hEq
  let W (t : ℝ≥0) := jointState (X ω t) (Z ω t)
  have hW : IsRightContinuous W :=
    ((X ω).cadlag.isRightContinuous.continuous_comp₂ (Z ω).cadlag.isRightContinuous)
      (continuous_jointState continuous_fst continuous_snd)
  refine ⟨hW, fun T i ↦ ?_, fun t ↦ ?_⟩
  · have hb := (hIX T i.2).add (hIZ T i.2)
    have hm : Measurable (fun t : ℝ ↦ (jointSplitRate r r' i (W t.toNNReal) : ℝ)) :=
      NNReal.continuous_coe.measurable.comp ((measurable_jointSplitRate hr hr' i).comp
        ((measurable_jointReactionEval hX hZ).comp
          (measurable_const.prodMk measurable_real_toNNReal)))
    apply Integrable.mono_nonneg hb hm.aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)
    refine Eventually.of_forall fun t ↦ ?_
    have hh := jointSplitRate_le_add r r' i (W t.toNNReal)
    have hh' := NNReal.coe_le_coe.mpr hh
    simpa only [W, jointLeft_jointState, jointRight_jointState, NNReal.coe_add, Pi.add_apply]
      using hh'
  · let A (i : Fin 3 × Fin R) := N i (intensityClock (jointSplitRate r r' i ∘ W) 0 t) ω
    have hA (i : Fin 3 × Fin R) : A i = N i (intensityClock
        (fun v ↦ splitRate d R r r' i.1 i.2 (X ω v) (Z ω v)) 0 t) ω := by
      simp only [A, W, Function.comp_def, jointSplitRate, jointLeft_jointState,
        jointRight_jointState]
    have hl (j : Fin d) :
        ((∑ i, A i • integerVector (d + d) (jointSplitJump ζ i)) : Fin (d + d) → ℝ)
          (Fin.castAdd d j) = ∑ k, ((A (0, k) + A (1, k) : ℕ) : ℝ) * ζ k j := by
      rw [Finset.sum_apply, Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro k _
      rw [Fin.sum_univ_three]
      norm_num [integerVector, jointSplitJump, jointState, Pi.smul_apply, nsmul_eq_mul, add_mul]
    have hq (j : Fin d) :
        ((∑ i, A i • integerVector (d + d) (jointSplitJump ζ i)) : Fin (d + d) → ℝ)
          (Fin.natAdd d j) = ∑ k, ((A (0, k) + A (2, k) : ℕ) : ℝ) * ζ k j := by
      rw [Finset.sum_apply, Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro k _
      rw [Fin.sum_univ_three]
      simp only [integerVector, jointSplitJump, jointState, Pi.smul_apply, nsmul_eq_mul,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.addCases_right]
      norm_num [add_mul]
    change W t = integerVector (d + d) (jointState (I ω) (I ω)) +
      ∑ i, A i • integerVector (d + d) (jointSplitJump ζ i)
    ext j
    induction j using Fin.addCases with
    | left j =>
      rw [Pi.add_apply, hl]
      simpa only [W, jointState, Fin.addCases_left, integerVector, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, hA] using (hEq t j).1
    | right j =>
      rw [Pi.add_apply, hq]
      simpa only [W, jointState, Fin.addCases_right, integerVector, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, hA] using (hEq t j).2

-- Fresh split drivers at a physical partition point. The shifted common and residual counting
-- paths have the original joint law, independent of the initial state and observed state and
-- clock history.
--
-- Source: derived here from the joint time-change form and rectangular clock restart.
theorem IsSplitCoupling.hasLaw_restart {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d R : ℕ} {I : Ω → Fin d → ℤ} {ζ : Fin R → Fin d → ℤ}
    {r r' : Fin R → (Fin d → ℝ) → ℝ≥0} {X Z : Ω → ReactionPath d}
    {N : Fin 3 × Fin R → ℝ≥0 → Ω → ℕ} (h : IsSplitCoupling d R P I ζ r r' X Z N)
    (hn : ∀ i t, Measurable (N i t)) (hr : ∀ k, Measurable (r k)) (hr' : ∀ k, Measurable (r' k))
    (T : ℝ≥0) :
    let W (ω : Ω) (t : ℝ≥0) := jointState (X ω t) (Z ω t)
    let H := observedReactionHistory N (fun ω ↦ jointState (I ω) (I ω)) W (jointSplitRate r r') T
    let V (ω : Ω) := future N (fun i ↦ intensityClock (jointSplitRate r r' i ∘ W ω) 0 T) ω
    HasLaw V (driversLaw P N) P ∧ IndepFun H V P := by
  have he := h.ae_jointTimeChange hr hr'
  rcases h with ⟨hI, hX, hZ, ⟨hN, hR, hi⟩, hInd, _, _, _⟩
  intro W H V
  let I' (ω : Ω) := jointState (I ω) (I ω)
  have hmI : Measurable I' := measurable_jointState hI hI
  have hInd' : IndepFun I' (fun ω i t ↦ N i t ω) P :=
    hInd.comp (measurable_jointState measurable_id measurable_id) measurable_id
  have hRight : ∀ᵐ ω ∂P, ∀ i, IsRightContinuous (fun t ↦ N i t ω) :=
    ae_all_iff.mpr fun i ↦ (hR i).mono fun _ hh ↦ hh.isRightContinuous
  exact hasLaw_future_at_reaction_clocks hN hn hi hRight hmI hInd'
    (X := W) (measurable_jointReactionEval hX hZ)
    (jointSplitRate r r') (measurable_jointSplitRate hr hr') (jointSplitJump ζ) T (he.mono
      fun _ hω ↦ ⟨hω.1, hω.2.1 T, fun t _ ↦ hω.2.2 t⟩)

end WantedExt.Biology.LocalCommonReactionPathWanted
