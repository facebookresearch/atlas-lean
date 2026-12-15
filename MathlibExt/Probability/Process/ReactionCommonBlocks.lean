/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionSplitCellLaw
public import MathlibExt.Probability.Process.ReactionLocalDecoder
public import MathlibExt.Probability.Process.PoissonCellDrivers
public import MathlibExt.Probability.Process.CountableChoiceLaw
public import MathlibExt.Probability.Process.ChronologicalIndependence
public import MathlibExt.Probability.Process.IndependentArrayNoise

/-! # Common driver blocks sampled alongside one fixed split path -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory PoissonStoppingLine

-- The observed split state and driver history at a physical time.
abbrev SplitHistory (d R : ℕ) (T : ℝ≥0) :=
  (Fin (d + d) → ℤ) × (Iic T → ReactionReadings (Fin 3 × Fin R) (d + d))

-- The retained history of the observed split coupling.
noncomputable def splitHistoryAt {Ω : Type*} {d R : ℕ}
    (N : Fin 3 × Fin R → ℝ≥0 → Ω → ℕ) (I : Ω → Fin d → ℤ) (X Z : Ω → ReactionPath d)
    (r r' : Fin R → (Fin d → ℝ) → ℝ≥0) (T : ℝ≥0) : Ω → SplitHistory d R T :=
  observedReactionHistory N (fun ω ↦ jointState (I ω) (I ω))
    (fun ω t ↦ jointState (X ω t) (Z ω t)) (jointSplitRate r r') T

lemma measurable_splitHistoryAt {Ω : Type*} [MeasurableSpace Ω] {d R : ℕ}
    {N : Fin 3 × Fin R → ℝ≥0 → Ω → ℕ} (hN : ∀ i t, Measurable (N i t))
    {I : Ω → Fin d → ℤ} (hI : Measurable I) {X Z : Ω → ReactionPath d}
    (hX : Measurable X) (hZ : Measurable Z) {r r' : Fin R → (Fin d → ℝ) → ℝ≥0}
    (hr : ∀ i, Measurable (r i)) (hr' : ∀ i, Measurable (r' i)) (T : ℝ≥0) :
    Measurable (splitHistoryAt N I X Z r r' T) :=
  measurable_observedReactionHistory hN (measurable_jointState hI hI)
    (X := fun ω t ↦ jointState (X ω t) (Z ω t))
    (measurable_jointReactionEval hX hZ) (measurable_jointSplitRate hr hr') T

-- The two integer component states at an observed instant.
noncomputable def stateIndex {d R : ℕ} {s T : ℝ≥0} (hs : s ≤ T)
    (H : SplitHistory d R T) : (Fin d → ℤ) × (Fin d → ℤ) :=
  let x := (H.2 ⟨s, hs⟩).1
  (readIntegerState d (jointLeft x), readIntegerState d (jointRight x))

private lemma measurable_stateIndex {d R : ℕ} {s T : ℝ≥0} (hs : s ≤ T) :
    Measurable (stateIndex (d := d) (R := R) hs) := by
  have h : Measurable (fun H : SplitHistory d R T ↦ (H.2 ⟨s, hs⟩).1) :=
    measurable_fst.comp ((measurable_pi_apply _).comp measurable_snd)
  have h₁ : Measurable (jointLeft (d := d) (E := ℝ)) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (Fin.castAdd d j)
  have h₂ : Measurable (jointRight (d := d) (E := ℝ)) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (Fin.natAdd d j)
  exact ((measurable_readIntegerState d).comp (h₁.comp h)).prodMk
    ((measurable_readIntegerState d).comp (h₂.comp h))

-- Splice a driver block at the frozen rates of a pair of integer states.
noncomputable def spliceAtState {d R : ℕ} (r r' : Fin R → (Fin d → ℝ) → ℝ≥0)
    (Δ : ℝ≥0) (j : (Fin d → ℤ) × (Fin d → ℤ)) :=
  commonCellDrivers (fun k ↦ r k (integerVector d j.1)) (fun k ↦ r' k (integerVector d j.2)) Δ

private lemma measurable_spliceAtState {d R : ℕ} (r r' : Fin R → (Fin d → ℝ) → ℝ≥0)
    (Δ : ℝ≥0) : Measurable (Function.uncurry (spliceAtState r r' Δ)) := by
  exact measurable_select_countable Prod.fst (fun j p ↦ spliceAtState r r' Δ j p.2)
    (fun j ↦ measurable_fst (measurableSet_singleton j))
    (fun j ↦ (measurable_commonCellDrivers _ _ _).comp measurable_snd)

-- Construct a common driver block entirely from the observed cell and the padding paths.
noncomputable def commonBlockOfHistory {d R : ℕ} (r r' : Fin R → (Fin d → ℝ) → ℝ≥0)
    {s T : ℝ≥0} (hs : s ≤ T)
    (data : SplitHistory d R T × (Fin 3 × Fin R → ℝ≥0 → ℕ)) : Fin R → ℝ≥0 → ℕ :=
  spliceAtState r r' (T - s) (stateIndex hs data.1) (paddedReactionDrivers hs data)

private lemma measurable_commonBlockOfHistory {d R : ℕ} (r r' : Fin R → (Fin d → ℝ) → ℝ≥0)
    {s T : ℝ≥0} (hs : s ≤ T) : Measurable (commonBlockOfHistory r r' hs) := by
  let Data := SplitHistory d R T × (Fin 3 × Fin R → ℝ≥0 → ℕ)
  have hJ : Measurable (fun p : Data ↦ stateIndex (d := d) (R := R) hs p.1) :=
    (measurable_stateIndex (d := d) (R := R) hs).comp measurable_fst
  have hV : Measurable (paddedReactionDrivers (d := d + d) (ι := Fin 3 × Fin R) hs) :=
    measurable_paddedReactionDrivers hs
  have hf : Measurable (fun p : Data ↦
      (stateIndex (d := d) (R := R) hs p.1, paddedReactionDrivers hs p)) := hJ.prodMk hV
  have h := (measurable_spliceAtState r r' (T - s)).comp hf
  change Measurable (Function.uncurry (spliceAtState r r' (T - s)) ∘
    fun p : Data ↦ (stateIndex (d := d) (R := R) hs p.1, paddedReactionDrivers hs p))
  exact h

-- The common local drivers obtained from a fixed split path and one independent padding sample
-- per cell. The first sample stays the same as the partition varies.
noncomputable def commonBlocksAlongSplit {Ω : Type*} {d R : ℕ}
    (N : Fin 3 × Fin R → ℝ≥0 → Ω → ℕ) (I : Ω → Fin d → ℤ) (X Z : Ω → ReactionPath d)
    (r r' : Fin R → (Fin d → ℝ) → ℝ≥0) (s : ℕ → ℝ≥0) (hs : IsPartition s)
    (m : ℕ) (w : Ω × (ℕ → Ω)) : Fin R → ℝ≥0 → ℕ :=
  commonBlockOfHistory (d := d) (R := R) r r' (s := s m) (T := s (m + 1))
    (hs.2.1.monotone (Nat.le_succ m))
    (splitHistoryAt N I X Z r r' (s (m + 1)) w.1, fun i t ↦ N i t (w.2 m))

private lemma hasLaw_spliceAtState {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d R : ℕ} {N : Fin 3 × Fin R → ℝ≥0 → Ω → ℕ}
    (hN : IsUnitPoissonFamily P N) (hn : ∀ i t, Measurable (N i t))
    (r r' : Fin R → (Fin d → ℝ) → ℝ≥0) (Δ : ℝ≥0) (j : (Fin d → ℤ) × (Fin d → ℤ)) :
    HasLaw (spliceAtState r r' Δ j) (Measure.pi fun k ↦ P.map fun ω t ↦ N (0, k) t ω)
      (driversLaw P N) := by
  have h := hasLaw_commonCellDrivers hN.1 hn hN.2.2
    (fun k ↦ r k (integerVector d j.1)) (fun k ↦ r' k (integerVector d j.2)) Δ
  let V (ω : Ω) (i : Fin 3 × Fin R) (t : ℝ≥0) := N i t ω
  have hV : Measurable V := Measurable.of_eval fun i ↦ Measurable.of_eval (hn i)
  have hVLaw : HasLaw V (driversLaw P N) P :=
    hN.2.2.hasLaw_pi (fun i ↦ hasLaw_map (Measurable.of_eval (hn i)).aemeasurable)
  have hm : Measurable (spliceAtState r r' Δ j) := measurable_commonCellDrivers _ _ _
  refine ⟨hm.aemeasurable, ?_⟩
  rw [← hVLaw.map_eq, Measure.map_map hm hV]
  exact h.map_eq

end ProbabilityTheory.ReactionTimeChange

namespace WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory.ReactionTimeChange
open ProbabilityTheory PoissonStoppingLine

-- The entire sequence of common blocks has the original local input law. On a product space, keep
-- one split path and provide one independent auxiliary sample per cell. The resulting common
-- driver blocks are independent of the initial state and each other.
--
-- Source: derived here from chronological freshness and law-preserving splicing at observed
-- states.
theorem IsSplitCoupling.hasLaw_commonBlocksAlongSplit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d R : ℕ} {I : Ω → Fin d → ℤ}
    {ζ : Fin R → Fin d → ℤ} {r r' : Fin R → (Fin d → ℝ) → ℝ≥0} {X Z : Ω → ReactionPath d}
    {N : Fin 3 × Fin R → ℝ≥0 → Ω → ℕ} (h : IsSplitCoupling d R P I ζ r r' X Z N)
    (hn : ∀ i t, Measurable (N i t)) (hr : ∀ k, Measurable (r k)) (hr' : ∀ k, Measurable (r' k))
    {μ₀ : Measure (Fin d → ℤ)} (hI : HasLaw I μ₀ P) (s : ℕ → ℝ≥0) (hs : IsPartition s) :
    let noise := Measure.infinitePi (fun _ : ℕ ↦ P)
    let ν := Measure.pi fun k ↦ P.map fun ω t ↦ N (0, k) t ω
    HasLaw (fun w : Ω × (ℕ → Ω) ↦ (I w.1, fun m ↦ commonBlocksAlongSplit N I X Z r r' s hs m w))
      (μ₀.prod (Measure.infinitePi fun _ : ℕ ↦ ν)) (P.prod noise) := by
  intro noise ν
  let Source := Ω × (ℕ → Ω)
  let H (T : ℝ≥0) := splitHistoryAt N I X Z r r' T
  have hH (T : ℝ≥0) : Measurable (H T) := measurable_splitHistoryAt hn h.1 h.2.1 h.2.2.1 hr hr' T
  let A (m : ℕ) (w : Source) := (H (s m) w.1, fun j : Fin m ↦ w.2 j.val)
  have hA (m : ℕ) : Measurable (A m) := (hH (s m)).comp measurable_fst |>.prodMk
    (Measurable.of_eval fun j ↦ (measurable_pi_apply j.val).comp measurable_snd)
  let C := commonBlocksAlongSplit N I X Z r r' s hs
  have hf (m : ℕ) : Measurable (C m) ∧ HasLaw (C m) ν (P.prod noise) ∧
      IndepFun (A m) (C m) (P.prod noise) := by
    let hst := hs.2.1.monotone (Nat.le_succ m)
    let W := paddedSplitCell hst N I X Z r r'
    have hW := h.hasLaw_paddedSplitCell hn hr hr' hst
    let E (w : Source) : Ω × Ω := (w.1, w.2 m)
    have hE : MeasurePreserving E (P.prod noise) (P.prod P) :=
      (MeasurePreserving.id P).prod (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) m)
    have hV : HasLaw (W ∘ E) (driversLaw P N) (P.prod noise) := hW.2.1.comp hE.hasLaw
    have hInd : IndepFun (A m) (W ∘ E) (P.prod noise) :=
      hW.2.2.with_infinitePi_prefix (hH (s m)) hW.1 m
    let J (x : SplitHistory d R (s m) × (Fin m → Ω)) := stateIndex le_rfl x.1
    have hJ : Measurable J := (measurable_stateIndex le_rfl).comp measurable_fst
    let F := spliceAtState r r' (s (m + 1) - s m)
    have hmF (j : (Fin d → ℤ) × (Fin d → ℤ)) : Measurable (F j) :=
      measurable_commonCellDrivers _ _ _
    have hLaw := hInd.hasLaw_indepFun_of_countable_choice (hA m) (hW.1.comp hE.measurable)
      hV J hJ F hmF (hasLaw_spliceAtState h.2.2.2.1 hn r r' (s (m + 1) - s m))
    have hmC : Measurable (C m) := (measurable_commonBlockOfHistory r r' hst).comp
      (((hH (s (m + 1))).comp measurable_fst).prodMk (Measurable.of_eval fun i ↦
        Measurable.of_eval fun t ↦ (hn i t).comp
          ((measurable_pi_apply m).comp measurable_snd)))
    refine ⟨hmC, ?_⟩
    have he : C m = fun w ↦ F (J (A m w)) ((W ∘ E) w) := by
      funext w
      rfl
    rw [he]
    exact hLaw
  have hFresh (m : ℕ) : IndepFun (fun w : Source ↦ (I w.1, fun j : Fin m ↦ C j.val w))
      (C m) (P.prod noise) := by
    let hstep (j : Fin m) := hs.2.1.monotone (Nat.le_succ j.val)
    let hbefore (j : Fin m) := hs.2.1.monotone (Nat.succ_le_of_lt j.isLt)
    let decode (p : SplitHistory d R (s m) × (Fin m → Ω)) (j : Fin m) :=
      commonBlockOfHistory r r' (hstep j)
        (restrictReactionHistory (hbefore j) p.1, fun i t ↦ N i t (p.2 j))
    let G (p : SplitHistory d R (s m) × (Fin m → Ω)) := (jointLeft p.1.1, decode p)
    have hG : Measurable G := by
      have hLeft : Measurable (jointLeft (d := d) (E := ℤ)) :=
        Measurable.of_eval fun j ↦ measurable_pi_apply (Fin.castAdd d j)
      refine (hLeft.comp (measurable_fst.comp measurable_fst)).prodMk
        (Measurable.of_eval fun j ↦ ?_)
      have hpad : Measurable (fun p : SplitHistory d R (s m) × (Fin m → Ω) ↦
          fun i t ↦ N i t (p.2 j)) := Measurable.of_eval fun i ↦ Measurable.of_eval fun t ↦
        (hn i t).comp ((measurable_pi_apply j).comp measurable_snd)
      exact (measurable_commonBlockOfHistory r r' (hstep j)).comp
        (((measurable_restrictReactionHistory (hbefore j)).comp measurable_fst).prodMk hpad)
    have he : G ∘ A m = fun w : Source ↦ (I w.1, fun j : Fin m ↦ C j.val w) := by
      funext w
      refine Prod.ext ?_ ?_
      · change jointLeft (jointState (I w.1) (I w.1)) = I w.1
        exact jointLeft_jointState (I w.1) (I w.1)
      · rfl
    rw [← he]
    exact (hf m).2.2.comp hG measurable_id
  have hl : HasLaw (fun w : Source ↦ I w.1) μ₀ (P.prod noise) :=
    hI.comp (measurePreserving_fst (μ := P) (ν := noise)).hasLaw
  exact hasLaw_initial_and_fresh_sequence hl (fun m ↦ (hf m).1) (fun m ↦ (hf m).2.1) hFresh

end WantedExt.Biology.LocalCommonReactionPathWanted
