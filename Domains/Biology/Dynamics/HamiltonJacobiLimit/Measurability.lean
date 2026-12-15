/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Cadlag
public import Domains.Biology.Dynamics.StochasticCRNRegeneration
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Measurability of the path-distance events

Draft. The path at a fixed time is a measurable function of the initial population and the
steps; the uniform distance of the interpolated exponents to a fixed continuous function at a
fixed time is a function of the path, hence almost everywhere measurable; by right continuity
the supremum over times is a countable supremum; and by separability of the time changes the
infimum in `pathEDist` is a countable infimum.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Biology.Dynamics.StochasticCRNRegeneration
open MathlibExt.Probability.Process
open scoped ENNReal NNReal

namespace Measurability

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

/-- **The path at a fixed time is a measurable function of the steps.** -/
theorem measurable_path (q : S → ℝ) (x : S) (s : ℝ) :
    Measurable fun η : ℕ → (S → S) × ℝ => JumpHold.path q x η s := by
  classical
  apply measurable_to_countable'
  intro y
  have hT : ∀ n, MeasurableSet {η : ℕ → (S → S) × ℝ | s < JumpHold.jumpTime q x η n} :=
    fun n => measurableSet_lt measurable_const (measurable_jumpTime q x n)
  have hst : ∀ n, MeasurableSet {η : ℕ → (S → S) × ℝ | JumpHold.stateAt q n x s η = y} := by
    intro n
    have h := (JumpHold.measurable_stateAt (q := q) n x).comp
      (measurable_const.prodMk measurable_id : Measurable fun η : ℕ → (S → S) × ℝ => (s, η))
    exact h (measurableSet_singleton y)
  have heq : (fun η => JumpHold.path q x η s) ⁻¹' {y} =
      (⋃ n, ({η | s < JumpHold.jumpTime q x η n} ∩
          ⋂ m ∈ Finset.range n, {η | ¬ s < JumpHold.jumpTime q x η m}) ∩
        {η | JumpHold.stateAt q n x s η = y}) ∪
      ({η | ∀ n, ¬ s < JumpHold.jumpTime q x η n} ∩ {_η | x = y}) := by
    ext η
    simp only [mem_preimage, mem_singleton_iff, JumpHold.path, mem_union, mem_iUnion,
      mem_inter_iff, mem_ofPred_eq, mem_iInter, Finset.mem_range]
    by_cases h : ∃ n, s < JumpHold.jumpTime q x η n
    · simp only [h, ↓reduceDIte]
      constructor
      · intro hy
        left
        refine ⟨Nat.find h, ⟨Nat.find_spec h, fun m hm => Nat.find_min h hm⟩, hy⟩
      · rintro (⟨n, ⟨hn, hmin⟩, hy⟩ | ⟨hno, -⟩)
        · have : Nat.find h = n := (Nat.find_eq_iff h).2 ⟨hn, fun m hm => hmin m hm⟩
          rw [this]; exact hy
        · exact absurd h (by push Not; exact fun n => not_lt.mp (hno n))
    · simp only [h, ↓reduceDIte]
      push Not at h
      constructor
      · intro hy; right; exact ⟨fun n => not_lt.mpr (h n), hy⟩
      · rintro (⟨n, ⟨hn, -⟩, -⟩ | ⟨-, hy⟩)
        · exact absurd hn (not_lt.mpr (h n))
        · exact hy
  rw [heq]
  refine MeasurableSet.union (MeasurableSet.iUnion fun n => ?_) ?_
  · refine ((hT n).inter ?_).inter (hst n)
    exact MeasurableSet.biInter (Finset.range n).countable_toSet fun m _ => (hT m).compl
  · have hset : {η : ℕ → (S → S) × ℝ | ∀ n, ¬ s < JumpHold.jumpTime q x η n} =
        ⋂ n, {η | s < JumpHold.jumpTime q x η n}ᶜ := by
      ext η; simp
    rw [hset]
    refine (MeasurableSet.iInter fun n => (hT n).compl).inter ?_
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy]

theorem measurable_path_prod (q : S → ℝ) (s : ℝ) :
    Measurable fun p : S × (ℕ → (S → S) × ℝ) => JumpHold.path q p.1 p.2 s :=
  measurable_from_prod_countable_right fun x => measurable_path q x s

/-- **The supremum of a right-continuous function on `[0, T]` is a countable supremum.** -/
theorem iSup_eq_biSup_of_rightContinuous {T : ℝ} (hT : 0 ≤ T) (f : Icc (0 : ℝ) T → ℝ≥0∞)
    (hf : ∀ a, ContinuousWithinAt f (Ioi a) a) :
    ⨆ t, f t = ⨆ t ∈ (range fun q : ℚ => projIcc 0 T hT q) ∪ {⟨T, hT, le_rfl⟩}, f t := by
  set D : Set (Icc (0 : ℝ) T) := (range fun q : ℚ => projIcc 0 T hT q) ∪ {⟨T, hT, le_rfl⟩}
  refine le_antisymm (iSup_le fun t => ?_) (iSup₂_le fun t _ => le_iSup f t)
  set c := ⨆ t ∈ D, f t
  rcases eq_or_lt_of_le t.2.2 with htT | htT
  · have : t = ⟨T, hT, le_rfl⟩ := Subtype.ext htT
    rw [this]
    exact le_iSup₂ (f := fun t (_ : t ∈ D) => f t) _ (Or.inr rfl)
  · have hcl : t ∈ closure (D ∩ Ioi t) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right (t : ℝ) hε) htT)
      have hqT : (q : ℝ) ∈ Icc 0 T :=
        ⟨t.2.1.trans hq1.le, (hq2.trans_le (min_le_right _ _)).le⟩
      refine ⟨projIcc 0 T hT q, ⟨Or.inl ⟨q, rfl⟩, ?_⟩, ?_⟩
      · change t < projIcc 0 T hT q
        rw [← Subtype.coe_lt_coe, projIcc_of_mem hT hqT]
        exact hq1
      · rw [Subtype.dist_eq, projIcc_of_mem hT hqT, Real.dist_eq, abs_sub_comm,
          abs_of_pos (sub_pos.mpr hq1)]
        linarith [hq2.trans_le (min_le_left _ _)]
    have h1 := (hf t).mono (inter_subset_right (s := D)) |>.mem_closure_image hcl
    have h2 : f '' (D ∩ Ioi t) ⊆ Iic c := by
      rintro _ ⟨s, ⟨hsD, -⟩, rfl⟩
      exact le_iSup₂ (f := fun t (_ : t ∈ D) => f t) s hsD
    exact closure_minimal h2 isClosed_Iic h1

/-- **The infimum over time changes in `pathEDist` is a countable infimum**, over a countable
family of time changes that does not depend on the paths. -/
theorem exists_countable_timeChanges (T : ℝ) :
    ∃ Dφ : Set (Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T), Dφ.Countable ∧
      ∀ (f : Icc (0 : ℝ) T → C(Trait, ℝ)) (β : C(Icc (0 : ℝ) T, C(Trait, ℝ))),
        pathEDist T f β = ⨅ φ ∈ Dφ,
          max (⨆ t, edist (φ t) t) (⨆ t, edist (f t) (β (φ t))) := by
  let ι : (Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T) → C(Icc (0 : ℝ) T, ℝ) := fun φ =>
    ⟨fun t => (φ t : ℝ), continuous_subtype_val.comp φ.continuous⟩
  have hinj : Function.Injective ι := by
    intro φ ψ h
    ext t
    exact congrArg (fun g : C(Icc (0 : ℝ) T, ℝ) => g t) h
  obtain ⟨c, hcs, hcc, hdense⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (range ι)).exists_countable_dense_subset
  refine ⟨ι ⁻¹' c, hcc.preimage_of_injOn hinj.injOn, fun f β => ?_⟩
  unfold pathEDist
  refine le_antisymm (le_iInf₂ fun φ _ => iInf_le _ φ) (le_iInf fun φ => ?_)
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨η, hη, hβη⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous β.continuous) δ hδ
  obtain ⟨g, hgc, hdist⟩ := Metric.mem_closure_iff.1 (hdense ⟨φ, rfl⟩) (min η δ)
    (lt_min hη hδ)
  obtain ⟨φ', rfl⟩ := hcs hgc
  have hpt : ∀ t, dist (φ t : ℝ) (φ' t) < min η δ := fun t =>
    lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := ι φ) (g := ι φ') t) hdist
  refine (iInf₂_le φ' hgc).trans ?_
  rw [← max_add_add_right]
  refine max_le_max ?_ ?_
  · refine iSup_le fun t => ?_
    have h1 : edist (φ' t) t ≤ edist (φ' t) (φ t) + edist (φ t) t := edist_triangle _ _ _
    have h2 : edist (φ' t) (φ t) ≤ δ := by
      rw [edist_dist, Subtype.dist_eq, dist_comm]
      rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
      exact ((hpt t).trans_le (min_le_right _ _)).le
    calc edist (φ' t) t ≤ edist (φ' t) (φ t) + edist (φ t) t := h1
      _ ≤ δ + ⨆ t, edist (φ t) t := add_le_add h2 (le_iSup (fun t => edist (φ t) t) t)
      _ = (⨆ t, edist (φ t) t) + δ := add_comm _ _
  · refine iSup_le fun t => ?_
    have h1 : edist (f t) (β (φ' t)) ≤ edist (f t) (β (φ t)) + edist (β (φ t)) (β (φ' t)) :=
      edist_triangle _ _ _
    have h2 : edist (β (φ t)) (β (φ' t)) ≤ δ := by
      rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
      refine (hβη ?_).le
      rw [Subtype.dist_eq]
      exact (hpt t).trans_le (min_le_left _ _)
    calc edist (f t) (β (φ' t)) ≤ edist (f t) (β (φ t)) + edist (β (φ t)) (β (φ' t)) := h1
      _ ≤ (⨆ t, edist (f t) (β (φ t))) + δ :=
        add_le_add (le_iSup (fun t => edist (f t) (β (φ t))) t) h2

section Model

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The uniform distance at a fixed time to a fixed function is almost everywhere measurable. -/
theorem aemeasurable_edist_at (m : ℕ → ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ)
    (n₀ : (k : ℕ) → Ω → Population (m k)) (ξ : (k : ℕ) → Ω → Noise (m k))
    (B : ℕ → Ω → ℝ → C(Trait, ℝ)) (hn₀ : ∀ k, Measurable (n₀ k))
    (hnoise : ∀ k, HasLaw (ξ k) (JumpHold.inputMeasure
      (jumpKernel (k + 2) (m k) b d p G)) P)
    (hinterpolation : ∀ k ω t x, B k ω t x = interpolate (m k)
      (fun i => exponent (k + 2)
        (populationPath (k + 2) (m k) b d p G (n₀ k ω) (ξ k ω)
          (t * Real.log (k + 2)) i)) x)
    (k : ℕ) (t : ℝ) (g0 : C(Trait, ℝ)) :
    AEMeasurable (fun ω => edist (B k ω t) g0) P := by
  have hpath : AEMeasurable (fun ω => JumpHold.path
      (EventJumpHold.holdRate (eventRate (k + 2) (m k) b d p G)) (n₀ k ω) (ξ k ω)
      (t * Real.log (k + 2))) P :=
    (measurable_path_prod _ _).comp_aemeasurable
      ((hn₀ k).aemeasurable.prodMk (hnoise k).aemeasurable)
  let Ψ : Population (m k) → ℝ≥0∞ := fun n =>
    ⨆ x, edist (interpolate (m k) (fun i => exponent (k + 2) (n i)) x) (g0 x)
  have heq : (fun ω => edist (B k ω t) g0) = Ψ ∘ (fun ω => JumpHold.path
      (EventJumpHold.holdRate (eventRate (k + 2) (m k) b d p G)) (n₀ k ω) (ξ k ω)
      (t * Real.log (k + 2))) := by
    funext ω
    rw [ContinuousMap.edist_eq_iSup]
    simp only [Function.comp_apply, Ψ]
    congr 1
    funext x
    rw [hinterpolation]
    rfl
  rw [heq]
  exact (measurable_of_countable Ψ).comp_aemeasurable hpath

/-- The supremum over `[0, T]` of the uniform distance to a continuous path is almost everywhere
measurable. -/
theorem aemeasurable_sup (m : ℕ → ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ)
    (n₀ : (k : ℕ) → Ω → Population (m k)) (ξ : (k : ℕ) → Ω → Noise (m k))
    (B : ℕ → Ω → ℝ → C(Trait, ℝ)) (hn₀ : ∀ k, Measurable (n₀ k))
    (hnoise : ∀ k, HasLaw (ξ k) (JumpHold.inputMeasure
      (jumpKernel (k + 2) (m k) b d p G)) P)
    (hinterpolation : ∀ k ω t x, B k ω t x = interpolate (m k)
      (fun i => exponent (k + 2)
        (populationPath (k + 2) (m k) b d p G (n₀ k ω) (ξ k ω)
          (t * Real.log (k + 2)) i)) x)
    {T : ℝ} (hT : 0 ≤ T) (h : C(Icc (0 : ℝ) T, C(Trait, ℝ))) (k : ℕ) :
    AEMeasurable (fun ω => ⨆ t : Icc (0 : ℝ) T, edist (B k ω t) (h t)) P := by
  set D : Set (Icc (0 : ℝ) T) := (range fun q : ℚ => projIcc 0 T hT q) ∪ {⟨T, hT, le_rfl⟩}
  have hD : D.Countable := (countable_range _).union (countable_singleton _)
  have := hD.to_subtype
  have hcad := CadlagPath.ae_isCadlag_interpolated P m b d p G n₀ ξ B hnoise hinterpolation T k
  have hmeas : AEMeasurable (fun ω => ⨆ t : D, edist (B k ω t) (h t)) P :=
    AEMeasurable.iSup fun t => aemeasurable_edist_at m b d p G n₀ ξ B hn₀ hnoise
      hinterpolation k t (h t)
  refine hmeas.congr ?_
  filter_upwards [hcad] with ω hω
  symm
  rw [iSup_eq_biSup_of_rightContinuous hT _ (fun a =>
    (hω.isRightContinuous a).edist h.continuous.continuousWithinAt), iSup_subtype']

/-- **The path-distance events are null measurable.** -/
theorem nullMeasurableSet_pathEDist (m : ℕ → ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ)
    (n₀ : (k : ℕ) → Ω → Population (m k)) (ξ : (k : ℕ) → Ω → Noise (m k))
    (B : ℕ → Ω → ℝ → C(Trait, ℝ)) (hn₀ : ∀ k, Measurable (n₀ k))
    (hnoise : ∀ k, HasLaw (ξ k) (JumpHold.inputMeasure
      (jumpKernel (k + 2) (m k) b d p G)) P)
    (hinterpolation : ∀ k ω t x, B k ω t x = interpolate (m k)
      (fun i => exponent (k + 2)
        (populationPath (k + 2) (m k) b d p G (n₀ k ω) (ξ k ω)
          (t * Real.log (k + 2)) i)) x)
    {T : ℝ} (hT : 0 ≤ T) (β : C(Icc (0 : ℝ) T, C(Trait, ℝ))) (k : ℕ) (ε : ℝ≥0∞) :
    NullMeasurableSet {ω | ε ≤ pathEDist T (fun t => B k ω t) β} P := by
  obtain ⟨Dφ, hDc, hDeq⟩ := exists_countable_timeChanges T
  have := hDc.to_subtype
  have hX : AEMeasurable (fun ω => pathEDist T (fun t => B k ω t) β) P := by
    have heq : (fun ω => pathEDist T (fun t => B k ω t) β) = fun ω => ⨅ φ : Dφ,
        max (⨆ t, edist (φ.1 t) t) (⨆ t : Icc (0 : ℝ) T, edist (B k ω t) (β (φ.1 t))) := by
      funext ω
      rw [hDeq, iInf_subtype']
    rw [heq]
    exact AEMeasurable.iInf fun φ => aemeasurable_const.max
      (aemeasurable_sup m b d p G n₀ ξ B hn₀ hnoise hinterpolation hT
        (β.comp ⟨φ.1, φ.1.continuous⟩) k)
  exact hX.nullMeasurable measurableSet_Ici

end Model

end Measurability

end WantedExt.Biology.HamiltonJacobiLimitWanted
