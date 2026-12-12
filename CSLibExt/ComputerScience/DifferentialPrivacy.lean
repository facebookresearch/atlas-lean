/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Privacy.Basic
import CSLibExt.Privacy.AdaptivePrivacyLoss
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Advanced composition of differential privacy

Independent composition on arbitrary measurable output spaces is reduced to finite
discretizations of each output. The finite advanced-composition theorem applies to
these discretizations, and approximation in symmetric difference extends the event
inequality to every measurable event.

C. Dwork and A. Roth, *The Algorithmic Foundations of Differential Privacy*, Foundations and
Trends in Theoretical Computer Science 9(3–4), 2014,
https://www.cis.upenn.edu/~aaroth/privacybook.html, Theorem 3.20.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal symmDiff

namespace Cslib.Crypto.Privacy

private def finiteEvents {k : ℕ} {Ω : Fin k → Type*}
    [mΩ : ∀ i, MeasurableSpace (Ω i)] : Set (Set (∀ i, Ω i)) :=
  {S | ∃ (Y : Type) (_ : Fintype Y) (mY : MeasurableSpace Y)
    (_ : @MeasurableSingletonClass Y mY) (f : ∀ i, Ω i → Y),
    (∀ i, @Measurable (Ω i) Y (mΩ i) mY (f i)) ∧
      ∃ A : Set (Fin k → Y), S = (fun z i ↦ f i (z i)) ⁻¹' A}

private theorem finiteEvents_isSetRing {k : ℕ} {Ω : Fin k → Type*}
    [∀ i, MeasurableSpace (Ω i)] : IsSetRing (finiteEvents (Ω := Ω)) where
  empty_mem := ⟨Unit, inferInstance, inferInstance, inferInstance,
    fun _ _ ↦ Unit.unit, fun _ ↦ measurable_const, ∅, by simp⟩
  union_mem := by
    rintro S T ⟨Y, hY, mY, sY, f, hf, A, rfl⟩ ⟨Z, hZ, mZ, sZ, g, hg, B, rfl⟩
    let : Fintype Y := hY
    let : MeasurableSpace Y := mY
    let : MeasurableSingletonClass Y := sY
    let : Fintype Z := hZ
    let : MeasurableSpace Z := mZ
    let : MeasurableSingletonClass Z := sZ
    refine ⟨Y × Z, inferInstance, inferInstance, inferInstance,
      fun i z ↦ (f i z, g i z), fun i ↦ (hf i).prodMk (hg i),
      {z | (fun i ↦ (z i).1) ∈ A ∨ (fun i ↦ (z i).2) ∈ B}, ?_⟩
    rfl
  sdiff_mem := by
    rintro S T ⟨Y, hY, mY, sY, f, hf, A, rfl⟩ ⟨Z, hZ, mZ, sZ, g, hg, B, rfl⟩
    let : Fintype Y := hY
    let : MeasurableSpace Y := mY
    let : MeasurableSingletonClass Y := sY
    let : Fintype Z := hZ
    let : MeasurableSpace Z := mZ
    let : MeasurableSingletonClass Z := sZ
    refine ⟨Y × Z, inferInstance, inferInstance, inferInstance,
      fun i z ↦ (f i z, g i z), fun i ↦ (hf i).prodMk (hg i),
      {z | (fun i ↦ (z i).1) ∈ A ∧ (fun i ↦ (z i).2) ∉ B}, ?_⟩
    rfl

private theorem finiteEvents_measurable {k : ℕ} {Ω : Fin k → Type*}
    [∀ i, MeasurableSpace (Ω i)] {S : Set (∀ i, Ω i)}
    (hS : S ∈ finiteEvents (Ω := Ω)) : MeasurableSet S := by
  rcases hS with ⟨Y, hY, mY, sY, f, hf, A, rfl⟩
  let : Fintype Y := hY
  let : MeasurableSpace Y := mY
  let : MeasurableSingletonClass Y := sY
  exact (Measurable.of_eval fun i ↦ (hf i).comp (measurable_pi_apply i))
    A.toFinite.measurableSet

open scoped Classical in
private theorem generateFrom_finiteEvents {k : ℕ} {Ω : Fin k → Type*}
    [mΩ : ∀ i, MeasurableSpace (Ω i)] :
    MeasurableSpace.generateFrom (finiteEvents (Ω := Ω)) = MeasurableSpace.pi := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun S hS ↦
    finiteEvents_measurable hS) ?_
  rw [MeasurableSpace.pi_eq_generateFrom_projections]
  apply MeasurableSpace.generateFrom_mono
  rintro S ⟨i, A, hA, rfl⟩
  let B : ∀ j, Set (Ω j) := fun j ↦ if hij : j = i then hij ▸ A else ∅
  have hB (j : Fin k) : MeasurableSet (B j) := by
    by_cases hij : j = i
    · subst j
      simpa [B] using hA
    · simp [B, hij]
  refine ⟨Bool, inferInstance, inferInstance, inferInstance,
    fun j z ↦ if z ∈ B j then true else false,
    fun j ↦ Measurable.ite (hB j) measurable_const measurable_const,
    {z | z i = true}, ?_⟩
  ext z
  simp [B]

private theorem finiteEvents_univ {k : ℕ} {Ω : Fin k → Type*}
    [∀ i, MeasurableSpace (Ω i)] : Set.univ ∈ finiteEvents (Ω := Ω) :=
  ⟨Unit, inferInstance, inferInstance, inferInstance,
    fun _ _ ↦ Unit.unit, fun _ ↦ measurable_const, Set.univ, by simp⟩

open scoped Classical in
private theorem finite_composition {X Y : Type*} [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {Adj : X → X → Prop} [Std.Symm Adj]
    {k : ℕ} (hk : 0 < k) {M : Fin k → X → Measure Y}
    [∀ i x, IsProbabilityMeasure (M i x)] {ε δ δ' : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hδ' : 0 < δ') (hδ'lt : δ' < 1)
    (h : ∀ i, DifferentiallyPrivate Adj (M i) ε (ENNReal.ofReal δ)) :
    DifferentiallyPrivate Adj (fun x ↦ Measure.pi fun i ↦ M i x)
      (Real.sqrt (2 * k * Real.log (1 / δ')) * ε + k * ε * (Real.exp ε - 1))
      (k * ENNReal.ofReal δ + ENNReal.ofReal δ') := by
  let : Fintype Y := Fintype.ofFinite Y
  intro x y hxy S hS
  let : Nonempty Y := ⟨((M ⟨0, hk⟩ x).toPMF.support_nonempty.choose)⟩
  let K : (n : ℕ) → CSLibExt.Privacy.DifferentialPrivacy.Hist Unit Y n → X → PMF Y :=
    fun n _ d ↦ if hn : n < k then (M ⟨n, hn⟩ d).toPMF else PMF.pure (Classical.ofNonempty)
  have hK : ∀ n z, CSLibExt.Privacy.DifferentialPrivacy.IsApproxDP
      (fun d ↦ K n z d) Adj ε δ := by
    intro n z
    refine ⟨hε, hδ, fun a b hab A ↦ ?_⟩
    by_cases hn : n < k
    · simp only [K, dite_eq_left hn]
      simpa only [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ A.toFinite.measurableSet,
        Measure.toPMF_toMeasure] using h ⟨n, hn⟩ hab A A.toFinite.measurableSet
    · simp only [K, dite_eq_right hn]
      have hExp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
        simpa only [ENNReal.ofReal_one] using
          (ENNReal.ofReal_le_ofReal (Real.one_le_exp hε))
      exact (le_mul_of_one_le_left' hExp).trans le_self_add
  let T : X → PMF (Unit × (Fin k → Y)) :=
    CSLibExt.Privacy.DifferentialPrivacy.transcript (PMF.pure Unit.unit) K k
  have hT : CSLibExt.Privacy.DifferentialPrivacy.IsApproxDP T Adj
      (ε * Real.sqrt (2 * k * Real.log (1 / δ')) + k * (ε * (Real.exp ε - 1)))
      (k * δ + δ') :=
    CSLibExt.Privacy.DifferentialPrivacy.transcript_isApproxDP_advanced_composition
    (PMF.pure Unit.unit) K Adj ε δ k δ' hK hε hδ
    (fun _ _ hxy ↦ Std.Symm.symm _ _ hxy) hδ' hδ'lt
  have hLaw (d : X) :
      ((T d).map Prod.snd).toMeasure = Measure.pi (fun i ↦ M i d) := by
    apply Measure.ext_of_singleton
    intro z
    rw [PMF.toMeasure_apply_singleton _ z (measurableSet_singleton z), PMF.map_apply,
      Measure.pi_singleton]
    rw [tsum_eq_single (Unit.unit, z)]
    · simp only [ite_true]
      rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
        ← ENNReal.ofReal_toReal (show (∏ i, (M i d) {z i}) ≠ ∞ by
          rw [← Measure.pi_singleton]
          exact measure_ne_top _ _)]
      congr 1
      rw [ENNReal.toReal_prod]
      convert (CSLibExt.Privacy.DifferentialPrivacy.transcript_toReal_factor
        (PMF.pure Unit.unit) K k d (Unit.unit, z)) using 1
      simp [ PMF.pure_apply, K, CSLibExt.Privacy.DifferentialPrivacy.histOut,
          Measure.toPMF_apply]
    · intro w hw
      have hne : z ≠ w.2 := by
        intro hz
        exact hw (Prod.ext (Subsingleton.elim _ _) hz.symm)
      simp [hne]
  have hEvent := hT.2.2 x y hxy (Prod.snd ⁻¹' S)
  rw [← PMF.toOuterMeasure_map_apply Prod.snd,
    ← PMF.toOuterMeasure_map_apply Prod.snd] at hEvent
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hS,
    ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hS, hLaw x, hLaw y] at hEvent
  simpa only [mul_comm ε, mul_assoc,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hδ) hδ'.le,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using hEvent

private theorem extend_finite_events {k : ℕ} {Ω : Fin k → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P Q : Measure (∀ i, Ω i))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {c δ : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∀ S ∈ finiteEvents (Ω := Ω), P S ≤ c * Q S + δ)
    {S : Set (∀ i, Ω i)} (hS : MeasurableSet S) : P S ≤ c * Q S + δ := by
  let : IsFiniteMeasure (c • Q) := Q.smul_finite hc
  let μ := P + c • Q
  apply ENNReal.le_of_forall_pos_le_add
  intro η hη _
  obtain ⟨A, hA, hdiff⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := μ) finiteEvents_isSetRing
    ⟨{Set.univ}, countable_singleton _, by simpa using finiteEvents_univ, by simp⟩
    generateFrom_finiteEvents.symm hS (ε := (η : ℝ≥0∞)) (by exact_mod_cast hη)
  have hPA : P S ≤ P A + P (A ∆ S) := by
    have hle : P S - P A ≤ P (A ∆ S) := by
      simpa only [symmDiff_comm] using (le_measure_symmDiff (μ := P) (s₁ := S) (s₂ := A))
    exact tsub_le_iff_left.mp hle
  have hQA : Q A ≤ Q S + Q (A ∆ S) := by
    exact tsub_le_iff_left.mp (le_measure_symmDiff (μ := Q) (s₁ := A) (s₂ := S))
  calc
    P S ≤ P A + P (A ∆ S) := hPA
    _ ≤ (c * Q A + δ) + P (A ∆ S) := add_le_add (h A hA) le_rfl
    _ ≤ (c * (Q S + Q (A ∆ S)) + δ) + P (A ∆ S) := by gcongr
    _ = c * Q S + δ + μ (A ∆ S) := by simp [μ, mul_add, add_assoc, add_comm, add_left_comm]
    _ ≤ c * Q S + δ + η := add_le_add le_rfl hdiff.le

/-- **Advanced composition.** Let the neighbouring relation `Adj` be symmetric (`Std.Symm Adj`), as
for Dwork and Roth's databases at `ℓ₁` distance at most one, and let `ε, δ ≥ 0` and `δ' > 0`. If
each of `k` mechanisms `M i : X → Measure (Ω i)` with values in probability measures is
`(ε, δ)`-differentially private, then running them independently is
`(ε', k δ + δ')`-differentially private with `ε' = √(2 k ln (1 / δ')) ε + k ε (e^ε - 1)` (Dwork
and Roth, *The Algorithmic Foundations of Differential Privacy*, 2014, Theorem 3.20; there the `k`
mechanisms may be chosen adaptively by an adversary, and independent mechanisms are a special
case). Symmetry is needed, since the source bounds the privacy loss in both directions. For a
one-sided relation the statement fails: with `k = 100`, `ε = 0.1`, `δ = 0` and `δ' = 1/2`,
mechanisms that send `x` to `δ_true` and its one-sided neighbour `y` to a law with mass `e^{-ε}` on
`true` are each `ε`-private, but the all-true event would need `1 ≤ 0.5004…`. -/
public theorem differentiallyPrivate_pi_advanced {X : Type*} {Adj : X → X → Prop}
    {k : ℕ} {Ω : Fin k → Type*}
    [∀ i, MeasurableSpace (Ω i)] {M : ∀ i, X → Measure (Ω i)}
    [∀ i x, IsProbabilityMeasure (M i x)] [Std.Symm Adj] {ε δ' : ℝ} {δ : ℝ≥0∞}
    (hε : 0 ≤ ε) (hδ' : 0 < δ') (h : ∀ i, DifferentiallyPrivate Adj (M i) ε δ) :
    DifferentiallyPrivate Adj (fun x ↦ Measure.pi fun i ↦ M i x)
      (Real.sqrt (2 * k * Real.log (1 / δ')) * ε + k * ε * (Real.exp ε - 1))
      (k * δ + ENNReal.ofReal δ')
    := by
  have hb : DifferentiallyPrivate Adj (fun x ↦ Measure.pi fun i ↦ M i x)
      (k * ε) (k * δ) := by
    simpa using differentiallyPrivate_pi h
  by_cases hk : k = 0
  · exact hb.mono (by simp [hk]) le_self_add
  by_cases hδ'lt : δ' < 1
  · by_cases hδtop : δ = ∞
    · intro x y hxy S hS
      simp [hδtop, hk]
    intro x y hxy S hS
    apply extend_finite_events (Measure.pi fun i ↦ M i x)
      (Measure.pi fun i ↦ M i y) ENNReal.ofReal_ne_top (S := S) _ hS
    rintro A ⟨Y, hY, mY, sY, f, hf, B, rfl⟩
    let : Fintype Y := hY
    let : MeasurableSpace Y := mY
    let : MeasurableSingletonClass Y := sY
    let N : Fin k → X → Measure Y := fun i d ↦ (M i d).map (f i)
    let : ∀ i d, IsProbabilityMeasure (N i d) := fun i d ↦
      inferInstanceAs (IsProbabilityMeasure ((M i d).map (f i)))
    have hN : ∀ i, DifferentiallyPrivate Adj (N i) ε (ENNReal.ofReal δ.toReal) := by
      intro i
      rw [ENNReal.ofReal_toReal hδtop]
      exact (h i).map (hf i)
    have hF := finite_composition (Nat.pos_of_ne_zero hk) hε ENNReal.toReal_nonneg
      hδ' hδ'lt hN hxy B B.toFinite.measurableSet
    rw [ENNReal.ofReal_toReal hδtop] at hF
    have hMap (d : X) : (Measure.pi fun i ↦ N i d) B =
        (Measure.pi fun i ↦ M i d) ((fun z i ↦ f i (z i)) ⁻¹' B) := by
      have hMeas : Measurable (fun z : ∀ i, Ω i ↦ fun i ↦ f i (z i)) :=
        Measurable.of_eval fun i ↦ (hf i).comp (measurable_pi_apply i)
      rw [← Measure.pi_map_pi (fun i ↦ (hf i).aemeasurable),
        Measure.map_apply hMeas B.toFinite.measurableSet]
    rwa [hMap x, hMap y] at hF
  · intro x y hxy S hS
    have hOne : (1 : ℝ≥0∞) ≤ ENNReal.ofReal δ' := by
      simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_le_ofReal (le_of_not_gt hδ'lt))
    exact (prob_le_one (μ := Measure.pi fun i ↦ M i x)).trans
      ((hOne.trans le_add_self).trans le_add_self)


end Cslib.Crypto.Privacy
