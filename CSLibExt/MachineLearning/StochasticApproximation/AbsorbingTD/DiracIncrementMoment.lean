/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.SkeletonMarginal

/-!
# First-step second moment of the path increment from a Dirac start
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates

variable (S T : Type*)

/-- First-step raw second moment of the scalar path increment from a Dirac start. -/
theorem integral_sq_increment_dirac_first_step [DecidableEq S] [Fintype S] [Fintype T]
    (C : ChainData S T) (v : S → ℝ) (i s : S)
    (hQ : ∀ a j, 0 ≤ C.Q a j) (hU : ∀ a t, 0 ≤ C.U a t)
    (hρ : ∀ t, IsProbabilityMeasure (C.rho t))
    (hμ : ∀ j, IsProbabilityMeasure (episodeLaw S T C (diracVec S j)))
    (hG : ∀ j, MemLp (fun e => pathIncrement S T v e i) 2
      (episodeLaw S T C (diracVec S j)))
    (hR : ∀ (a : S) (t : T), MemLp (fun y : ℝ => if a = i then y - v i else 0) 2
      (C.rho t)) :
    ∫ e, (pathIncrement S T v e i) ^ 2 ∂(episodeLaw S T C (diracVec S s)) =
      (∑ t, C.U s t * ∫ y, (if s = i then y - v i else 0) ^ 2 ∂(C.rho t)) +
      (∑ j, C.Q s j * ((∫ e, (pathIncrement S T v e i) ^ 2
        ∂(episodeLaw S T C (diracVec S j))) +
        2 * (if s = i then v j - v i else 0) *
          (∫ e, pathIncrement S T v e i ∂(episodeLaw S T C (diracVec S j))) +
        (if s = i then v j - v i else 0) ^ 2)) := by
  classical
  -- Universal concrete scalar equality for the increment on a skeleton.
  have hincr : ∀ (k : ℕ) (w : Fin (k + 1) → S) (t : T) (y : ℝ),
      pathIncrement S T v (((⟨k, w, t⟩ : Skel S T), y) : Episode S T) i =
        (∑ ℓ : Fin k, (if w ℓ.castSucc = i then v (w ℓ.succ) - v i else 0)) +
          (if w (Fin.last k) = i then y - v i else 0) := by
    intro k w t y
    unfold pathIncrement
    dsimp only
    congr 1
    · apply Finset.sum_congr rfl
      intro ℓ _
      by_cases hℓ : w ℓ.castSucc = i <;> simp only [hℓ, ite_true, ite_false]
    · by_cases h : w (Fin.last k) = i <;> simp only [h, ite_true, ite_false]
  -- Global measurability of G by countable skeleton sections.
  have hCount : Countable (Skel S T) := by unfold Skel; infer_instance
  have hSing : MeasurableSingletonClass (Skel S T) := ⟨fun _ => trivial⟩
  have hGmeas : Measurable (fun e : Episode S T => pathIncrement S T v e i) := by
    apply @measurable_from_prod_countable_right (Skel S T) ℝ ℝ _ _ _ hCount hSing
      (fun e => pathIncrement S T v e i)
    intro sk
    obtain ⟨k, w, t⟩ := sk
    have hsec : (fun y : ℝ => pathIncrement S T v ((⟨k, w, t⟩ : Skel S T), y) i) =
        fun y : ℝ => (∑ ℓ : Fin k, (if w ℓ.castSucc = i then v (w ℓ.succ) - v i else 0)) +
          (if w (Fin.last k) = i then y - v i else 0) :=
      funext fun y => hincr k w t y
    rw [hsec]
    by_cases h : w (Fin.last k) = i
    · simp only [h, ite_true]
      exact (measurable_const.add (measurable_id.sub_const (v i)))
    · simp only [h, ite_false]
      exact measurable_const.add measurable_const
  -- Local prepend and its measurability from the discrete skeleton map.
  let preSk : Skel S T → Skel S T :=
    fun sk => ((⟨sk.1 + 1,
      Fin.cons (α := fun _ : Fin (sk.1 + 1 + 1) => S) s sk.2.1,
      sk.2.2⟩ : Skel S T))
  have hpreSk : Measurable preSk := measurable_from_top
  let pre : Episode S T → Episode S T := fun e => (preSk e.1, e.2)
  have hpre : Measurable pre :=
    (hpreSk.comp measurable_fst).prodMk measurable_snd
  have hfirst : episodeLaw S T C (diracVec S s) =
      (∑ t, ENNReal.ofReal (C.U s t) •
        Measure.map (fun y : ℝ => ((⟨0, fun _ => s, t⟩, y) : Episode S T)) (C.rho t)) +
      ∑ j, ENNReal.ofReal (C.Q s j) •
        Measure.map pre (episodeLaw S T C (diracVec S j)) := by
    have h := episodeLaw_dirac_first_step (S := S) (T := T) C s
    simpa only [pre, preSk] using h
  -- Squared increment is integrable under each Dirac-start law.
  have hG2 : ∀ j, Integrable (fun e => (pathIncrement S T v e i) ^ 2)
      (episodeLaw S T C (diracVec S j)) := fun j => (hG j).integrable_sq
  have hG1 : ∀ j, Integrable (fun e => pathIncrement S T v e i)
      (episodeLaw S T C (diracVec S j)) := by
    intro j
    exact (hG j).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hR2 : ∀ (a : S) (t : T), Integrable (fun y : ℝ => (if a = i then y - v i else 0) ^ 2)
      (C.rho t) := fun a t => (hR a t).integrable_sq
  -- First position equals the Dirac index a.e. under μ_j.
  have hfst : ∀ j : S, ∀ᵐ e ∂(episodeLaw S T C (diracVec S j)), e.1.2.1 0 = j := by
    intro j
    have hbad : (episodeLaw S T C (diracVec S j))
        (Prod.fst ⁻¹' {sk : Skel S T | sk.2.1 0 ≠ j}) = 0 := by
      have hrw := episodeLaw_skeleton_cylinder (S := S) (T := T) C (diracVec S j)
        (fun t => hρ t) {sk : Skel S T | sk.2.1 0 ≠ j}
      rw [hrw]
      apply tsum_eq_zero_iff.mpr
      intro sk
      by_cases h : sk ∈ {sk : Skel S T | sk.2.1 0 ≠ j}
      · have hne : sk.2.1 0 ≠ j := h
        simp only [h, ite_true]
        obtain ⟨k, w, t⟩ := sk
        simp [skelWeight, diracVec, hne]
      · simp [h]
    have hmem : ∀ᵐ e ∂(episodeLaw S T C (diracVec S j)),
        e.1 ∉ {sk : Skel S T | sk.2.1 0 ≠ j} := by
      rw [ae_iff]
      have hset : {e : Episode S T | ¬ e.1 ∉ {sk : Skel S T | sk.2.1 0 ≠ j}} =
          Prod.fst ⁻¹' {sk : Skel S T | sk.2.1 0 ≠ j} := by
        ext e
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        exact not_not
      rw [hset]
      exact hbad
    filter_upwards [hmem] with e he
    simpa using he
  -- Prepending s adds exactly one internal edge; terminal output unchanged.
  have hpre_eq : ∀ j : S, ∀ᵐ e ∂(episodeLaw S T C (diracVec S j)),
      pathIncrement S T v (pre e) i =
        pathIncrement S T v e i + (if s = i then v j - v i else 0) := by
    intro j
    filter_upwards [hfst j] with e he
    obtain ⟨⟨k, w, t⟩, y⟩ := e
    simp only at he
    have hw0 : w 0 = j := he
    have hsucc : ∀ ℓ : Fin k, (Fin.cons (α := fun _ : Fin (k + 1 + 1) => S) s w)
        (ℓ.succ.castSucc) = w ℓ.castSucc :=
      fun ℓ => Fin.cons_succ (α := fun _ : Fin (k + 1 + 1) => S) s w ℓ.castSucc
    have hsucc2 : ∀ ℓ : Fin k, (Fin.cons (α := fun _ : Fin (k + 1 + 1) => S) s w)
        (ℓ.succ.succ) = w ℓ.succ :=
      fun ℓ => Fin.cons_succ (α := fun _ : Fin (k + 1 + 1) => S) s w ℓ.succ
    have hlast : (Fin.cons (α := fun _ : Fin (k + 1 + 1) => S) s w)
        (Fin.last (k + 1)) = w (Fin.last k) := by
      have h : Fin.last (k + 1) = (Fin.last k).succ := by
        rw [← Fin.succ_last k]
      rw [h]
      exact Fin.cons_succ (α := fun _ : Fin (k + 1 + 1) => S) s w (Fin.last k)
    have h0c : (Fin.cons (α := fun _ : Fin (k + 1 + 1) => S) s w)
        ((0 : Fin (k + 1)).castSucc) = s :=
      Fin.cons_zero (α := fun _ : Fin (k + 1 + 1) => S) s w
    have h0s : (Fin.cons (α := fun _ : Fin (k + 1 + 1) => S) s w)
        (0 : Fin (k + 1)).succ = w 0 :=
      Fin.cons_succ (α := fun _ : Fin (k + 1 + 1) => S) s w (0 : Fin (k + 1))
    have hsum : (∑ ℓ : Fin (k + 1), (if (Fin.cons (α := fun _ : Fin (k + 1 + 1) => S) s w)
        ℓ.castSucc = i then
          v ((Fin.cons (α := fun _ : Fin (k + 1 + 1) => S) s w) ℓ.succ) - v i else 0)) =
        ((if s = i then v (w 0) - v i else 0) +
        (∑ ℓ : Fin k, (if w ℓ.castSucc = i then v (w ℓ.succ) - v i else 0))) := by
      rw [Fin.sum_univ_succ]
      congr 1
    have hterm : (if (Fin.cons (α := fun _ : Fin (k + 1 + 1) => S) s w)
        (Fin.last (k + 1)) = i then y - v i else 0) =
        (if w (Fin.last k) = i then y - v i else 0) := by
      rw [hlast]
    have epre := hincr (k + 1)
      (Fin.cons (α := fun _ : Fin (k + 1 + 1) => S) s w) t y
    have ecur := hincr k w t y
    simp only [pre, preSk] at epre ⊢
    rw [epre, ecur, hsum, hterm, hw0]
    abel
  -- Zero-edge pushforward identity for the terminal branches.
  have hzero : ∀ (t : T) (y : ℝ), pathIncrement S T v
      ((⟨0, fun _ => s, t⟩ : Skel S T), y) i =
        (if s = i then y - v i else 0) := by
    intro t y
    have h := hincr 0 (fun _ => s) t y
    simpa using h
  -- Terminal branches: change of variables.
  have hterm_eq : ∀ t : T,
      (∫ e, (pathIncrement S T v e i) ^ 2 ∂(Measure.map
        (fun y : ℝ => ((⟨0, fun _ => s, t⟩, y) : Episode S T)) (C.rho t))) =
      ∫ y, (if s = i then y - v i else 0) ^ 2 ∂(C.rho t) := by
    intro t
    let termMap : ℝ → Episode S T :=
      fun y => ((⟨0, fun _ => s, t⟩ : Skel S T), y)
    have termMapMeas : Measurable termMap :=
      measurable_const.prodMk measurable_id
    have hmap : (Measure.map (fun y : ℝ => ((⟨0, fun _ => s, t⟩, y) : Episode S T))
        (C.rho t)) = Measure.map termMap (C.rho t) := rfl
    rw [hmap, integral_map termMapMeas.aemeasurable
      (hGmeas.pow_const 2).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with y
    change ((fun e : Episode S T => (pathIncrement S T v e i) ^ 2) ∘ termMap) y =
      (fun y : ℝ => (if s = i then y - v i else 0) ^ 2) y
    simp only [Function.comp_apply]
    rw [hzero t y]
  -- Terminal mapped-square integrability from the prescribed terminal L²
  -- hypothesis at the actually quantified terminal, then the weighted part.
  have hmapInt : ∀ t : T, Integrable (fun e => (pathIncrement S T v e i) ^ 2)
      (Measure.map (fun y : ℝ => ((⟨0, fun _ => s, t⟩, y) : Episode S T)) (C.rho t)) := by
    intro t
    let termMap : ℝ → Episode S T :=
      fun y => ((⟨0, fun _ => s, t⟩ : Skel S T), y)
    have termMapMeas : Measurable termMap :=
      measurable_const.prodMk measurable_id
    have hpt : ∀ y : ℝ, ((fun e : Episode S T => (pathIncrement S T v e i) ^ 2) ∘
        termMap) y = (if s = i then y - v i else 0) ^ 2 := fun y => by
      simp only [Function.comp_apply]
      rw [hzero t y]
    have hae : ((fun e : Episode S T => (pathIncrement S T v e i) ^ 2) ∘ termMap) =ᵐ[C.rho t]
        (fun y : ℝ => (if s = i then y - v i else 0) ^ 2) :=
      Filter.Eventually.of_forall hpt
    have hcomp : Integrable (((fun e : Episode S T => (pathIncrement S T v e i) ^ 2) ∘
        termMap)) (C.rho t) :=
      (hR2 s t).congr hae.symm
    have hf : AEMeasurable termMap (C.rho t) := termMapMeas.aemeasurable
    have hg : AEStronglyMeasurable (fun e : Episode S T => (pathIncrement S T v e i) ^ 2)
        (Measure.map termMap (C.rho t)) :=
      (hGmeas.pow_const 2).aestronglyMeasurable
    exact (integrable_map_measure hg hf).mpr hcomp
  have hint0each : ∀ t ∈ (Finset.univ : Finset T), Integrable
      (fun e => (pathIncrement S T v e i) ^ 2)
      (ENNReal.ofReal (C.U s t) •
        Measure.map (fun y : ℝ => ((⟨0, fun _ => s, t⟩, y) : Episode S T)) (C.rho t)) := by
    intro t _
    exact (hmapInt t).smul_measure (ENNReal.ofReal_ne_top)
  -- Rewrite the integral via the first-step law.
  have hbase : ∫ e, (pathIncrement S T v e i) ^ 2 ∂(episodeLaw S T C (diracVec S s)) =
      ∫ e, (pathIncrement S T v e i) ^ 2 ∂(((∑ t, ENNReal.ofReal (C.U s t) •
        Measure.map (fun y : ℝ => ((⟨0, fun _ => s, t⟩, y) : Episode S T)) (C.rho t)) +
      ∑ j, ENNReal.ofReal (C.Q s j) •
        Measure.map pre (episodeLaw S T C (diracVec S j)))) := by
    rw [← hfirst]
  rw [hbase]
  have hint : Integrable (fun e => (pathIncrement S T v e i) ^ 2)
      (((∑ t, ENNReal.ofReal (C.U s t) •
        Measure.map (fun y : ℝ => ((⟨0, fun _ => s, t⟩, y) : Episode S T)) (C.rho t)) +
      ∑ j, ENNReal.ofReal (C.Q s j) •
        Measure.map pre (episodeLaw S T C (diracVec S j)))) := by
    rw [← hfirst]
    exact hG2 s
  have hint0 : Integrable (fun e => (pathIncrement S T v e i) ^ 2)
      ((∑ t, ENNReal.ofReal (C.U s t) •
        Measure.map (fun y : ℝ => ((⟨0, fun _ => s, t⟩, y) : Episode S T)) (C.rho t))) :=
    integrable_finsetSum_measure.mpr (fun t ht => hint0each t ht)
  have hint1 : Integrable (fun e => (pathIncrement S T v e i) ^ 2)
      ((∑ j, ENNReal.ofReal (C.Q s j) •
        Measure.map pre (episodeLaw S T C (diracVec S j)))) :=
    (integrable_add_measure.mp hint).2
  have hint1each : ∀ j ∈ (Finset.univ : Finset S), Integrable
      (fun e => (pathIncrement S T v e i) ^ 2)
      (ENNReal.ofReal (C.Q s j) •
        Measure.map pre (episodeLaw S T C (diracVec S j))) :=
    integrable_finsetSum_measure.mp hint1
  rw [integral_add_measure hint0 hint1,
    integral_finsetSum_measure (by intro t _; exact hint0each t ‹_›)]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    rw [integral_smul_measure]
    rw [hterm_eq t]
    rw [ENNReal.toReal_ofReal (hU s t), smul_eq_mul]
  · rw [integral_finsetSum_measure (by intro j _; exact hint1each j ‹_›)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_smul_measure]
    rw [ENNReal.toReal_ofReal (hQ s j), smul_eq_mul]
    -- Expand ∫(G + a)² keeping the genuine signed first moment.
    have hshift : ∫ e, (pathIncrement S T v (pre e) i) ^ 2
          ∂(episodeLaw S T C (diracVec S j)) =
        (∫ e, (pathIncrement S T v e i) ^ 2 ∂(episodeLaw S T C (diracVec S j))) +
        2 * (if s = i then v j - v i else 0) *
          (∫ e, pathIncrement S T v e i ∂(episodeLaw S T C (diracVec S j))) +
        (if s = i then v j - v i else 0) ^ 2 := by
      have hae : (fun e => (pathIncrement S T v (pre e) i) ^ 2) =ᵐ[episodeLaw S T C (diracVec S j)]
          (fun e => (pathIncrement S T v e i +
            (if s = i then v j - v i else 0)) ^ 2) :=
        hpre_eq j |>.mono fun e he => by simp [he]
      rw [integral_congr_ae hae]
      have hexpand : (fun e => (pathIncrement S T v e i +
          (if s = i then v j - v i else 0)) ^ 2) =
          fun e => (((pathIncrement S T v e i) ^ 2 +
            (2 * (if s = i then v j - v i else 0) * pathIncrement S T v e i)) +
            (if s = i then v j - v i else 0) ^ 2) := by
        funext e
        ring
      rw [hexpand]
      have hleft : Integrable (fun e => (pathIncrement S T v e i) ^ 2 +
          (2 * (if s = i then v j - v i else 0) * pathIncrement S T v e i))
          (episodeLaw S T C (diracVec S j)) :=
        (hG2 j).add ((hG1 j).const_mul _)
      have hprob : IsProbabilityMeasure (episodeLaw S T C (diracVec S j)) := hμ j
      have hright : Integrable (fun _ : Episode S T => (if s = i then v j - v i else 0) ^ 2)
          (episodeLaw S T C (diracVec S j)) := integrable_const _
      rw [integral_add hleft hright, integral_add (hG2 j) ((hG1 j).const_mul _)]
      have huniv : (episodeLaw S T C (diracVec S j)).real Set.univ = 1 := by
        rw [Measure.real_def, hprob.measure_univ, ENNReal.toReal_one]
      simp only [integral_const, integral_const_mul, huniv, smul_eq_mul]
      ring
    have hcont : (∫ e, (pathIncrement S T v e i) ^ 2
          ∂(Measure.map pre (episodeLaw S T C (diracVec S j)))) =
        ∫ e, (pathIncrement S T v (pre e) i) ^ 2
          ∂(episodeLaw S T C (diracVec S j)) :=
      (integral_map hpre.aemeasurable
        (hGmeas.pow_const 2).aestronglyMeasurable)
    rw [hcont, hshift]

end Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates
