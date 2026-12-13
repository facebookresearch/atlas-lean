/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.Trajectory

/-!
# Skeleton marginal of the episode law
-/

@[expose] public section

open MeasureTheory

namespace Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates

variable (S T : Type*)

open Classical in
/-- Mass of a skeleton cylinder under the episode law. -/
theorem episodeLaw_skeleton_cylinder (C : ChainData S T) (nu : S → ℝ)
    (hρ : ∀ j, IsProbabilityMeasure (C.rho j)) (A : Set (Skel S T)) :
    (episodeLaw S T C nu) (Prod.fst ⁻¹' A) =
      ∑' sk : Skel S T, if sk ∈ A then skelWeight S T C.Q C.U nu sk else 0 := by
  have hA : MeasurableSet A := trivial
  have hCyl : MeasurableSet (Prod.fst ⁻¹' A : Set (Episode S T)) :=
    hA.preimage measurable_fst
  rw [episodeLaw, MeasureTheory.Measure.sum_apply _ hCyl]
  apply tsum_congr
  intro sk
  have hmeas : Measurable (fun y : ℝ => (sk, y)) := measurable_const.prodMk measurable_id
  rw [_root_.smul_apply,
    MeasureTheory.Measure.map_apply hmeas hCyl]
  by_cases hsk : sk ∈ A
  · have hpre : (fun y : ℝ => (sk, y)) ⁻¹' (Prod.fst ⁻¹' A) = Set.univ := by
      ext y
      simp [hsk]
    let : IsProbabilityMeasure (C.rho sk.2.2) := hρ sk.2.2
    rw [hpre, measure_univ, smul_eq_mul, mul_one]
    simp [hsk]
  · have hpre : (fun y : ℝ => (sk, y)) ⁻¹' (Prod.fst ⁻¹' A) = ∅ := by
      ext y
      simp [hsk]
    rw [hpre, measure_empty, smul_eq_mul, mul_zero]
    simp [hsk]

/-- Frozen increments conserve the initial value under any episode measure. -/
theorem integral_frozen_increment_conservation [Fintype S] (v : S → ℝ)
    (μ : Measure (Episode S T))
    (h0 : ∀ i, Integrable (fun e => pathIncrement S T (0 : S → ℝ) e i) μ)
    (hv : ∀ i, Integrable (fun e => pathIncrement S T v e i) μ) :
    (∑ i, ((∫ e, pathIncrement S T (0 : S → ℝ) e i ∂μ) -
      (∫ e, pathIncrement S T v e i ∂μ))) =
      ∫ e : Episode S T, v (e.1.2.1 0) ∂μ := by
  classical
  have key : ∀ (w : S → ℝ) (e : Episode S T),
      ∑ i, pathIncrement S T w e i = e.2 - w (e.1.2.1 0) := by
    intro w e
    obtain ⟨⟨k, s, j⟩, y⟩ := e
    have hterm : ∑ i : S, (if s (Fin.last k) = i then y - w i else 0) =
        y - w (s (Fin.last k)) := by
      simp
    have hint : ∀ ℓ : Fin k, ∑ i : S,
        (if s ℓ.castSucc = i then w (s ℓ.succ) - w i else 0) =
        w (s ℓ.succ) - w (s ℓ.castSucc) := by
      intro ℓ
      simp
    have hsum : (∑ i : S, pathIncrement S T w (⟨⟨k, s, j⟩, y⟩) i) =
        (∑ ℓ : Fin k, (w (s ℓ.succ) - w (s ℓ.castSucc))) +
        (y - w (s (Fin.last k))) := by
      unfold pathIncrement
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl (fun ℓ _ => hint ℓ), hterm]
    have e1 := Fin.sum_univ_succ (fun a : Fin (k + 1) => w (s a))
    have e2 := Fin.sum_univ_castSucc (fun a : Fin (k + 1) => w (s a))
    have htel : ∑ ℓ : Fin k, (w (s ℓ.succ) - w (s ℓ.castSucc)) =
        w (s (Fin.last k)) - w (s 0) := by
      rw [Finset.sum_sub_distrib]
      linarith
    calc (∑ i : S, pathIncrement S T w (⟨⟨k, s, j⟩, y⟩) i)
        = (∑ ℓ : Fin k, (w (s ℓ.succ) - w (s ℓ.castSucc))) +
          (y - w (s (Fin.last k))) := hsum
      _ = y - w (s 0) := by linarith [htel]
      _ = (⟨⟨k, s, j⟩, y⟩ : Episode S T).2 -
          w ((⟨⟨k, s, j⟩, y⟩ : Episode S T).1.2.1 0) := rfl
  have hsub : ∀ i, (∫ e, pathIncrement S T (0 : S → ℝ) e i ∂μ) -
      (∫ e, pathIncrement S T v e i ∂μ) =
      ∫ e, (pathIncrement S T (0 : S → ℝ) e i -
        pathIncrement S T v e i) ∂μ := by
    intro i
    exact (MeasureTheory.integral_sub (h0 i) (hv i)).symm
  have hdiff : ∀ i ∈ (Finset.univ : Finset S),
      Integrable (fun e => pathIncrement S T (0 : S → ℝ) e i -
        pathIncrement S T v e i) μ := by
    intro i _
    exact (h0 i).sub (hv i)
  rw [Finset.sum_congr rfl (fun i _ => hsub i)]
  rw [← MeasureTheory.integral_finsetSum Finset.univ hdiff]
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro e
  change (∑ i : S, (pathIncrement S T (0 : S → ℝ) e i -
    pathIncrement S T v e i)) = v (e.1.2.1 0)
  rw [Finset.sum_sub_distrib, key (0 : S → ℝ) e, key v e]
  simp only [Pi.zero_apply, sub_zero]
  ring

/-- First step from a Dirac initial state. This identity is distributional,
independent of moments, normalization and absorption. -/
theorem episodeLaw_dirac_first_step [DecidableEq S] [Fintype S] [Fintype T]
    (C : ChainData S T) (i : S) :
    let prepend : Episode S T → Episode S T :=
      fun e => (((⟨e.1.1 + 1,
        Fin.cons (α := fun _ : Fin (e.1.1 + 1 + 1) => S) i e.1.2.1,
        e.1.2.2⟩ : Skel S T)), e.2);
    episodeLaw S T C (diracVec S i) =
      (∑ t, ENNReal.ofReal (C.U i t) •
        Measure.map (fun y : ℝ => ((⟨0, fun _ => i, t⟩, y) : Episode S T)) (C.rho t)) +
      ∑ j, ENNReal.ofReal (C.Q i j) •
        Measure.map prepend (episodeLaw S T C (diracVec S j)) := by
  classical
  intro prepend
  let preSk : Skel S T → Skel S T :=
    fun sk => ((⟨sk.1 + 1,
      Fin.cons (α := fun _ : Fin (sk.1 + 1 + 1) => S) i sk.2.1,
      sk.2.2⟩ : Skel S T))
  have hpreSk : Measurable preSk := measurable_from_top
  have hprepend_eq : prepend = (fun e : Episode S T => (preSk e.1, e.2)) := rfl
  have hmeas_pre : Measurable prepend := by
    rw [hprepend_eq]
    exact (hpreSk.comp measurable_fst).prodMk measurable_snd
  apply MeasureTheory.Measure.ext
  intro s hs
  have hmeas_y : ∀ sk : Skel S T, Measurable (fun y : ℝ => (sk, y)) :=
    fun sk => measurable_const.prodMk measurable_id
  let F : Skel S T → ENNReal :=
    fun sk => ((C.rho sk.2.2) ((fun y : ℝ => (preSk sk, y)) ⁻¹' s))
  let u : Skel S T → ENNReal :=
    fun sk => (∏ ℓ : Fin sk.1,
      ENNReal.ofReal (C.Q (sk.2.1 ℓ.castSucc) (sk.2.1 ℓ.succ))) *
      ENNReal.ofReal (C.U (sk.2.1 (Fin.last sk.1)) sk.2.2)
  have hweight_dirac : ∀ (j : S) (sk : Skel S T),
      skelWeight S T C.Q C.U (diracVec S j) sk =
        if sk.2.1 0 = j then u sk else 0 := by
    intro j sk
    obtain ⟨k, w, t⟩ := sk
    simp only [skelWeight, diracVec, u]
    by_cases h : w 0 = j <;> simp [h, ENNReal.ofReal_one, ENNReal.ofReal_zero]
  have hLHS : (episodeLaw S T C (diracVec S i)) s =
      ∑' sk : Skel S T, skelWeight S T C.Q C.U (diracVec S i) sk *
        ((C.rho sk.2.2) ((fun y : ℝ => (sk, y)) ⁻¹' s)) := by
    rw [episodeLaw, MeasureTheory.Measure.sum_apply _ hs]
    apply tsum_congr
    intro sk
    rw [_root_.smul_apply, MeasureTheory.Measure.map_apply (hmeas_y sk) hs]
    rw [smul_eq_mul]
  rw [hLHS]
  have hRHS0 : ∀ t : T, (ENNReal.ofReal (C.U i t) •
      Measure.map (fun y : ℝ => ((⟨0, fun _ => i, t⟩, y) : Episode S T)) (C.rho t)) s =
      ENNReal.ofReal (C.U i t) *
        ((C.rho t) ((fun y : ℝ => ((⟨0, fun _ => i, t⟩, y) : Episode S T)) ⁻¹' s)) := by
    intro t
    rw [_root_.smul_apply, MeasureTheory.Measure.map_apply _ hs]
    · rw [smul_eq_mul]
    · exact measurable_const.prodMk measurable_id
  have hRHS1 : ∀ j : S, (ENNReal.ofReal (C.Q i j) •
      Measure.map prepend (episodeLaw S T C (diracVec S j))) s =
      ENNReal.ofReal (C.Q i j) * ((episodeLaw S T C (diracVec S j)) (prepend ⁻¹' s)) := by
    intro j
    rw [_root_.smul_apply, MeasureTheory.Measure.map_apply hmeas_pre hs]
    rw [smul_eq_mul]
  have hfin0 : ((∑ t, ENNReal.ofReal (C.U i t) •
      Measure.map (fun y : ℝ => ((⟨0, fun _ => i, t⟩, y) : Episode S T)) (C.rho t) :
      Measure (Episode S T))) s =
      ∑ t, ENNReal.ofReal (C.U i t) *
        ((C.rho t) ((fun y : ℝ => ((⟨0, fun _ => i, t⟩, y) : Episode S T)) ⁻¹' s)) := by
    rw [_root_.sum_apply Finset.univ
      (fun t : T => ENNReal.ofReal (C.U i t) •
        Measure.map (fun y : ℝ => ((⟨0, fun _ => i, t⟩, y) : Episode S T)) (C.rho t)) s]
    apply Finset.sum_congr rfl
    intro t _
    exact hRHS0 t
  have hfin1 : ((∑ j, ENNReal.ofReal (C.Q i j) •
      Measure.map prepend (episodeLaw S T C (diracVec S j)) :
      Measure (Episode S T))) s =
      ∑ j, ENNReal.ofReal (C.Q i j) *
        ((episodeLaw S T C (diracVec S j)) (prepend ⁻¹' s)) := by
    rw [_root_.sum_apply Finset.univ
      (fun j : S => ENNReal.ofReal (C.Q i j) •
        Measure.map prepend (episodeLaw S T C (diracVec S j))) s]
    apply Finset.sum_congr rfl
    intro j _
    exact hRHS1 j
  rw [_root_.add_apply, hfin0, hfin1]
  have hexpand : ∀ j : S, (episodeLaw S T C (diracVec S j)) (prepend ⁻¹' s) =
      ∑' sk : Skel S T, skelWeight S T C.Q C.U (diracVec S j) sk * F sk := by
    intro j
    have hpre_s : MeasurableSet (prepend ⁻¹' s) := hmeas_pre hs
    rw [episodeLaw, MeasureTheory.Measure.sum_apply _ hpre_s]
    apply tsum_congr
    intro sk
    have hsk : Measurable (fun y : ℝ => (sk, y)) := hmeas_y sk
    rw [_root_.smul_apply,
      MeasureTheory.Measure.map_apply hsk hpre_s, smul_eq_mul]
    congr 1
  simp_rw [hexpand]
  let E : ((S × T) ⊕ (S × Skel S T)) ≃ Skel S T :=
    { toFun := fun
        | Sum.inl (a, t) => ((⟨0, fun _ => a, t⟩ : Skel S T))
        | Sum.inr (a, sk) => ((⟨sk.1 + 1,
            Fin.cons (α := fun _ : Fin (sk.1 + 1 + 1) => S) a sk.2.1,
            sk.2.2⟩ : Skel S T))
      invFun := fun sk => match sk with
        | ⟨0, w, t⟩ => Sum.inl (w 0, t)
        | ⟨k + 1, w, t⟩ => Sum.inr (w 0, (⟨k, Fin.tail w, t⟩ : Skel S T))
      left_inv := by
        rintro (⟨a, t⟩ | ⟨a, ⟨k, w, t⟩⟩)
        · rfl
        · simp only [Fin.cons_zero, Fin.tail_cons]
      right_inv := by
        rintro ⟨k, w, t⟩
        cases k with
        | zero =>
          simp only
          have hw : w = (fun _ => w 0) := by
            funext a
            fin_cases a
            rfl
          congr 1
          exact congrArg (fun z : Fin 1 → S => (z, t)) hw.symm
        | succ k =>
          simp only [Fin.cons_self_tail] }
  have hE : ∀ G : Skel S T → ENNReal,
      (∑' sk, G sk) = (∑' p : (S × T) ⊕ (S × Skel S T), G (E p)) :=
    fun G => (Equiv.tsum_eq E G).symm
  have hstep : ∀ (sk : Skel S T),
      u (preSk sk) =
      ENNReal.ofReal (C.Q i (sk.2.1 0)) * u sk := by
    intro sk
    obtain ⟨k, w, t⟩ := sk
    simp only [u, preSk]
    have hprod : (∏ ℓ : Fin (k + 1), ENNReal.ofReal
        (C.Q ((Fin.cons (α := fun _ : Fin (k + 1 + 1) => S) i w) ℓ.castSucc)
          ((Fin.cons (α := fun _ : Fin (k + 1 + 1) => S) i w) ℓ.succ))) =
        ENNReal.ofReal (C.Q i (w 0)) *
          ∏ ℓ : Fin k, ENNReal.ofReal (C.Q (w ℓ.castSucc) (w ℓ.succ)) := by
      rw [Fin.prod_univ_succ (fun ℓ : Fin (k + 1) => ENNReal.ofReal
        (C.Q ((Fin.cons (α := fun _ : Fin (k + 1 + 1) => S) i w) ℓ.castSucc)
          ((Fin.cons (α := fun _ : Fin (k + 1 + 1) => S) i w) ℓ.succ)))]
      congr 1
    rw [hprod]
    have hlast : (Fin.cons (α := fun _ : Fin (k + 1 + 1) => S) i w)
        (Fin.last (k + 1)) = w (Fin.last k) := by
      have h : Fin.last (k + 1) = (Fin.last k).succ := by
        rw [← Fin.succ_last k]
      rw [h]
      exact Fin.cons_succ (α := fun _ : Fin (k + 1 + 1) => S) i w (Fin.last k)
    have hlast' : (Fin.cons (α := fun _ : Fin (k + 1 + 1) => S) i w)
        (Fin.last (k + 1)) = w (Fin.last k) := by
      simpa only [] using hlast
    rw [hlast', mul_assoc]
  let exitSum : ENNReal :=
    ∑ t, ENNReal.ofReal (C.U i t) *
      ((C.rho t) ((fun y : ℝ => ((⟨0, fun _ => i, t⟩, y) : Episode S T)) ⁻¹' s))
  let tailSum : ENNReal :=
    ∑' sk : Skel S T, ENNReal.ofReal (C.Q i (sk.2.1 0)) * (u sk * F sk)
  let G : Skel S T → ENNReal :=
    fun sk => skelWeight S T C.Q C.U (diracVec S i) sk *
      ((C.rho sk.2.2) ((fun y : ℝ => (sk, y)) ⁻¹' s))
  let Gsum : (S × T) ⊕ (S × Skel S T) → ENNReal :=
    fun p => G (E p)
  have hsplit : (∑' p : (S × T) ⊕ (S × Skel S T), G (E p)) =
      (∑' p : S × T, G (E (Sum.inl p))) +
      (∑' p : S × Skel S T, G (E (Sum.inr p))) := by
    simpa only [Gsum, Function.comp_apply] using
      (Summable.tsum_sum (f := Gsum) CompleteLattice.summable CompleteLattice.summable)
  have hcollapse : ∀ (K : S → ENNReal),
      (∀ a, a ≠ i → K a = 0) →
      (∑' a : S, K a) = K i := by
    intro K hK
    rw [tsum_fintype K]
    apply Finset.sum_eq_single i
    · intro a _ ha
      exact hK a ha
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hexit : (∑' p : S × T, G (E (Sum.inl p))) = exitSum := by
    have e_reidx : (∑' p : S × T, G (E (Sum.inl p))) =
        (∑' (a : S) (t : T), G (E (Sum.inl (a, t)))) :=
      _root_.tsum_prod (f := fun (a : S) (t : T) => G (E (Sum.inl (a, t))))
    have e_map : ∀ (a : S) (t : T), E (Sum.inl (a, t)) =
        ((⟨0, fun _ => a, t⟩ : Skel S T)) :=
      fun a t => rfl
    rw [e_reidx]
    simp_rw [e_map]
    let Kexit : S → ENNReal :=
      fun a => ∑' t : T, G ((⟨0, fun _ => a, t⟩ : Skel S T))
    have hKeq : (∑' (a : S) (t : T), G ((⟨0, fun _ => a, t⟩ : Skel S T))) =
        ∑' a : S, Kexit a := rfl
    rw [hKeq]
    have hvan : ∀ (a : S) (t : T), a ≠ i →
        G ((⟨0, fun _ => a, t⟩ : Skel S T)) = 0 := by
      intro a t ha
      simp only [G]
      rw [hweight_dirac i]
      simp only [show (fun _ : Fin 1 => a) 0 ≠ i from ha]
      simp
    have hKvan : ∀ a : S, a ≠ i → Kexit a = 0 := by
      intro a ha
      simp only [Kexit]
      apply tsum_eq_zero_iff.mpr
      intro t
      exact hvan a t ha
    rw [hcollapse Kexit hKvan]
    simp only [Kexit]
    rw [tsum_fintype (fun t : T => G ((⟨0, fun _ => i, t⟩ : Skel S T)))]
    apply Finset.sum_congr rfl
    intro t _
    simp only [G]
    rw [hweight_dirac i]
    simp only [ite_true]
    have hprod0 : (∏ _ℓ : Fin 0, ENNReal.ofReal
        (C.Q ((fun _ => i) _ℓ.castSucc) ((fun _ => i) _ℓ.succ))) = 1 := by simp
    simp only [u, hprod0, one_mul]
  have htail : (∑' p : S × Skel S T, G (E (Sum.inr p))) = tailSum := by
    have e_reidx : (∑' p : S × Skel S T, G (E (Sum.inr p))) =
        (∑' (a : S) (sk : Skel S T), G (E (Sum.inr (a, sk)))) :=
      _root_.tsum_prod
        (f := fun (a : S) (sk : Skel S T) => G (E (Sum.inr (a, sk))))
    have e_map : ∀ (a : S) (sk : Skel S T), E (Sum.inr (a, sk)) =
        ((⟨sk.1 + 1,
          Fin.cons (α := fun _ : Fin (sk.1 + 1 + 1) => S) a sk.2.1,
          sk.2.2⟩ : Skel S T)) :=
      fun a sk => rfl
    rw [e_reidx]
    simp_rw [e_map]
    let Ktail : S → ENNReal :=
      fun a => ∑' sk : Skel S T, G ((⟨sk.1 + 1,
        Fin.cons (α := fun _ : Fin (sk.1 + 1 + 1) => S) a sk.2.1,
        sk.2.2⟩ : Skel S T))
    have hKeq : (∑' (a : S) (sk : Skel S T), G ((⟨sk.1 + 1,
        Fin.cons (α := fun _ : Fin (sk.1 + 1 + 1) => S) a sk.2.1,
        sk.2.2⟩ : Skel S T))) = ∑' a : S, Ktail a := rfl
    rw [hKeq]
    have hvan : ∀ (a : S) (sk : Skel S T), a ≠ i →
        G ((⟨sk.1 + 1,
          Fin.cons (α := fun _ : Fin (sk.1 + 1 + 1) => S) a sk.2.1,
          sk.2.2⟩ : Skel S T)) = 0 := by
      intro a sk ha
      simp only [G]
      rw [hweight_dirac i]
      simp only [Fin.cons_zero]
      simp [ha]
    have hKvan : ∀ a : S, a ≠ i → Ktail a = 0 := by
      intro a ha
      simp only [Ktail]
      apply tsum_eq_zero_iff.mpr
      intro sk
      exact hvan a sk ha
    rw [hcollapse Ktail hKvan]
    apply tsum_congr
    intro sk
    simp only [G]
    rw [hweight_dirac i]
    simp only [Fin.cons_zero, ite_true]
    have hpe : ((⟨sk.1 + 1,
        Fin.cons (α := fun _ : Fin (sk.1 + 1 + 1) => S) i sk.2.1,
        sk.2.2⟩ : Skel S T)) = preSk sk := rfl
    rw [hpe]
    change u (preSk sk) * F sk =
      ENNReal.ofReal (C.Q i (sk.2.1 0)) * (u sk * F sk)
    rw [hstep sk, mul_assoc]
  have hLHSsplit : (∑' p : S × T, G (E (Sum.inl p))) +
      (∑' p : S × Skel S T, G (E (Sum.inr p))) = exitSum + tailSum := by
    rw [hexit, htail]
  calc ∑' sk : Skel S T, skelWeight S T C.Q C.U (diracVec S i) sk *
        ((C.rho sk.2.2) ((fun y : ℝ => (sk, y)) ⁻¹' s))
      = (∑' p : S × T, G (E (Sum.inl p))) +
        (∑' p : S × Skel S T, G (E (Sum.inr p))) := by
          rw [← hsplit, ← hE G]
    _ = exitSum + tailSum := hLHSsplit
    _ = (∑ t, ENNReal.ofReal (C.U i t) *
        ((C.rho t) ((fun y : ℝ => ((⟨0, fun _ => i, t⟩, y) : Episode S T)) ⁻¹' s))) +
        (∑' sk : Skel S T, ENNReal.ofReal (C.Q i (sk.2.1 0)) * (u sk * F sk)) := rfl
    _ = (∑ t, ENNReal.ofReal (C.U i t) *
        ((C.rho t) ((fun y : ℝ => ((⟨0, fun _ => i, t⟩, y) : Episode S T)) ⁻¹' s))) +
        (∑ j, ENNReal.ofReal (C.Q i j) *
        (∑' sk : Skel S T, skelWeight S T C.Q C.U (diracVec S j) sk * F sk)) := by
          congr 1
          have hRHSjt : ∀ (g : S → ENNReal), (∑ j, g j) = ∑' j, g j := by
            intro g
            rw [tsum_fintype]
          have hinter : (∑ j, ENNReal.ofReal (C.Q i j) *
              (∑' sk : Skel S T, skelWeight S T C.Q C.U (diracVec S j) sk * F sk)) =
              ∑' sk : Skel S T, ENNReal.ofReal (C.Q i (sk.2.1 0)) * (u sk * F sk) := by
            rw [hRHSjt (fun j : S => ENNReal.ofReal (C.Q i j) *
              (∑' sk : Skel S T, skelWeight S T C.Q C.U (diracVec S j) sk * F sk))]
            simp_rw [← ENNReal.tsum_mul_left]
            rw [_root_.tsum_comm
              (f := fun (j : S) (sk : Skel S T) => ENNReal.ofReal (C.Q i j) *
                (skelWeight S T C.Q C.U (diracVec S j) sk * F sk))]
            apply tsum_congr
            intro sk
            have hper : (∑' (j : S), ENNReal.ofReal (C.Q i j) *
                (skelWeight S T C.Q C.U (diracVec S j) sk * F sk)) =
                ∑ j, ENNReal.ofReal (C.Q i j) *
                (skelWeight S T C.Q C.U (diracVec S j) sk * F sk) := by
              rw [tsum_fintype]
            rw [hper, Finset.sum_eq_single (sk.2.1 0)]
            · rw [hweight_dirac]
              simp only [ite_true]
            · intro j _ hj
              have hne : sk.2.1 0 ≠ j := fun h => hj h.symm
              rw [hweight_dirac]
              simp [hne]
            · simp
          exact hinter.symm

end Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates
