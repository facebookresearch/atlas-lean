/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.MarkedPrefix

/-!
# Reachable paths from positive prefix mass
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped ENNReal
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.Algorithms.Lean.MarkovDecision

namespace Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates

variable (S T : Type*)

/-- One-step extension identity for real prefix mass. -/
theorem prefixMassAt_snoc (C : ChainData S T) (nu : S → ℝ) (k : ℕ)
    (s : Fin (k + 1) → S) (a : S) :
    prefixMassAt S T C nu (k + 1)
        (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s))
      = prefixMassAt S T C nu k s * C.Q (s (Fin.last k)) a := by
  simp only [prefixMassAt]
  have hcastSucc : ∀ i : Fin (k + 1),
      (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s)) i.castSucc = s i :=
    fun i => Fin.snoc_castSucc (α := fun _ : Fin (k + 1 + 1) => S) a s i
  have hlastSnoc : (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s))
      (Fin.last (k + 1)) = a :=
    Fin.snoc_last (α := fun _ : Fin (k + 1 + 1) => S) a s
  have h0 : (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s)) 0
      = s 0 := by
    have h00 : (0 : Fin (k + 1 + 1)) = Fin.castSucc (0 : Fin (k + 1)) := by
      ext
      simp
    rw [h00, hcastSucc]
  rw [h0]
  have hprod := Fin.prod_univ_castSucc
    (fun ℓ : Fin (k + 1) => C.Q
      ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s)) ℓ.castSucc)
      ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s)) ℓ.succ))
  have hold_eq : (∏ i : Fin k, C.Q
        ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s))
          i.castSucc.castSucc)
        ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s))
          i.castSucc.succ))
      = (∏ ℓ : Fin k, C.Q (s ℓ.castSucc) (s ℓ.succ)) := by
    apply Finset.prod_congr rfl
    intro ℓ _
    have hsucc : ℓ.castSucc.succ = ℓ.succ.castSucc :=
      Fin.succ_castSucc ℓ
    rw [hsucc, hcastSucc, hcastSucc]
  have hlast_eq : C.Q
        ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s))
          (Fin.last k).castSucc)
        ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s))
          (Fin.last k).succ)
      = C.Q (s (Fin.last k)) a := by
    have hmid : (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s))
          (Fin.last k).castSucc = s (Fin.last k) :=
      Fin.snoc_castSucc (α := fun _ : Fin (k + 1 + 1) => S) a s (Fin.last k)
    have hfin : (Fin.last k).succ = Fin.last (k + 1) :=
      Fin.succ_last k
    rw [hmid, hfin, hlastSnoc]
  rw [hprod, hold_eq, hlast_eq, mul_assoc]

/-- A positive transition out of an accessible state reaches its target. -/
theorem accessible_of_pos_transition (C : ChainData S T) (a b : S)
    (ha : Accessible S T C a) (hQ : 0 < C.Q a b) :
    Accessible S T C b := by
  obtain ⟨n, s, hs_end, hs_pos⟩ := ha
  refine ⟨n + 1, Fin.snocEquiv (fun _ : Fin (n + 1 + 1) => S) (b, s), ?_, ?_⟩
  · exact Fin.snoc_last (α := fun _ : Fin (n + 1 + 1) => S) b s
  · have hmass : prefixMassAt S T C C.mu (n + 1)
          (Fin.snocEquiv (fun _ : Fin (n + 1 + 1) => S) (b, s))
        = prefixMassAt S T C C.mu n s * C.Q (s (Fin.last n)) b :=
      prefixMassAt_snoc S T C C.mu n s b
    rw [hs_end] at hmass
    have hpos : 0 < prefixMassAt S T C C.mu (n + 1)
        (Fin.snocEquiv (fun _ : Fin (n + 1 + 1) => S) (b, s)) := by
      rw [hmass]
      have hold : 0 < prefixMassAt S T C C.mu n s := by
        simpa only [prefixMassAt] using hs_pos
      simpa only [prefixMassAt] using mul_pos hold hQ
    simpa only [prefixMassAt] using hpos

/-- Positive skeleton weight under accessibly supported starts gives terminal reachability. -/
theorem terminalReachable_of_pos_skelWeight (C : ChainData S T) (nu : S → ℝ)
    (hsupp : ∀ s, 0 < nu s → Accessible S T C s)
    (sk : Skel S T) (hpos : 0 < skelWeight S T C.Q C.U nu sk) :
    TerminalReachable S T C sk.2.2 := by
  obtain ⟨k, s, j⟩ := sk
  have hne : skelWeight S T C.Q C.U nu ⟨k, s, j⟩ ≠ 0 :=
    pos_iff_ne_zero.mp hpos
  simp only [skelWeight] at hne
  obtain ⟨hneAB, hneU⟩ := mul_ne_zero_iff.mp hne
  obtain ⟨hneNu, hneQ⟩ := mul_ne_zero_iff.mp hneAB
  have hQall := Finset.prod_ne_zero_iff.mp hneQ
  have hNu : 0 < nu (s 0) :=
    ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hneNu)
  have hU : 0 < C.U (s (Fin.last k)) j :=
    ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hneU)
  have hQ : ∀ ℓ : Fin k, 0 < C.Q (s ℓ.castSucc) (s ℓ.succ) := by
    intro ℓ
    exact ENNReal.ofReal_pos.mp
      (pos_iff_ne_zero.mpr (hQall _ (Finset.mem_univ _)))
  have hacc0 : Accessible S T C (s 0) := hsupp _ hNu
  have hall : ∀ t : Fin (k + 1), Accessible S T C (s t) := by
    intro t
    refine Fin.induction ?_ ?_ t
    · simpa using hacc0
    · intro i hi
      exact accessible_of_pos_transition S T C _ _ hi (hQ i)
  have hend : Accessible S T C (s (Fin.last k)) := hall (Fin.last k)
  obtain ⟨n, w, hw_end, hw_pos⟩ := hend
  refine ⟨n, w, ?_⟩
  have hU' : 0 < C.U (w (Fin.last n)) j := by
    rw [hw_end]
    exact hU
  exact mul_pos hw_pos hU'

/-- Almost every episode visits only accessible transient positions. -/
theorem ae_all_states_accessible (C : ChainData S T) (nu : S → ℝ)
    (hsupp : ∀ s, 0 < nu s → Accessible S T C s) :
    ∀ᵐ e : Episode S T ∂episodeLaw S T C nu,
      ∀ j : Fin (e.1.1 + 1), Accessible S T C (e.1.2.1 j) := by
  have key : ∀ sk : Skel S T, 0 < skelWeight S T C.Q C.U nu sk →
      ∀ j : Fin (sk.1 + 1), Accessible S T C (sk.2.1 j) := by
    intro sk hpos
    obtain ⟨k, s, j⟩ := sk
    have hne : skelWeight S T C.Q C.U nu ⟨k, s, j⟩ ≠ 0 :=
      pos_iff_ne_zero.mp hpos
    simp only [skelWeight] at hne
    obtain ⟨hneAB, _hneU⟩ := mul_ne_zero_iff.mp hne
    obtain ⟨hneNu, hneQ⟩ := mul_ne_zero_iff.mp hneAB
    have hQall := Finset.prod_ne_zero_iff.mp hneQ
    have hNu : 0 < nu (s 0) :=
      ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hneNu)
    have hQ : ∀ ℓ : Fin k, 0 < C.Q (s ℓ.castSucc) (s ℓ.succ) := by
      intro ℓ
      exact ENNReal.ofReal_pos.mp
        (pos_iff_ne_zero.mpr (hQall _ (Finset.mem_univ _)))
    have hacc0 : Accessible S T C (s 0) := hsupp _ hNu
    have hall : ∀ t : Fin (k + 1), Accessible S T C (s t) := by
      intro t
      refine Fin.induction ?_ ?_ t
      · simpa using hacc0
      · intro i hi
        exact accessible_of_pos_transition S T C _ _ hi (hQ i)
    exact hall
  set B : Set (Skel S T) :=
    {sk | ¬ ∀ j : Fin (sk.1 + 1), Accessible S T C (sk.2.1 j)} with hBdef
  have hBmeas : MeasurableSet B := trivial
  have hcyl : MeasurableSet (Prod.fst ⁻¹' B : Set (Episode S T)) :=
    hBmeas.preimage measurable_fst
  rw [ae_iff,
    show {a : Episode S T | ¬ ∀ j : Fin (a.1.1 + 1), Accessible S T C (a.1.2.1 j)}
      = Prod.fst ⁻¹' B from rfl]
  have hsum : (episodeLaw S T C nu) (Prod.fst ⁻¹' B) =
      ∑' sk : Skel S T, (skelWeight S T C.Q C.U nu sk •
        Measure.map (fun y : ℝ => (sk, y)) (C.rho sk.2.2)) (Prod.fst ⁻¹' B) := by
    have h := Measure.sum_apply
      (fun sk : Skel S T => skelWeight S T C.Q C.U nu sk •
        Measure.map (fun y : ℝ => (sk, y)) (C.rho sk.2.2)) hcyl
    simpa [episodeLaw] using h
  rw [hsum]
  apply tsum_eq_zero_iff.mpr
  intro sk
  by_cases h0 : skelWeight S T C.Q C.U nu sk = 0
  · simp [h0]
  · have hpos : 0 < skelWeight S T C.Q C.U nu sk :=
      pos_iff_ne_zero.mpr h0
    have hnot : sk ∉ B := by
      intro hb
      exact hb (key sk hpos)
    have hmap : Measurable (fun y : ℝ => (sk, y)) :=
      Measurable.prodMk measurable_const measurable_id
    have hempty : (fun y : ℝ => (sk, y)) ⁻¹' (Prod.fst ⁻¹' B : Set (Episode S T))
        = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hy
      exact hnot hy
    rw [smul_apply, Measure.map_apply hmap hcyl, hempty]
    simp

end Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates
