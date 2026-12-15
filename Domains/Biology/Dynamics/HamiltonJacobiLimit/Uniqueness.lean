/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Model
public import MathlibExt.Analysis.ViscositySolution.PeriodicTimeComparison

/-!
# Uniqueness of the limit solution

Draft. Two Lipschitz viscosity solutions with the same initial value coincide, by the comparison
principle `MathlibExt.Analysis.ViscositySolution.le_of_periodic_timeOp` applied in both
directions to their periodic lifts.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory Filter Topology Set
open MathlibExt.Analysis.ViscositySolution
open scoped NNReal

namespace Uniqueness

theorem dist_coe_le (x y : ℝ) : dist (x : Trait) (y : Trait) ≤ |x - y| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  simpa [Real.norm_eq_abs] using
    QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ)) (m := x - y)

/-- The Hamiltonian in the `(x, q)` form of `timeOp`. -/
noncomputable def ham (b d p : Trait → ℝ) (G : ℝ → ℝ) (x q : ℝ) : ℝ :=
  b (x : Trait) - d (x : Trait) + p (x : Trait) * ∫ h : ℝ, G h * Real.exp (h * q)

theorem hamiltonian_eq (b d p : Trait → ℝ) (G : ℝ → ℝ) :
    hamiltonian b d p G = timeOp (ham b d p G) := rfl

theorem integral_le (G : ℝ → ℝ) (hG0 : ∀ h, 0 ≤ G h)
    (hmoments : ∀ a : ℝ, 0 ≤ a → Integrable (fun h => G h * Real.exp (a * |h|)))
    {R q : ℝ} (hR : 0 ≤ R) (hq : |q| ≤ R) :
    0 ≤ ∫ h : ℝ, G h * Real.exp (h * q) ∧
      ∫ h : ℝ, G h * Real.exp (h * q) ≤ ∫ h : ℝ, G h * Real.exp (R * |h|) := by
  refine ⟨integral_nonneg fun h => mul_nonneg (hG0 h) (Real.exp_pos _).le, ?_⟩
  refine integral_mono_of_nonneg (Eventually.of_forall fun h =>
    mul_nonneg (hG0 h) (Real.exp_pos _).le) (hmoments R hR) (Eventually.of_forall fun h => ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hG0 h)
  calc h * q ≤ |h * q| := le_abs_self _
    _ = |h| * |q| := abs_mul _ _
    _ ≤ |h| * R := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
    _ = R * |h| := mul_comm _ _

theorem ham_lip (b d p : Trait → ℝ) (G : ℝ → ℝ)
    (hcoeff : (∃ L : ℝ≥0, LipschitzWith L b) ∧
      (∃ L : ℝ≥0, LipschitzWith L d) ∧ (∃ L : ℝ≥0, LipschitzWith L p))
    (hG0 : ∀ h, 0 ≤ G h)
    (hmoments : ∀ a : ℝ, 0 ≤ a → Integrable (fun h => G h * Real.exp (a * |h|))) :
    ∀ R : ℝ, ∃ C : ℝ, ∀ x y q : ℝ, |q| ≤ R →
      ham b d p G x q - ham b d p G y q ≤ C * |x - y| := by
  intro R
  obtain ⟨⟨Lb, hb⟩, ⟨Ld, hd⟩, ⟨Lp, hp⟩⟩ := hcoeff
  set IR := ∫ h : ℝ, G h * Real.exp (max R 0 * |h|) with hIR
  refine ⟨Lb + Ld + Lp * IR, fun x y q hq => ?_⟩
  have hq' : |q| ≤ max R 0 := hq.trans (le_max_left _ _)
  obtain ⟨hI0, hIle⟩ := integral_le G hG0 hmoments (le_max_right R 0) hq'
  set I := ∫ h : ℝ, G h * Real.exp (h * q)
  have hdxy := dist_coe_le x y
  have h1 : b (x : Trait) - b (y : Trait) ≤ Lb * |x - y| := by
    have := hb.dist_le_mul (x : Trait) (y : Trait)
    rw [Real.dist_eq] at this
    have := (le_abs_self _).trans this
    exact this.trans (mul_le_mul_of_nonneg_left hdxy Lb.2)
  have h2 : -(d (x : Trait) - d (y : Trait)) ≤ Ld * |x - y| := by
    have := hd.dist_le_mul (x : Trait) (y : Trait)
    rw [Real.dist_eq] at this
    have := (neg_le_abs _).trans this
    exact this.trans (mul_le_mul_of_nonneg_left hdxy Ld.2)
  have h3 : (p (x : Trait) - p (y : Trait)) * I ≤ Lp * |x - y| * IR := by
    have hpd := hp.dist_le_mul (x : Trait) (y : Trait)
    rw [Real.dist_eq] at hpd
    have hp' : p (x : Trait) - p (y : Trait) ≤ Lp * |x - y| :=
      ((le_abs_self _).trans hpd).trans (mul_le_mul_of_nonneg_left hdxy Lp.2)
    have hLp0 : 0 ≤ Lp * |x - y| := mul_nonneg Lp.2 (abs_nonneg _)
    calc (p (x : Trait) - p (y : Trait)) * I ≤ Lp * |x - y| * I :=
          mul_le_mul_of_nonneg_right hp' hI0
      _ ≤ Lp * |x - y| * IR := mul_le_mul_of_nonneg_left hIle hLp0
  simp only [ham]
  nlinarith

theorem liftPath_continuousOn {T : ℝ} (β : C(Set.Icc (0 : ℝ) T, C(Trait, ℝ))) :
    ContinuousOn (liftPath T β) (Icc 0 T ×ˢ univ) := by
  rcases lt_or_ge T 0 with hT | hT
  · have : Icc (0 : ℝ) T ×ˢ (univ : Set ℝ) = ∅ := by
      ext z; simp only [mem_prod, mem_Icc, mem_univ, and_true, mem_empty_iff_false,
        iff_false, not_and, not_le]
      intro h; linarith
    rw [this]; exact continuousOn_empty _
  have hcont : Continuous fun z : ℝ × ℝ => β (Set.projIcc 0 T hT z.1) (z.2 : Trait) := by
    have h1 : Continuous fun z : ℝ × ℝ => β (Set.projIcc 0 T hT z.1) :=
      β.continuous.comp (continuous_projIcc.comp continuous_fst)
    have h2 : Continuous fun z : ℝ × ℝ => ((z.2 : ℝ) : Trait) :=
      continuous_quotient_mk'.comp continuous_snd
    exact continuous_eval.comp (h1.prodMk h2)
  refine hcont.continuousOn.congr fun z hz => ?_
  simp only [liftPath, hz.1, ↓reduceDIte]
  rw [Set.projIcc_of_mem hT hz.1]

theorem liftPath_periodic {T : ℝ} (β : C(Set.Icc (0 : ℝ) T, C(Trait, ℝ))) (t x : ℝ) :
    liftPath T β (t, x + 1) = liftPath T β (t, x) := by
  simp only [liftPath]
  split_ifs
  · congr 1
    exact AddCircle.coe_add_period 1 x
  · rfl

theorem liftPath_lip {T : ℝ} (β : C(Set.Icc (0 : ℝ) T, C(Trait, ℝ)))
    (hL : ∃ L : ℝ≥0, LipschitzWith L (fun z : Set.Icc (0 : ℝ) T × Trait => β z.1 z.2)) :
    ∃ L : ℝ, ∀ t ∈ Icc 0 T, ∀ x y : ℝ,
      liftPath T β (t, x) - liftPath T β (t, y) ≤ L * |x - y| := by
  obtain ⟨L, hL⟩ := hL
  refine ⟨L, fun t ht x y => ?_⟩
  simp only [liftPath, ht, ↓reduceDIte]
  have h := hL.dist_le_mul (⟨t, ht⟩, (x : Trait)) (⟨t, ht⟩, (y : Trait))
  rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at h
  exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left (dist_coe_le x y) L.2))

theorem le_of_isLimitSolution {T : ℝ} (hT : 0 < T) (b d p : Trait → ℝ) (G : ℝ → ℝ)
    (hcoeff : (∃ L : ℝ≥0, LipschitzWith L b) ∧
      (∃ L : ℝ≥0, LipschitzWith L d) ∧ (∃ L : ℝ≥0, LipschitzWith L p))
    (hG0 : ∀ h, 0 ≤ G h)
    (hmoments : ∀ a : ℝ, 0 ≤ a → Integrable (fun h => G h * Real.exp (a * |h|)))
    {β₀ : C(Trait, ℝ)} {β γ : C(Set.Icc (0 : ℝ) T, C(Trait, ℝ))}
    (hβ : IsLimitSolution T hT b d p G β₀ β) (hγ : IsLimitSolution T hT b d p G β₀ γ) :
    ∀ z : ℝ × ℝ, z.1 ∈ Icc 0 T → liftPath T γ z ≤ liftPath T β z := by
  have hsub := hγ.2.2.1
  have hsup := hβ.2.2.2
  rw [hamiltonian_eq] at hsub hsup
  refine le_of_periodic_timeOp (ham b d p G) (ham_lip b d p G hcoeff hG0 hmoments)
    (liftPath_continuousOn γ) (liftPath_continuousOn β) (liftPath_periodic γ)
    (liftPath_periodic β) (liftPath_lip γ hγ.2.1) hsub hsup ?_
  intro x
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  simp only [liftPath, h0, ↓reduceDIte]
  rw [hγ.1, hβ.1]

/-- **Uniqueness of the Lipschitz viscosity solution with given initial value.** -/
theorem isLimitSolution_unique {T : ℝ} (hT : 0 < T) (b d p : Trait → ℝ) (G : ℝ → ℝ)
    (hcoeff : (∃ L : ℝ≥0, LipschitzWith L b) ∧
      (∃ L : ℝ≥0, LipschitzWith L d) ∧ (∃ L : ℝ≥0, LipschitzWith L p))
    (hG0 : ∀ h, 0 ≤ G h)
    (hmoments : ∀ a : ℝ, 0 ≤ a → Integrable (fun h => G h * Real.exp (a * |h|)))
    {β₀ : C(Trait, ℝ)} {β γ : C(Set.Icc (0 : ℝ) T, C(Trait, ℝ))}
    (hβ : IsLimitSolution T hT b d p G β₀ β) (hγ : IsLimitSolution T hT b d p G β₀ γ) :
    γ = β := by
  have h1 := le_of_isLimitSolution hT b d p G hcoeff hG0 hmoments hβ hγ
  have h2 := le_of_isLimitSolution hT b d p G hcoeff hG0 hmoments hγ hβ
  ext t x
  obtain ⟨x', rfl⟩ := QuotientAddGroup.mk_surjective x
  have e1 := h1 (t, x') t.2
  have e2 := h2 (t, x') t.2
  simp only [liftPath, t.2, ↓reduceDIte, Subtype.coe_eta] at e1 e2
  exact le_antisymm e1 e2

end Uniqueness

end WantedExt.Biology.HamiltonJacobiLimitWanted
