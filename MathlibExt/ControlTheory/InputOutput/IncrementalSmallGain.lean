/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Incremental small gain for nonlinear feedback

On a real Banach space, if the product of the two Lipschitz constants is strictly less
than one, the iteration on `e` for the feedback equations `e = r - K y` and `y = G e`
is a contraction. It gives a unique pair of solutions and quantitative bounds on their
dependence on `r`. At a bounded idempotent projection, causality passes from the two
maps to the solution maps by applying the projection to the fixed-point iterates.
A gain bound at zero alone does not imply uniqueness, even on the real line.

## References

* Karl J. Åström and Richard M. Murray, *Feedback Systems: An Introduction for
  Scientists and Engineers*, §10.5, Theorem 10.4, for the input/output small-gain
  principle. The incremental fixed-point formulation below uses Lipschitz gains.
  <https://www.cds.caltech.edu/~murray/books/AM05/pdf/fbs-public_01Nov15.pdf>
-/

@[expose] public section

open Filter Function
open scoped NNReal Topology

namespace ControlTheory

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Incremental small-gain theorem.** Let `G` and `K` be maps of a real Banach space,
with Lipschitz constants `g` and `k` and `g * k < 1`. For each reference `r`, the equations
`e = r - K y` and `y = G e` have a unique solution `(error r, output r)`. In the metric
of the norm the maps `error` and `output` have gains at most `1 / (1 - g * k)` and
`g / (1 - g * k)`, respectively. For every bounded idempotent prefix projection `P`,
for which `P ∘ G = P ∘ G ∘ P` and `P ∘ K = P ∘ K ∘ P`, the same identities hold
for `error` and `output`. -/
theorem incremental_small_gain {G K : X → X} {g k : ℝ≥0}
    (hG : LipschitzWith g G) (hK : LipschitzWith k K) (hgain : g * k < 1) :
    ∃ error output : X → X,
      (∀ r e y, (e = r - K y ∧ y = G e) ↔ (e = error r ∧ y = output r)) ∧
      (∀ r s, dist (error r) (error s) ≤ dist r s / (1 - (g : ℝ) * k)) ∧
      (∀ r s, dist (output r) (output s) ≤ ((g : ℝ) / (1 - (g : ℝ) * k)) * dist r s) ∧
      (∀ P : X →L[ℝ] X, P.comp P = P →
        (∀ x, P (G x) = P (G (P x))) → (∀ x, P (K x) = P (K (P x))) →
        (∀ x, P (error x) = P (error (P x))) ∧ (∀ x, P (output x) = P (output (P x)))) := by
  let step (r e : X) := r - K (G e)
  have hs (r : X) : ContractingWith (g * k) (step r) := by
    refine ⟨hgain, lipschitzWith_iff_dist_le_mul.2 ?_⟩
    intro e e'
    have hc := (hK.comp hG).dist_le_mul e e'
    rw [mul_comm k g] at hc
    calc
      dist (step r e) (step r e') = dist (K (G e)) (K (G e')) := by
        simp only [step, dist_eq_norm]
        rw [show r - K (G e) - (r - K (G e')) = -(K (G e) - K (G e')) by abel, norm_neg]
      _ ≤ (↑(g * k) : ℝ) * dist e e' := hc
  let error (r : X) := (hs r).fixedPoint (step r)
  let output (r : X) := G (error r)
  have hfix (r : X) : IsFixedPt (step r) (error r) := (hs r).fixedPoint_isFixedPt
  have heq (r : X) : error r = r - K (output r) := (hfix r).eq.symm
  have herr (r s : X) : dist (error r) (error s) ≤ dist r s / (1 - (g : ℝ) * k) := by
    have hnear (e : X) : dist (step r e) (step s e) ≤ dist r s := by
      simp only [step, dist_eq_norm]
      rw [show r - K (G e) - (s - K (G e)) = r - s by abel]
    simpa only [error, NNReal.coe_mul] using (hs r).fixedPoint_lipschitz_in_map (hs s) hnear
  refine ⟨error, output, ?_, herr, ?_, ?_⟩
  · intro r e y
    constructor
    · rintro ⟨he, rfl⟩
      have h : IsFixedPt (step r) e := he.symm
      refine ⟨(hs r).fixedPoint_unique h, ?_⟩
      exact congrArg G ((hs r).fixedPoint_unique h)
    · rintro ⟨rfl, rfl⟩
      exact ⟨heq r, rfl⟩
  · intro r s
    calc
      dist (output r) (output s) ≤ (g : ℝ) * dist (error r) (error s) := hG.dist_le_mul _ _
      _ ≤ (g : ℝ) * (dist r s / (1 - (g : ℝ) * k)) :=
        mul_le_mul_of_nonneg_left (herr r s) g.coe_nonneg
      _ = _ := by rw [← mul_div_assoc, mul_comm (g : ℝ) (dist r s), mul_div_assoc, mul_comm]
  · intro P hP hPG hPK
    have hid (r : X) : P (P r) = P r := by
      simpa only [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hP r
    have preservesPrefix (r s : X) (hr : P r = P s) : P (error r) = P (error s) := by
      have hiter (n : ℕ) : P ((step r)^[n] 0) = P ((step s)^[n] 0) := by
        induction n with
        | zero => rfl
        | succ n ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            have hg' : P (G ((step r)^[n] 0)) = P (G ((step s)^[n] 0)) :=
              (hPG _).trans ((congrArg (fun a ↦ P (G a)) ih).trans (hPG _).symm)
            have hk' : P (K (G ((step r)^[n] 0))) = P (K (G ((step s)^[n] 0))) :=
              (hPK _).trans ((congrArg (fun a ↦ P (K a)) hg').trans (hPK _).symm)
            simp only [step, map_sub, hr, hk']
      have hR := P.continuous.continuousAt.tendsto.comp ((hs r).tendsto_iterate_fixedPoint 0)
      have hS := P.continuous.continuousAt.tendsto.comp ((hs s).tendsto_iterate_fixedPoint 0)
      have hsame : (fun n : ℕ ↦ P ((step r)^[n] 0)) =ᶠ[atTop]
          (fun n : ℕ ↦ P ((step s)^[n] 0)) := Eventually.of_forall hiter
      exact tendsto_nhds_unique hR (hS.congr' hsame.symm)
    refine ⟨fun r ↦ preservesPrefix r (P r) (hid r).symm, fun r ↦ ?_⟩
    change P (G (error r)) = P (G (error (P r)))
    rw [hPG (error r), hPG (error (P r)), preservesPrefix r (P r) (hid r).symm]

/-- **A gain bound at zero does not imply uniqueness.** There is a feedback map `K`
with pointwise gain at most `1/2` on `ℝ` for which two different errors solve the
negative-feedback equations at reference `1` with the identity forward map. -/
theorem exists_pointwise_small_gain_not_unique :
    ∃ K : ℝ → ℝ, (∀ x, ‖K x‖ ≤ (1 / 2 : ℝ) * ‖x‖) ∧
      ∃ e₁ e₂ : ℝ, e₁ ≠ e₂ ∧ e₁ = 1 - K e₁ ∧ e₂ = 1 - K e₂ := by
  let K (x : ℝ) : ℝ := if x = 2 then -1 else 0
  refine ⟨K, ?_, 1, 2, by norm_num, ?_, ?_⟩
  · intro x
    by_cases hx : x = 2
    · subst x
      norm_num [K, Real.norm_eq_abs]
    · simpa only [K, ite_eq_right hx, norm_zero] using
        mul_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) (norm_nonneg x)
  · norm_num [K]
  · norm_num [K]

end ControlTheory
