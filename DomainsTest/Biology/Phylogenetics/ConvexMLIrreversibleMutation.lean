/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.ConvexMLIrreversibleMutation
import Mathlib.Tactic.Linarith

/-! Boundary cases for the observed-transition likelihood. -/

@[expose] public section

open Domains.Biology.Phylogenetics.ConvexML

-- At exposure zero a fresh mutation is impossible, but a retained mutation is certain.
example (q : PMF ℕ) (j : ℕ) :
    transition q none (some j) 0 = 0 ∧ transition q (some j) (some j) 0 = 1 := by
  simp [transition]

-- A positive-length path consisting of two edges uses their sum, not just the last edge.
example (q : PMF ℕ) (l : Bool → ℝ) (c : ℝ) :
    likelihood q (fun _ : Unit => (⟨{false, true}, none, some 0⟩ : Observation Bool)) c l =
      (1 - Real.exp (-(c * (l false + l true)))) * (q 0).toReal := by
  simp [likelihood, transition, pathLength]

-- An incompatible reconstructed transition has zero likelihood even at positive depth.
example (q : PMF ℕ) (l : Bool → ℝ) :
    likelihood q (fun _ : Unit => (⟨{true}, some 0, none⟩ : Observation Bool)) 1 l = 0 := by
  simp [likelihood, transition]

-- One cut and one uncut give a positive-depth optimum: exp(-t) * (1 - exp(-t))
-- is maximized when exp(-t) = 1/2. Normalize this actual fitted tree, not an assumed fit.
example (q : PMF ℕ) :
    let p := fun i : Bool => ({i} : Finset Bool)
    let o := fun i : Bool => (⟨p i, none, if i then some 0 else none⟩ : Observation Bool)
    IsMaxOn (fun z : ℝ × (Bool → ℝ) => likelihood q o z.1 z.2) (unitParameters p)
      (Real.log 2, fun _ => 1) := by
  intro p o
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf : Chronogram p (Real.log 2) (fun _ => Real.log 2) :=
    ⟨ht.le, fun _ => ht.le, by simp [pathLength, p]⟩
  have ev {l : Bool → ℝ} {d : ℝ} (h : Chronogram p d l) : likelihood q o 1 l =
      (1 - Real.exp (-d)) * (q 0).toReal * Real.exp (-d) := by
    have hd (v : Bool) : l v = d := by simpa [pathLength, p] using h.2.2 v
    simp [likelihood, o, p, transition, pathLength, hd]
  have hm : IsMaxOn (likelihood q o 1) {l | ∃ d, Chronogram p d l} (fun _ => Real.log 2) := by
    refine isMaxOn_iff.2 fun l ⟨d, h⟩ => ?_
    rw [ev h, ev hf, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := q 0)) (sq_nonneg (Real.exp (-d) - 1 / 2))]
  have hn := (normalize_isMaxOn_iff p q o hf ht).2.mp hm
  have heq : (Real.log 2)⁻¹ • (fun _ : Bool => Real.log 2) = fun _ => 1 := by
    funext i
    exact inv_mul_cancel₀ ht.ne'
  rwa [heq] at hn

-- Three observations on the same path: two uncuts and one fresh cut.
example (l : Unit → ℝ) :
    groupedScore (fun i : Fin 3 =>
      (⟨{()}, none, if i = 0 then some 5 else none⟩ : Observation Unit)) 1 l =
      2 * (-l ()) + Real.log (1 - Real.exp (-l ())) := by
  classical
  have h3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  norm_num [groupedScore, h3, pathLength, Finset.filter_insert, Finset.filter_singleton]

-- Fractional pseudocounts include an uncut: at log 2 both binary outcomes have probability 1/2.
example (q : PMF ℕ) :
    (1 / 2 : ℝ) * (Real.log (transition q none none (Real.log 2)) +
      Real.log (∑' j : ℕ, transition q none (some j) (Real.log 2))) = -Real.log 2 := by
  rw [pseudocount_from_transitions, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [show 1 - (2 : ℝ)⁻¹ = 2⁻¹ by norm_num, Real.log_inv]
  ring

-- Zero weight leaves even an uninformative zero-depth tree feasible. Positive weight excludes it.
example (q : PMF ℕ) (w : ℝ) (hw : 0 < w) :
    let l : Unit → ℝ := 0
    let o : Empty → Observation Unit := Empty.elim
    penalizedScore q o 1 0 l = 0 ∧ ¬(0 < w → ∀ e, 0 < 1 * l e) := by
  simp [penalizedScore, likelihood, hw]

-- A missing node and an observed uncut node are different outcomes of the mask operation.
example (z : Bool → Option ℕ) (hz : z true = none) :
    maskedHistory z {true} false = none ∧ maskedHistory z {true} true = some none := by
  simp [maskedHistory, hz]

-- The two complete histories differ at a hidden coordinate. At zero exposure both give the
-- same observed uncut endpoint. Marginalizing over them leaves exactly the independent mask mass.
example (F : ProbabilityTheory.NormalizedDensityFamily Bool (ℝ × (Unit → ℝ))
      MeasureTheory.Measure.count) (g : PMF (Finset Bool)) (q : PMF ℕ) :
    let z := fun (y j : Bool) => if j then none else if y then some 7 else none
    let m : Finset Bool := {true}
    (∑' y, {y | maskedHistory (z y) m = maskedHistory (z true) m}.indicator
      (fun y => F.dens (0, 0) y * g m) y) = g m := by
  classical
  intro z m
  let o := fun _ : Fin 1 => (⟨{()}, none, none⟩ : Observation Unit)
  have h := maskedLikelihood_eq F z true (fun _ : Fin 1 => true) (fun _ : Unit => g) () q o
    (c := 0) (l := 0) le_rfl (fun _ => le_rfl) (fun _ => rfl)
  have h' := h (by
    intro i s
    cases s <;> simp [prefixEvent, z, o, transition])
  simpa [likelihood, o, transition, m] using h'

-- The minimum may be tight, including after rescaling. At depth two, an edge of length one
-- meets a relative half-depth bound but would not meet a bound of three quarters.
example (q : PMF ℕ) {I : Type*} [Fintype I] (o : I → Observation Bool) :
    let l := fun _ : Bool => (1 : ℝ)
    penalizedScore q o 2 (1/3) ((2 : ℝ)⁻¹ • l) = penalizedScore q o 1 (1/3) l ∧
      (∀ e, (1/2 : ℝ) ≤ ((2 : ℝ)⁻¹ • l) e) ∧ ¬(∀ e, (3/4 : ℝ) ≤ ((2 : ℝ)⁻¹ • l) e) := by
  intro l
  let p := fun _ : Unit => ({false, true} : Finset Bool)
  have h : Chronogram p 2 l :=
    ⟨by norm_num, fun _ => by norm_num [l], by norm_num [p, l, pathLength]⟩
  have hh := normalize_penalizedScore p q o (1/2) (1/3) h (by norm_num)
  refine ⟨hh.2.1, hh.2.2.1.mp (fun _ => by norm_num [l]), fun hbad => ?_⟩
  have := hbad true
  norm_num [l] at this

-- A hidden intermediate vertex with an entirely missing sibling subtree can be contracted.
-- This compares the original tree marginal against the previous prefix times the transition
-- over exposure 2 + 3, including a nonempty original side branch.
example (q : PMF ℕ) (b : Option ℕ) :
    let side := RecordingForest.edge 4 none .empty
    let r := ObservationSpine.step 2 none side (.target 3 .empty)
    (r.fill (some b)).marginal q none = (r.fill none).marginal q none *
      ENNReal.ofReal (transition q none b 5) := by
  intro side r
  have hr : r.Prunable := by simp [r, side, ObservationSpine.Prunable, RecordingForest.Blank]
  have h := pruned_prefix_law q .empty r hr none b
  norm_num [r, ObservationSpine.nearest, RecordingForest.marginal] at h
  exact h

-- A recorded ancestor resets the path. A missing one with a second recorded branch cannot
-- be contracted, even if that other edge has exposure zero.
example :
    let side := RecordingForest.edge 0 (some none) .empty
    let tail := ObservationSpine.step 3 none .empty (.target 2 .empty)
    (ObservationSpine.step 7 (some (some 4)) side tail).nearest none 0 = (some 4, 5) ∧
      ¬(ObservationSpine.step 7 none side tail).Prunable := by
  norm_num [ObservationSpine.nearest, ObservationSpine.Prunable, RecordingForest.Blank]

-- Removing a shared hidden branch when both child states are observed changes the likelihood.
-- Two zero-length children inherit their common hidden state: the joint uncut probability is
-- one half, not the product of two marginal halves.
example (q : PMF ℕ) :
    let t : NNReal := ⟨Real.log 2, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le⟩
    let child := RecordingForest.edge 0 (some none) .empty
    let tree := RecordingForest.edge t none (.fork child child)
    (tree.marginal q none).toReal = 1 / 2 ∧ (transition q none none t) ^ 2 = 1 / 4 := by
  intro t child tree
  have he : Real.exp (-(t : ℝ)) = 1 / 2 := by
    change Real.exp (-(Real.log 2)) = 1 / 2
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  norm_num [tree, child, RecordingForest.marginal, propagate, transition, he]
