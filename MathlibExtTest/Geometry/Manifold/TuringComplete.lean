/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Manifold.TuringComplete
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Computability.Halting
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Batteries.Tactic.Lint

/-!
# Output-window and stationary-orbit checks

The write occurs before the head moves, a halted tape does not change, and `k = 0` asks for the
current symbol. We also check an important distinction about Definition 7: a computable real
need not have a decidable sign. The halting question can already be encoded at a stationary
point when the whole query is allowed to determine its name. The approximations below inspect
only a bounded prefix and have an explicit error modulus.
-/

open TuringFlow Set
open scoped Manifold

namespace TuringFlowTest

-- The identity chart gives the standard Euclidean presentation in every finite dimension.
private noncomputable def usualAtlas (d : ℕ) :
    EffectiveAtlas 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ) Unit d where
  axes := ContinuousLinearEquiv.refl ℝ _
  chart _ := OpenPartialHomeomorph.refl _
  chart_mem _ := chartedSpaceSelf_atlas.mpr rfl
  covers x := ⟨(), mem_univ x⟩
  targets := by
    let f (_ : Unit) (n : ℕ) : RationalBallCode d := (0, n, 0)
    refine ⟨f, ((Computable.const (0 : Fin d → ℚ)).pair
      (Computable.snd.pair (Computable.const 0))).to₂, ?_⟩
    intro i
    ext x
    have hx : ∃ n, x ∈ (f i n).ball := by
      obtain ⟨n, hn⟩ := exists_nat_gt (dist x (fun _ : Fin d => (0 : ℝ)))
      exact ⟨n, by simpa [f, RationalBallCode.ball, Metric.mem_ball] using hn⟩
    change x ∈ id '' (univ : Set (Fin d → ℝ)) ↔ x ∈ range id ∩ ⋃ n, (f i n).ball
    simpa using hx
  overlaps := by
    refine ⟨fun a _ => a.2, (Computable.snd.comp Computable.fst).to₂, ?_⟩
    intro i j b
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨0, hx.2⟩
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact ⟨mem_univ _, hn⟩

example {d : ℕ} (r : Fin d → ℚ) :
    (usualAtlas d).NamesPoint () (fun _ => r) (fun j => (r j : ℝ)) := by
  refine ⟨mem_univ _, fun n => ?_⟩
  change dist (fun j => (r j : ℝ)) (fun j => (r j : ℝ)) ≤ _
  simp

-- A zero approximation cannot name the point translated by one in standard coordinates.
example : ¬ (usualAtlas 1).NamesPoint () (fun _ _ => 0) (fun _ => 1) := by
  intro h
  have e := h.coordinate_error 1 0
  norm_num [usualAtlas] at e

private def shiftQuery : WindowQuery where
  states := 1
  letters := 0
  start := 0
  halt := 1
  transition := fun _ _ => (1, 1, some .right)
  left := [1, 0]
  right := [0, 0, 1]
  radius := 1
  word := ![1, 0, 1]

example : shiftQuery.matchesAt 0 = false := by decide
example : shiftQuery.matchesAt 1 = true := by decide
example (n : ℕ) : shiftQuery.matchesAt (1 + n) = true := shiftQuery.matchesAt_add (by decide) n
example : ({ shiftQuery with word := fun _ => 0 } : WindowQuery).matchesAt 1 = false := by decide
example : ({ shiftQuery with transition := fun _ _ => (1, 1, some .left) } :
    WindowQuery).matchesAt 1 = false := by decide
example : ({ shiftQuery with start := 1, radius := 0, word := fun _ => 0 } :
    WindowQuery).matchesAt 0 = true := by decide
example : ({ shiftQuery with
    transition := fun _ _ => (1, 1, none)
    radius := 0
    word := fun _ => 1 } : WindowQuery).matchesAt 1 = true := by decide

-- After writing zero and moving right, positions -1, 0, 1 contain 0, 1, 1 in that order.
private def asymmetric : WindowQuery := { shiftQuery with
  transition := fun _ _ => (1, 0, some .right)
  right := [0, 1, 1]
  word := ![0, 1, 1] }

example : asymmetric.matchesAt 1 = true := by decide
example : ({ asymmetric with word := ![1, 1, 0] } : WindowQuery).matchesAt 1 = false := by decide
example : ({ asymmetric with word := ![1, 1, 1] } : WindowQuery).matchesAt 1 = false := by decide
example : ({ asymmetric with word := ![0, 1, 0] } : WindowQuery).matchesAt 1 = false := by decide

-- `none` denotes the dyadic zero, `some k` denotes 2^(-(k+1)).
private def firstHit (b : ℕ → Bool) (n : ℕ) : Option ℕ :=
  Nat.rec none (fun k acc => acc <|> cond (b k) (some k) none) n

-- This is a single algorithm on the discrete input and requested precision, not a separate
-- choice of a program for each input. Its output is a finite, exact dyadic code.
private theorem computable_firstHit {α : Type*} [instCode : Primcodable α] {b : α → ℕ → Bool}
    (hb : Computable₂ b) : Computable₂ fun x n => firstHit (b x) n := by
  apply Computable₂.mk
  exact Computable.nat_rec Computable.snd (Computable.const none)
    ((Primrec.option_orElse.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.cond (hb.comp (Computable.fst.comp Computable.fst)
        (Computable.fst.comp Computable.snd))
        (Computable.option_some.comp (Computable.fst.comp Computable.snd))
        (Computable.const none))).to₂)

private theorem firstHit_of_exists {b : ℕ → Bool} (h : ∃ k, b k = true) (n : ℕ) :
    firstHit b n = if Nat.find h < n then some (Nat.find h) else none := by
  induction n with
  | zero => simp [firstHit]
  | succ n ih =>
    change (firstHit b n <|> cond (b n) (some n) none) = _
    rw [ih]
    rcases lt_trichotomy (Nat.find h) n with hlt | heq | hgt
    · simp [hlt, hlt.trans n.lt_succ_self]
    · have hb : b n = true := heq ▸ Nat.find_spec h
      simp [heq, hb]
    · have hb : b n = false := by simpa using Nat.find_min h hgt
      simp [Nat.not_lt_of_ge hgt.le, Nat.not_lt_of_ge hgt, hb]

private theorem firstHit_of_not_exists {b : ℕ → Bool} (h : ¬ ∃ k, b k = true) (n : ℕ) :
    firstHit b n = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hb : b n = false := by simpa using (show ¬ b n = true from fun e => h ⟨n, e⟩)
    change (firstHit b n <|> cond (b n) (some n) none) = none
    simp [ih, hb]

private def dyadic : Option ℕ → ℚ
  | none => 0
  | some k => (1 / 2) ^ (k + 1)

open Classical in
private noncomputable def point (b : ℕ → Bool) : ℝ :=
  if h : ∃ k, b k = true then (1 / 2) ^ (Nat.find h + 1) else 0

private theorem error_bound (b : ℕ → Bool) (n : ℕ) :
    |point b - (dyadic (firstHit b n) : ℝ)| ≤ (1 / 2 : ℝ) ^ n := by
  by_cases h : ∃ k, b k = true
  · rw [firstHit_of_exists h, point, dite_eq_left h]
    split_ifs with hm
    · simp [dyadic]
    · have hz : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (Nat.find h + 1) := by positivity
      simp only [dyadic, Rat.cast_zero, sub_zero, abs_of_nonneg hz]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · rw [firstHit_of_not_exists h, point, dite_eq_right h]
    simp [dyadic]

private theorem point_pos_iff (b : ℕ → Bool) : 0 < point b ↔ ∃ k, b k = true := by
  by_cases h : ∃ k, b k = true
  · refine ⟨fun _ => h, fun _ => ?_⟩
    rw [point, dite_eq_left h]
    positivity
  · simp [point, h]

set_option backward.isDefEq.respectTransparency false in
private theorem stationary_hit_iff (x : ℝ) (U : Set ℝ) :
    PositiveHit (fun p : ℝ => (0 : TangentSpace 𝓘(ℝ, ℝ) p)) x U ↔ x ∈ U := by
  constructor
  · rintro ⟨t, ht, γ, h0, hγ, hU⟩
    have hd (s : ℝ) (hs : s ∈ Icc 0 t) : HasFDerivWithinAt γ (0 : ℝ →L[ℝ] ℝ) (Icc 0 t) s := by
      simpa using (hγ s hs).hasFDerivWithinAt
    have heq : γ t = γ 0 := (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hd s hs).differentiableWithinAt)
      (fun s hs => (hd s hs).fderivWithin (uniqueDiffOn_Icc ht s hs))
      (right_mem_Icc.mpr ht.le) (left_mem_Icc.mpr ht.le)
    rwa [heq, h0] at hU
  · intro hU
    exact ⟨1, zero_lt_one, fun _ => x, rfl,
      (isMIntegralCurve_const (x := x) rfl).isMIntegralCurveOn _, hU⟩

-- One fixed open target suffices, even for a nonhalting query or a wrong output word.
example (q : WindowQuery) :
    (∀ n, |point q.matchesAt - (dyadic (firstHit q.matchesAt n) : ℝ)| ≤ (1 / 2 : ℝ) ^ n) ∧
    (PositiveHit (fun p : ℝ => (0 : TangentSpace 𝓘(ℝ, ℝ) p)) (point q.matchesAt) (Ioi 0) ↔
      ∃ n, q.matchesAt n = true) :=
  ⟨error_bound _, (stationary_hit_iff _ _).trans (point_pos_iff _)⟩

example : ¬ PositiveHit (fun p : ℝ => (0 : TangentSpace 𝓘(ℝ, ℝ) p)) 0 (Ioi 0) := by
  rw [stationary_hit_iff]; exact lt_irrefl 0

-- No hypothesis on a simulation algorithm: the family of dyadic names is computable jointly
-- in the program, input and precision for the universal partial recursive evaluator.
private theorem universal_halting_stationary :
    ∃ name : (Nat.Partrec.Code × ℕ) → ℕ → Option ℕ, Computable₂ name ∧
      ∀ a, ∃ x : ℝ, (∀ n, |x - (dyadic (name a n) : ℝ)| ≤ (1 / 2 : ℝ) ^ n) ∧
        (PositiveHit (fun p : ℝ => (0 : TangentSpace 𝓘(ℝ, ℝ) p)) x (Ioi 0) ↔
          (a.1.eval a.2).Dom) := by
  let fires (a : Nat.Partrec.Code × ℕ) (k : ℕ) := (Nat.Partrec.Code.evaln k a.1 a.2).isSome
  have hf : Computable₂ fires := by
    apply Computable₂.mk
    exact Primrec.option_isSome.to_comp.comp (Nat.Partrec.Code.primrec_evaln.to_comp.comp
      ((Computable.snd.pair (Computable.fst.comp Computable.fst)).pair
        (Computable.snd.comp Computable.fst)))
  refine ⟨fun a => firstHit (fires a), computable_firstHit hf, fun a =>
    ⟨point (fires a), error_bound _, (stationary_hit_iff _ _).trans ((point_pos_iff _).trans ?_)⟩⟩
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
    exact Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound hv⟩
  · intro h
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp h
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hv
    exact ⟨k, Option.isSome_iff_exists.mpr ⟨v, hk⟩⟩

#print axioms usualAtlas
#print axioms TuringFlow.EffectiveAtlas.NamesPoint.coordinate_error
#print axioms TuringFlow.isOpen_chartBall
#print axioms universal_halting_stationary
#print axioms TuringFlow.WindowQuery.matchesAt_add
#print axioms TuringFlow.isTuringComplete_smul_iff
#print axioms computable_firstHit
#print axioms error_bound
#print axioms stationary_hit_iff
#lint only unusedArguments in MathlibExt.Geometry.Manifold.TuringComplete

end TuringFlowTest
