/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Logistic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Initial relative fitness from a frequency trajectory

Lang et al., *Pervasive genetic hitchhiking and clonal interference in forty evolving yeast
populations*, Nature 500 (2013), 571–574, doi:10.1038/nature12344, Methods, “Analysis of
trajectories”, use the change in natural log odds per generation for the first consecutive
pair with an initially positive frequency and a final frequency strictly above one tenth.
This is a statistic of the **carrier lineage**, including its background. It does not
separate the causal effect of a mutation from the effect of its background.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.SelectionScan.InitialRelativeFitness

/-- A time in generations and the corresponding observed carrier frequency. Raw frequencies
are retained, including absence and fixation, so that adjacency is not changed by filtering. -/
structure Sample where
  time : ℝ
  frequency : ℝ

/-- First adjacent pair in the supplied sampling order whose left frequency is positive and
whose right frequency is strictly above `1/10`. The left frequency need not be below `1/10`;
this is not a threshold-crossing rule. -/
noncomputable def firstDetectedPair (xs : List Sample) : Option (Sample × Sample) :=
  (xs.zip xs.tail).find? (fun (a, b) => decide (0 < a.frequency ∧ 1 / 10 < b.frequency))

/-- The result is `some (a, b)` exactly when `(a, b)` has a consecutive occurrence in `xs`
with `0 < a.frequency` and `1/10 < b.frequency`, and every adjacent pair before that
occurrence fails at least one of these two inequalities. -/
theorem firstDetectedPair_eq_some_iff (xs : List Sample) (a b : Sample) :
    firstDetectedPair xs = some (a, b) ↔ (0 < a.frequency ∧ 1 / 10 < b.frequency) ∧
      ∃ pre post, xs.zip xs.tail = pre ++ (a, b) :: post ∧
        ∀ p ∈ pre, ¬ (0 < p.1.frequency ∧ 1 / 10 < p.2.frequency) := by
  simp [firstDetectedPair, List.find?_eq_some_iff_append, imp_iff_not_or]

/-- Natural log-odds change per elapsed generation. Return `none` if time does not increase
or if either observation is outside the open unit interval (including absence and fixation). -/
noncomputable def pairSlope (a b : Sample) : Option ℝ :=
  if a.time < b.time ∧ a.frequency ∈ Set.Ioo 0 1 ∧ b.frequency ∈ Set.Ioo 0 1 then
    some ((Real.log (b.frequency / (1 - b.frequency)) -
      Real.log (a.frequency / (1 - a.frequency))) / (b.time - a.time))
  else none

/-- The initial relative fitness statistic. Validate the first detected pair *after* selecting
it; if its slope is undefined, do not silently substitute a later pair. -/
noncomputable def estimate (xs : List Sample) : Option ℝ :=
  (firstDetectedPair xs).bind fun (a, b) => pairSlope a b

/-- The estimate is `none` exactly when no pair is selected, or the selected pair fails to
have increasing times and both frequencies in `(0,1)`. This characterizes absence of an
estimate, not the real value of a defined estimate. -/
theorem estimate_eq_none_iff (xs : List Sample) : estimate xs = none ↔
    ∀ a b, firstDetectedPair xs = some (a, b) →
      ¬ (a.time < b.time ∧ a.frequency ∈ Set.Ioo 0 1 ∧ b.frequency ∈ Set.Ioo 0 1) := by
  cases h : firstDetectedPair xs with
  | none => simp [estimate, h]
  | some p =>
    obtain ⟨a, b⟩ := p
    simp [estimate, h, pairSlope, Prod.mk.injEq, and_imp]

open MathlibExt.Biology.Dynamics.Logistic

private theorem logistic_interior {x : ℝ} (hx : x ∈ Set.Ioo 0 1) (s t : ℝ) :
    logistic s 1 x t ∈ Set.Ioo 0 1 := by
  have hd := logistic_denom_pos (r := s) (t := t) zero_lt_one hx.1 (Or.inr hx.2.le)
  rw [logistic]
  constructor
  · exact div_pos (by simpa using mul_pos hx.1 (Real.exp_pos (s * t))) hd
  · rw [div_lt_one hd]
    linarith [hx.2]

/-- For a unit-capacity logistic curve with initial frequency `0 < x < 1`, samples at
strictly increasing times recover its signed parameter `s`. Identifying that parameter with
a carrier-minus-noncarrier fitness contrast requires the dynamical hypotheses of
`pairSlope_of_fitness_contrast`; this theorem contains no fitness functions. -/
theorem pairSlope_logistic {x t₁ t₂ : ℝ} (hx : x ∈ Set.Ioo 0 1) (ht : t₁ < t₂) (s : ℝ) :
    pairSlope ⟨t₁, logistic s 1 x t₁⟩ ⟨t₂, logistic s 1 x t₂⟩ = some s := by
  simp only [pairSlope, ht, logistic_interior hx, and_self, ↓reduceIte, Option.some.injEq,
    logit_logistic hx.1 hx.2]
  apply (div_eq_iff (sub_ne_zero.mpr ht.ne')).mpr
  ring

/-- For samples at strictly increasing times on one unit-capacity logistic curve with
initial frequency `0 < x < 1`, the estimator returns `some s` if a threshold pair is found
and `none` otherwise. Sampling intervals need not be equal. -/
theorem estimate_logistic {xs : List Sample} {x : ℝ} (hx : x ∈ Set.Ioo 0 1) (s : ℝ)
    (horder : xs.Pairwise (fun a b => a.time < b.time))
    (hdata : ∀ a ∈ xs, a.frequency = logistic s 1 x a.time) :
    estimate xs = (firstDetectedPair xs).map (fun _ => s) := by
  have hadj (a b : Sample) (hp : (a, b) ∈ xs.zip xs.tail) : a.time < b.time := by
    clear hdata
    induction xs with
    | nil => simp at hp
    | cons y ys ih =>
      cases ys with
      | nil => simp at hp
      | cons z zs =>
        rcases (show (a = y ∧ b = z) ∨ (a, b) ∈ (z :: zs).zip zs by simpa using hp) with h | h
        · obtain ⟨rfl, rfl⟩ := h
          exact (List.pairwise_cons.mp horder).1 _ (by simp)
        · exact ih (List.pairwise_cons.mp horder).2 h
  cases h : firstDetectedPair xs with
  | none => simp [estimate, h]
  | some p =>
    obtain ⟨a, b⟩ := p
    have hp := List.mem_of_find?_eq_some (by exact h :
      (xs.zip xs.tail).find? _ = some (a, b))
    obtain ⟨ha, hb⟩ := List.of_mem_zip hp
    have he := pairSlope_logistic hx (hadj a b hp) s
    rw [← hdata a ha, ← hdata b (List.mem_of_mem_tail hb)] at he
    simpa [estimate, h] using he

/-- Let `t₁ < t₂`, with `f` continuous and strictly between zero and one on the closed
interval `[t₁,t₂]`. At each interior time, suppose `f` has derivative
`f * (c - (f*c + (1-f)*r))` and `c-r = s`, where `c` and `r` are carrier and noncarrier
Malthusian rates. Then the endpoint log-odds slope is `some s`, even if both rates vary
with time. No closed-form trajectory is assumed. -/
theorem pairSlope_of_fitness_contrast {f c r : ℝ → ℝ} {s t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hc : ContinuousOn f (Set.Icc t₁ t₂))
    (hf : ∀ t ∈ Set.Icc t₁ t₂, f t ∈ Set.Ioo 0 1)
    (hd : ∀ t ∈ Set.Ioo t₁ t₂,
      HasDerivAt f (f t * (c t - (f t * c t + (1 - f t) * r t))) t)
    (hs : ∀ t ∈ Set.Ioo t₁ t₂, c t - r t = s) :
    pairSlope ⟨t₁, f t₁⟩ ⟨t₂, f t₂⟩ = some s := by
  let g (t : ℝ) := Real.log (f t) - Real.log (1 - f t)
  have hg : ContinuousOn g (Set.Icc t₁ t₂) :=
    (hc.log fun t h => (hf t h).1.ne').sub ((continuousOn_const.sub hc).log
      fun t h => (sub_pos.mpr (hf t h).2).ne')
  have hg' (t : ℝ) (h : t ∈ Set.Ioo t₁ t₂) : HasDerivAt g s t := by
    have hx := hf t (Set.Ioo_subset_Icc_self h)
    have dy := hd t h
    apply ((dy.log hx.1.ne').sub ((dy.const_sub 1).log (sub_pos.mpr hx.2).ne')).congr_deriv
    rw [← hs t h]
    field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
    ring
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope g (fun _ => s) ht hg hg'
  have h₁ := hf t₁ (Set.left_mem_Icc.mpr ht.le)
  have h₂ := hf t₂ (Set.right_mem_Icc.mpr ht.le)
  simpa [pairSlope, ht, h₁, h₂, g, Real.log_div h₁.1.ne' (sub_pos.mpr h₁.2).ne',
    Real.log_div h₂.1.ne' (sub_pos.mpr h₂.2).ne'] using congrArg some he.symm

end Domains.Biology.PopulationGenetics.SelectionScan.InitialRelativeFitness
