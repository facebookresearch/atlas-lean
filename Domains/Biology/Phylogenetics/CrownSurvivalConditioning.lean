/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.RateShiftBirthDeath
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Crown-survival conditioning of a rate-shift likelihood

A reconstructed crown tree of a birth–death process with regime shifts is conditioned on the
survival of both crown lineages by dividing its likelihood by `(1 - E_R(t₀))²`, computed from the
root regime and the crown age alone.

## Main definitions

* `AugmentedTree`, `CrownHistory` and their likelihoods, assembled from a supplied backward
  solution.
* `survivalDivisor`, the divisor `(1 - E_R(t₀))²`.
* `truncatedForcedShiftSample`, `forcedShiftSurvival` and `forcedShiftCrownSurvival`: the
  branching construction with one shift forced at a fixed age on a continuing crown lineage.
* `crown_survival_conditioning`: the conditioned likelihood, with the proof that the divisor
  ignores the augmentation while a forced shift to a regime with a larger death rate strictly
  lowers the probability that both crown lineages survive.

## Implementation notes

The comparison is derived here. The noise of a tree splits into the uniforms of its root and the
independent noises of its two root subtrees, which gives first-step formulas for the survival
probabilities. Rescaling the root's clock uniform expresses the memorylessness of the exponential
waiting time, so the difference between the ordinary and the forced survival probabilities
satisfies a renewal identity on `[a, t]`. At the forced age, a coupling through the same noise
shows that survival in the regime with the larger death rate implies survival in the root regime,
and a root event of positive probability separates the two; the renewal identity carries this gap
to the crown age.

## References

* [D. L. Rabosky, J. S. Mitchell and J. Chang, *Is BAMM flawed? Theoretical and practical concerns
  in the analysis of multi-rate diversification models* (section "Likelihoods of Rate-Shift
  Models", subsection "Likelihood of Rate Shifts under MEA", equations (1)–(3), Table
  2)](https://doi.org/10.1093/sysbio/syx037), Systematic Biology (2017).
* S. Nee, R. M. May and P. H. Harvey, *The reconstructed evolutionary process*, Philosophical
  Transactions of the Royal Society B (1994).
-/

@[expose] public section

namespace WantedExt.Biology.CrownSurvivalConditioningWanted

open MeasureTheory Set Filter
open WantedExt.Biology.RateShiftBirthDeathWanted
open scoped unitInterval NNReal

/-- A finite planar descendant tree with extant tips, observed speciations, and specified
regime shifts. Ages are measured backward from the present; a shift changes the regime
on its younger side. -/
inductive AugmentedTree (Regime : Type*) where
  | tip
  | shift (age : ℝ) (regime : Regime) (child : AugmentedTree Regime)
  | speciation (age : ℝ) (left right : AugmentedTree Regime)

/-- Event ages lie between the present and the age at the older end of their branch. -/
def AugmentedTree.Valid {Regime : Type*} : AugmentedTree Regime → ℝ → Prop
  | .tip, t => 0 ≤ t
  | .shift a _ child, t => 0 ≤ a ∧ a ≤ t ∧ child.Valid a
  | .speciation a left right, t =>
      0 ≤ a ∧ a ≤ t ∧ left.Valid a ∧ right.Valid a

/-- **Augmented tree likelihood.** Branchwise likelihood assembled from a supplied function `B i a
t`, in the wanted statement a unit-terminal backward solution, from younger age `a` to older age
`t`. Tips have likelihood `1` (complete sampling), shifts pass the boundary likelihood to the
new regime, and speciations multiply the two daughter likelihoods by the birth rate of the
parent regime. -/
noncomputable def AugmentedTree.likelihood {Regime : Type*} (birth : Regime → ℝ≥0)
    (B : Regime → ℝ → ℝ → ℝ) : AugmentedTree Regime → Regime → ℝ → ℝ
  | .tip, i, t => B i 0 t
  | .shift a j child, i, t => B i a t * child.likelihood birth B j a
  | .speciation a left right, i, t =>
      B i a t * birth i * left.likelihood birth B i a * right.likelihood birth B i a

/-- A reconstructed crown tree starts with two daughter lineages in its root regime. -/
structure CrownHistory (Regime : Type*) where
  rootRegime : Regime
  crownAge : ℝ
  left : AugmentedTree Regime
  right : AugmentedTree Regime

def CrownHistory.Valid {Regime : Type*} (h : CrownHistory Regime) : Prop :=
  0 ≤ h.crownAge ∧ h.left.Valid h.crownAge ∧ h.right.Valid h.crownAge

/-- **Crown history likelihood.** Unconditioned likelihood, including the speciation factor at the
crown node. -/
noncomputable def CrownHistory.likelihood {Regime : Type*} (birth : Regime → ℝ≥0)
    (B : Regime → ℝ → ℝ → ℝ) (h : CrownHistory Regime) : ℝ :=
  birth h.rootRegime * h.left.likelihood birth B h.rootRegime h.crownAge *
    h.right.likelihood birth B h.rootRegime h.crownAge

/-- The survival divisor of a crown history, `(1 - E_R(t₀))²`: `E_R(t₀)` is the probability
that a lineage started in the root regime at the crown age leaves no sampled descendant under
complete sampling (`f = 1`), with the rates, the background shift rate and the shift law
fixed. -/
noncomputable def survivalDivisor {Regime : Type*} [MeasurableSpace Regime]
    (ν : Measure Regime) (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (h : CrownHistory Regime) : ℝ :=
  (1 - E ν birth death η 1 h.rootRegime h.crownAge) ^ 2

/-- Force a shift to `j` at age `a` on one continuing lineage. Before `a`, at a birth the
first daughter continues this lineage and the second starts an ordinary independent subtree.
If the continuing lineage dies before `a`, its side descendants can still survive. At the
forced shift, fresh descendant noise supplies the ordinary process in regime `j`. The outer
`none` means unresolved; `some none` means resolved extinction under complete sampling. -/
noncomputable def truncatedForcedShiftSample {Regime : Type*}
    (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval) (u : Noise Regime)
    (a : ℝ) (j : Regime) : ℕ → ℕ → Regime → ℝ → Option Sample
  | 0, _, _, _ => none
  | d + 1, v, i, t =>
      let r : ℝ := birth i + death i + η
      let w := -Real.log (u v).1 / r
      if r = 0 ∨ t - a < w then
        (truncatedSample birth death η f u d (2 * v + 1) j a).map markShift
      else if ((u v).2.1 : ℝ) < (birth i : ℝ) / r then
        match truncatedForcedShiftSample birth death η f u a j d (2 * v + 1) i (t - w),
          truncatedSample birth death η f u d (2 * v + 2) i (t - w) with
        | some l, some r => some (joinSamples (t - w) l r)
        | _, _ => none
      else if ((u v).2.1 : ℝ) < ((birth i : ℝ) + death i) / r then some none
      else (truncatedForcedShiftSample birth death η f u a j d
        (2 * v + 1) (u v).2.2.2 (t - w)).map markShift

/-- The resolved genealogy with one forced shift; unresolved noise defaults to empty.
The wanted comparison includes almost-sure resolution, making this a null-set convention. -/
noncomputable def forcedShiftGenealogy {Regime : Type*} (birth death : Regime → ℝ≥0)
    (η : ℝ≥0) (f : unitInterval) (i j : Regime) (t a : ℝ) (u : Noise Regime) : Sample := by
  classical
  exact if h : ∃ g : Sample, ∃ d,
      truncatedForcedShiftSample birth death η f u a j d 0 i t = some g then
    h.choose else none

/-- Probability that the crown lineage with the forced shift has an extant descendant. -/
noncomputable def forcedShiftSurvival {Regime : Type*} [MeasurableSpace Regime]
    (ν : Measure Regime) (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (i j : Regime) (t a : ℝ) : ℝ :=
  (noiseLaw ν {u | forcedShiftGenealogy birth death η 1 i j t a u ≠ none}).toReal

/-- Probability that both independent crown lineages survive when only the first has the
specified forced shift. The second follows the ordinary root-regime process. -/
noncomputable def forcedShiftCrownSurvival {Regime : Type*} [MeasurableSpace Regime]
    (ν : Measure Regime) (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (i j : Regime) (t a : ℝ) : ℝ :=
  ((noiseLaw ν).prod (noiseLaw ν)
    {u | forcedShiftGenealogy birth death η 1 i j t a u.1 ≠ none ∧
      sampledGenealogy birth death η 1 i t u.2 ≠ none}).toReal

/-- A crown history with a specified shift on its first crown lineage. -/
def singleShiftHistory {Regime : Type*} (i j : Regime) (t a : ℝ) : CrownHistory Regime :=
  ⟨i, t, .shift a j .tip, .tip⟩

section Helpers

variable {Regime : Type*}

/-! ### Subtree reindexing of the binary heap -/

/-- Heap index, in the subtree rooted at `v`, of the vertex with index `k` in a whole tree. -/
private def sub (v : ℕ) : ℕ → ℕ
  | 0 => v
  | k + 1 => if k % 2 = 0 then 2 * sub v (k / 2) + 1 else 2 * sub v (k / 2) + 2
decreasing_by all_goals omega

private lemma sub_zero (v : ℕ) : sub v 0 = v := by rw [sub]

private lemma sub_left (v k : ℕ) : sub v (2 * k + 1) = 2 * sub v k + 1 := by
  rw [sub]; simp

private lemma sub_right (v k : ℕ) : sub v (2 * k + 2) = 2 * sub v k + 2 := by
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, sub]
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [h1, h2]

private lemma le_sub (v : ℕ) : ∀ k, v ≤ sub v k
  | 0 => by rw [sub_zero]
  | k + 1 => by
    rw [sub]
    have := le_sub v (k / 2)
    split_ifs <;> omega
decreasing_by omega

private lemma sub_succ_gt (v k : ℕ) : v < sub v (k + 1) := by
  rw [sub]
  have := le_sub v (k / 2)
  split_ifs <;> omega

private lemma sub_injective (v : ℕ) : Function.Injective (sub v) := by
  intro k k' h
  induction k using Nat.strong_induction_on generalizing k' with
  | _ k ih =>
    rcases k with _ | k <;> rcases k' with _ | k'
    · rfl
    · exact absurd h (by rw [sub_zero]; exact (sub_succ_gt v k').ne)
    · exact absurd h (by rw [sub_zero]; exact (sub_succ_gt v k).ne')
    · rw [sub, sub] at h
      have hk := ih (k / 2) (by omega)
      split_ifs at h with h1 h2 h2 <;> try omega
      · have := hk (k' := k' / 2) (by omega); omega
      · have := hk (k' := k' / 2) (by omega); omega

/-! ### Structural facts about the truncated recursions -/


private lemma truncatedSample_succ (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval)
    (u : Noise Regime) (d v : ℕ) (i : Regime) (t : ℝ) :
    truncatedSample birth death η f u (d + 1) v i t =
      if ((birth i : ℝ) + death i + η) = 0 ∨
          t < -Real.log (u v).1 / ((birth i : ℝ) + death i + η) then
        some (if ((u v).2.2.1 : ℝ) < f then some (true, []) else none)
      else if ((u v).2.1 : ℝ) < (birth i : ℝ) / ((birth i : ℝ) + death i + η) then
        match truncatedSample birth death η f u d (2 * v + 1) i
            (t - -Real.log (u v).1 / ((birth i : ℝ) + death i + η)),
          truncatedSample birth death η f u d (2 * v + 2) i
            (t - -Real.log (u v).1 / ((birth i : ℝ) + death i + η)) with
        | some l, some r =>
          some (joinSamples (t - -Real.log (u v).1 / ((birth i : ℝ) + death i + η)) l r)
        | _, _ => none
      else if ((u v).2.1 : ℝ) < ((birth i : ℝ) + death i) / ((birth i : ℝ) + death i + η) then
        some none
      else (truncatedSample birth death η f u d (2 * v + 1) (u v).2.2.2
        (t - -Real.log (u v).1 / ((birth i : ℝ) + death i + η))).map markShift := rfl

/-- Subtree reindexing: the recursion from vertex `sub v k` reads the same noise as the
recursion from `k` on the reindexed noise. -/
private lemma truncatedSample_sub (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval)
    (u : Noise Regime) (v : ℕ) :
    ∀ d k i t, truncatedSample birth death η f u d (sub v k) i t =
      truncatedSample birth death η f (fun n => u (sub v n)) d k i t := by
  intro d
  induction d with
  | zero => intro k i t; rfl
  | succ d ih =>
    intro k i t
    rw [truncatedSample_succ, truncatedSample_succ, ← sub_left, ← sub_right, ih, ih, ih]

private lemma truncatedSample_mono {birth death : Regime → ℝ≥0} {η : ℝ≥0} {f : unitInterval}
    {u : Noise Regime} : ∀ {d v i t g}, truncatedSample birth death η f u d v i t = some g →
      truncatedSample birth death η f u (d + 1) v i t = some g := by
  intro d
  induction d with
  | zero => intro v i t g h; simp [truncatedSample] at h
  | succ d ih =>
    intro v i t g h
    rw [truncatedSample_succ] at h ⊢
    set r : ℝ := (birth i : ℝ) + death i + η
    set τ : ℝ := t - -Real.log (u v).1 / r
    by_cases h1 : r = 0 ∨ t < -Real.log (u v).1 / r
    · simp only [h1, ↓reduceIte] at h ⊢; exact h
    simp only [h1, ↓reduceIte] at h ⊢
    by_cases h2 : ((u v).2.1 : ℝ) < (birth i : ℝ) / r
    · simp only [h2, ↓reduceIte] at h ⊢
      rcases hl : truncatedSample birth death η f u d (2 * v + 1) i τ with _ | l
      · rw [hl] at h; simp at h
      rcases hr : truncatedSample birth death η f u d (2 * v + 2) i τ with _ | r'
      · rw [hl, hr] at h; simp at h
      rw [hl, hr] at h; rw [ih hl, ih hr]; exact h
    simp only [h2, ↓reduceIte] at h ⊢
    by_cases h3 : ((u v).2.1 : ℝ) < ((birth i : ℝ) + death i) / r
    · simp only [h3, ↓reduceIte] at h ⊢; exact h
    simp only [h3, ↓reduceIte] at h ⊢
    rcases hc : truncatedSample birth death η f u d (2 * v + 1) (u v).2.2.2 τ with _ | c
    · rw [hc] at h; simp at h
    · rw [hc] at h; rw [ih hc]; exact h

private lemma truncatedSample_mono_le {birth death : Regime → ℝ≥0} {η : ℝ≥0} {f : unitInterval}
    {u : Noise Regime} {d d' v i t g} (hdd : d ≤ d')
    (h : truncatedSample birth death η f u d v i t = some g) :
    truncatedSample birth death η f u d' v i t = some g := by
  induction hdd with
  | refl => exact h
  | step _ ih => exact truncatedSample_mono ih

private lemma truncatedForcedShiftSample_succ (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (f : unitInterval)
    (u : Noise Regime) (a : ℝ) (j : Regime) (d v : ℕ) (i : Regime) (t : ℝ) :
    truncatedForcedShiftSample birth death η f u a j (d + 1) v i t =
      if ((birth i : ℝ) + death i + η) = 0 ∨
          t - a < -Real.log (u v).1 / ((birth i : ℝ) + death i + η) then
        (truncatedSample birth death η f u d (2 * v + 1) j a).map markShift
      else if ((u v).2.1 : ℝ) < (birth i : ℝ) / ((birth i : ℝ) + death i + η) then
        match truncatedForcedShiftSample birth death η f u a j d (2 * v + 1) i
            (t - -Real.log (u v).1 / ((birth i : ℝ) + death i + η)),
          truncatedSample birth death η f u d (2 * v + 2) i
            (t - -Real.log (u v).1 / ((birth i : ℝ) + death i + η)) with
        | some l, some r =>
          some (joinSamples (t - -Real.log (u v).1 / ((birth i : ℝ) + death i + η)) l r)
        | _, _ => none
      else if ((u v).2.1 : ℝ) < ((birth i : ℝ) + death i) / ((birth i : ℝ) + death i + η) then
        some none
      else (truncatedForcedShiftSample birth death η f u a j d (2 * v + 1) (u v).2.2.2
        (t - -Real.log (u v).1 / ((birth i : ℝ) + death i + η))).map markShift := rfl

private lemma truncatedForcedShiftSample_sub (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (f : unitInterval)
    (u : Noise Regime) (a : ℝ) (j : Regime) (v : ℕ) :
    ∀ d k i t, truncatedForcedShiftSample birth death η f u a j d (sub v k) i t =
      truncatedForcedShiftSample birth death η f (fun n => u (sub v n)) a j d k i t := by
  intro d
  induction d with
  | zero => intro k i t; rfl
  | succ d ih =>
    intro k i t
    rw [truncatedForcedShiftSample_succ, truncatedForcedShiftSample_succ, ← sub_left,
      ← sub_right, ih, ih, truncatedSample_sub, truncatedSample_sub]

private lemma truncatedForcedShiftSample_mono {birth death : Regime → ℝ≥0} {η : ℝ≥0}
    {f : unitInterval} {u : Noise Regime} {a : ℝ} {j : Regime} :
    ∀ {d v i t g}, truncatedForcedShiftSample birth death η f u a j d v i t = some g →
      truncatedForcedShiftSample birth death η f u a j (d + 1) v i t = some g := by
  intro d
  induction d with
  | zero => intro v i t g h; simp [truncatedForcedShiftSample] at h
  | succ d ih =>
    intro v i t g h
    rw [truncatedForcedShiftSample_succ] at h ⊢
    set r : ℝ := (birth i : ℝ) + death i + η
    set τ : ℝ := t - -Real.log (u v).1 / r
    by_cases h1 : r = 0 ∨ t - a < -Real.log (u v).1 / r
    · simp only [h1, ↓reduceIte] at h ⊢
      rcases hc : truncatedSample birth death η f u d (2 * v + 1) j a with _ | c
      · rw [hc] at h; simp at h
      · rw [hc] at h; rw [truncatedSample_mono hc]; exact h
    simp only [h1, ↓reduceIte] at h ⊢
    by_cases h2 : ((u v).2.1 : ℝ) < (birth i : ℝ) / r
    · simp only [h2, ↓reduceIte] at h ⊢
      rcases hl : truncatedForcedShiftSample birth death η f u a j d (2 * v + 1) i τ with _ | l
      · rw [hl] at h; simp at h
      rcases hr : truncatedSample birth death η f u d (2 * v + 2) i τ with _ | r'
      · rw [hl, hr] at h; simp at h
      rw [hl, hr] at h; rw [ih hl, truncatedSample_mono hr]; exact h
    simp only [h2, ↓reduceIte] at h ⊢
    by_cases h3 : ((u v).2.1 : ℝ) < ((birth i : ℝ) + death i) / r
    · simp only [h3, ↓reduceIte] at h ⊢; exact h
    simp only [h3, ↓reduceIte] at h ⊢
    rcases hc : truncatedForcedShiftSample birth death η f u a j d (2 * v + 1) (u v).2.2.2 τ
      with _ | c
    · rw [hc] at h; simp at h
    · rw [hc] at h; rw [ih hc]; exact h

private lemma truncatedForcedShiftSample_mono_le {birth death : Regime → ℝ≥0} {η : ℝ≥0}
    {f : unitInterval} {u : Noise Regime} {a : ℝ} {j : Regime} {d d' v i t g} (hdd : d ≤ d')
    (h : truncatedForcedShiftSample birth death η f u a j d v i t = some g) :
    truncatedForcedShiftSample birth death η f u a j d' v i t = some g := by
  induction hdd with
  | refl => exact h
  | step _ ih => exact truncatedForcedShiftSample_mono ih

/-- Results at two depths agree once both are resolved. -/
private lemma truncatedSample_eq_of_some {birth death : Regime → ℝ≥0} {η : ℝ≥0} {f : unitInterval}
    {u : Noise Regime} {d d' v i t g g'}
    (h : truncatedSample birth death η f u d v i t = some g)
    (h' : truncatedSample birth death η f u d' v i t = some g') : g = g' := by
  have h1 := truncatedSample_mono_le (le_max_left d d') h
  have h2 := truncatedSample_mono_le (le_max_right d d') h'
  rw [h1] at h2; exact Option.some.inj h2

private lemma truncatedForcedShiftSample_eq_of_some {birth death : Regime → ℝ≥0} {η : ℝ≥0}
    {f : unitInterval} {u : Noise Regime} {a : ℝ} {j : Regime} {d d' v i t g g'}
    (h : truncatedForcedShiftSample birth death η f u a j d v i t = some g)
    (h' : truncatedForcedShiftSample birth death η f u a j d' v i t = some g') : g = g' := by
  have h1 := truncatedForcedShiftSample_mono_le (le_max_left d d') h
  have h2 := truncatedForcedShiftSample_mono_le (le_max_right d d') h'
  rw [h1] at h2; exact Option.some.inj h2

private lemma sampledGenealogy_ne_none_iff (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval)
    (i : Regime) (t : ℝ) (u : Noise Regime) :
    sampledGenealogy birth death η f i t u ≠ none ↔
      ∃ d g, truncatedSample birth death η f u d 0 i t = some (some g) := by
  classical
  unfold sampledGenealogy
  split_ifs with h
  · constructor
    · intro hne
      obtain ⟨d, hd⟩ := h.choose_spec
      rcases hc : h.choose with _ | g
      · exact absurd hc hne
      · exact ⟨d, g, hc ▸ hd⟩
    · rintro ⟨d, g, hg⟩ hc
      obtain ⟨d', hd'⟩ := h.choose_spec
      have := truncatedSample_eq_of_some hg hd'
      rw [hc] at this; exact Option.some_ne_none _ this
  · simp only [ne_eq, not_true_eq_false, false_iff, not_exists]
    intro d g hg; exact h ⟨_, d, hg⟩

private lemma forcedShiftGenealogy_ne_none_iff (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (f : unitInterval) (i j : Regime) (t a : ℝ) (u : Noise Regime) :
    forcedShiftGenealogy birth death η f i j t a u ≠ none ↔
      ∃ d g, truncatedForcedShiftSample birth death η f u a j d 0 i t = some (some g) := by
  classical
  unfold forcedShiftGenealogy
  split_ifs with h
  · constructor
    · intro hne
      obtain ⟨d, hd⟩ := h.choose_spec
      rcases hc : h.choose with _ | g
      · exact absurd hc hne
      · exact ⟨d, g, hc ▸ hd⟩
    · rintro ⟨d, g, hg⟩ hc
      obtain ⟨d', hd'⟩ := h.choose_spec
      have := truncatedForcedShiftSample_eq_of_some hg hd'
      rw [hc] at this; exact Option.some_ne_none _ this
  · simp only [ne_eq, not_true_eq_false, false_iff, not_exists]
    intro d g hg; exact h ⟨_, d, hg⟩

/-! ### The root decomposition of the noise -/

/-- Which root subtree a heap vertex lies in, and its index there (`none` for the root). -/
private def heapSplit : ℕ → Option (Bool × ℕ)
  | 0 => none
  | n + 1 =>
    match heapSplit (n / 2) with
    | none => some (n % 2 = 1, 0)
    | some (b, k) => some (b, if n % 2 = 0 then 2 * k + 1 else 2 * k + 2)
decreasing_by omega

private lemma heapSplit_zero : heapSplit 0 = none := by rw [heapSplit]

private lemma heapSplit_one : heapSplit 1 = some (false, 0) := by
  rw [heapSplit, show (0 : ℕ) / 2 = 0 by rfl, heapSplit_zero]; rfl

private lemma heapSplit_two : heapSplit 2 = some (true, 0) := by
  rw [heapSplit, show (1 : ℕ) / 2 = 0 by rfl, heapSplit_zero]; rfl

private lemma heapSplit_sub_one : ∀ k, heapSplit (sub 1 k) = some (false, k)
  | 0 => by rw [sub_zero, heapSplit_one]
  | k + 1 => by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have ih := heapSplit_sub_one m
      rw [show m + m + 1 = 2 * m + 1 by ring, sub_left, heapSplit]
      have h1 : 2 * sub 1 m / 2 = sub 1 m := by omega
      have h2 : 2 * sub 1 m % 2 = 0 := by omega
      simp [h1, h2, ih]
    · have ih := heapSplit_sub_one m
      rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, sub_right, heapSplit]
      have h1 : (2 * sub 1 m + 1) / 2 = sub 1 m := by omega
      have h2 : (2 * sub 1 m + 1) % 2 = 1 := by omega
      simp [h1, h2, ih]
decreasing_by all_goals omega

private lemma heapSplit_sub_two : ∀ k, heapSplit (sub 2 k) = some (true, k)
  | 0 => by rw [sub_zero, heapSplit_two]
  | k + 1 => by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have ih := heapSplit_sub_two m
      rw [show m + m + 1 = 2 * m + 1 by ring, sub_left, heapSplit]
      have h1 : 2 * sub 2 m / 2 = sub 2 m := by omega
      have h2 : 2 * sub 2 m % 2 = 0 := by omega
      simp [h1, h2, ih]
    · have ih := heapSplit_sub_two m
      rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, sub_right, heapSplit]
      have h1 : (2 * sub 2 m + 1) / 2 = sub 2 m := by omega
      have h2 : (2 * sub 2 m + 1) % 2 = 1 := by omega
      simp [h1, h2, ih]
decreasing_by all_goals omega

/-- Every heap vertex is the root or lies in one of the two root subtrees. -/
private lemma heapSplit_spec : ∀ n, (heapSplit n = none ∧ n = 0) ∨
    (∃ k, heapSplit n = some (false, k) ∧ n = sub 1 k) ∨
    (∃ k, heapSplit n = some (true, k) ∧ n = sub 2 k)
  | 0 => Or.inl ⟨heapSplit_zero, rfl⟩
  | n + 1 => by
    have ih := heapSplit_spec (n / 2)
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · subst hm
      have h1 : (m + m) / 2 = m := by omega
      have h2 : (m + m) % 2 = 0 := by omega
      rw [h1] at ih
      rcases ih with ⟨hs, rfl⟩ | ⟨k, hs, rfl⟩ | ⟨k, hs, rfl⟩
      · right; left; exact ⟨0, by rw [heapSplit, h1, hs, h2]; rfl, by rw [sub_zero]⟩
      · right; left
        refine ⟨2 * k + 1, ?_, by rw [sub_left]; ring⟩
        rw [heapSplit, h1, hs]; simp [h2]
      · right; right
        refine ⟨2 * k + 1, ?_, by rw [sub_left]; ring⟩
        rw [heapSplit, h1, hs]; simp [h2]
    · subst hm
      have h1 : (2 * m + 1) / 2 = m := by omega
      have h2 : (2 * m + 1) % 2 = 1 := by omega
      rw [h1] at ih
      rcases ih with ⟨hs, rfl⟩ | ⟨k, hs, rfl⟩ | ⟨k, hs, rfl⟩
      · right; right; exact ⟨0, by rw [heapSplit, h1, hs, h2]; rfl, by rw [sub_zero]; rfl⟩
      · right; left
        refine ⟨2 * k + 2, ?_, by rw [sub_right]⟩
        rw [heapSplit, h1, hs]; simp [h2]
      · right; right
        refine ⟨2 * k + 2, ?_, by rw [sub_right]⟩
        rw [heapSplit, h1, hs]; simp [h2]
decreasing_by omega

/-- Reassemble a noise from the root's uniforms and the noise of its two subtrees. -/
private def assemble {X : Type*} (p : X × (ℕ → X) × (ℕ → X)) (n : ℕ) : X :=
  match heapSplit n with
  | none => p.1
  | some (false, k) => p.2.1 k
  | some (true, k) => p.2.2 k

private lemma assemble_zero {X : Type*} (p : X × (ℕ → X) × (ℕ → X)) : assemble p 0 = p.1 := by
  rw [assemble, heapSplit_zero]

private lemma assemble_sub_one {X : Type*} (p : X × (ℕ → X) × (ℕ → X)) (k : ℕ) :
    assemble p (sub 1 k) = p.2.1 k := by
  rw [assemble, heapSplit_sub_one]

private lemma assemble_sub_two {X : Type*} (p : X × (ℕ → X) × (ℕ → X)) (k : ℕ) :
    assemble p (sub 2 k) = p.2.2 k := by
  rw [assemble, heapSplit_sub_two]

private lemma measurable_assemble {X : Type*} [MeasurableSpace X] :
    Measurable (assemble : X × (ℕ → X) × (ℕ → X) → ℕ → X) := by
  refine measurable_pi_iff.mpr fun n => ?_
  unfold assemble
  rcases heapSplit n with _ | ⟨_ | _, k⟩
  · exact measurable_fst
  · exact (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  · exact (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)

/-! ### Measure preservation of the reindexings -/

/-- The law of one vertex's uniforms and fresh regime. -/
private noncomputable abbrev vertexLaw [MeasurableSpace Regime] (ν : Measure Regime) :
    Measure (unitInterval × unitInterval × unitInterval × Regime) :=
  (volume : Measure unitInterval).prod
    ((volume : Measure unitInterval).prod ((volume : Measure unitInterval).prod ν))

private lemma noiseLaw_eq [MeasurableSpace Regime] (ν : Measure Regime) :
    noiseLaw ν = Measure.infinitePi fun _ : ℕ => vertexLaw ν := rfl

private lemma measurableSet_pi_finset {X : Type*} [MeasurableSpace X] (s : Finset ℕ)
    {t : ℕ → Set X} (ht : ∀ i, MeasurableSet (t i)) : MeasurableSet (Set.pi (s : Set ℕ) t) :=
  MeasurableSet.pi s.countable_toSet fun i _ => ht i

/-- Reading the noise along an injective reindexing preserves its law. -/
private lemma measurePreserving_reindex [MeasurableSpace Regime] (ν : Measure Regime)
    [IsProbabilityMeasure ν] (g : ℕ → ℕ) (hg : Function.Injective g) :
    MeasurePreserving (fun (u : Noise Regime) n => u (g n)) (noiseLaw ν) (noiseLaw ν) := by
  have hF : Measurable (fun (u : Noise Regime) n => u (g n)) :=
    measurable_pi_iff.mpr fun n => measurable_pi_apply (g n)
  refine ⟨hF, ?_⟩
  rw [noiseLaw_eq]
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  classical
  rw [Measure.map_apply hF (measurableSet_pi_finset s ht)]
  set t' : ℕ → Set (unitInterval × unitInterval × unitInterval × Regime) :=
    fun m => {x | ∀ n ∈ s, g n = m → x ∈ t n} with ht'
  have hpre : (fun (u : Noise Regime) n => u (g n)) ⁻¹' Set.pi ↑s t =
      Set.pi ↑(s.image g) t' := by
    ext u
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.coe_image, Set.mem_image,
      ht', Set.mem_ofPred_eq]
    constructor
    · rintro h _ ⟨n, hn, rfl⟩ n' hn' hgn
      rw [hg hgn]; exact h n hn
    · intro h n hn; exact h (g n) ⟨n, hn, rfl⟩ n hn rfl
  have ht'm : ∀ m, MeasurableSet (t' m) := by
    intro m
    have : t' m = ⋂ n ∈ (s : Set ℕ), (if g n = m then t n else Set.univ) := by
      ext x; simp only [ht', Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_coe]
      refine forall₂_congr fun n _ => ?_
      by_cases h : g n = m <;> simp [h]
    rw [this]
    refine MeasurableSet.biInter s.countable_toSet fun n _ => ?_
    by_cases h : g n = m
    · simp only [h, ↓reduceIte]; exact ht n
    · simp only [h, ↓reduceIte]; exact MeasurableSet.univ
  rw [hpre, Measure.infinitePi_pi _ (fun m _ => ht'm m),
    Finset.prod_image (fun x _ y _ h => hg h)]
  refine Finset.prod_congr rfl fun n hn => ?_
  congr 1
  ext x
  simp only [ht', Set.mem_ofPred_eq]
  constructor
  · intro h; exact h n hn rfl
  · intro h n' _ hgn; rw [hg hgn]; exact h

/-- The noise is the root's uniforms together with two independent subtree noises. -/
private lemma measurePreserving_assemble [MeasurableSpace Regime] (ν : Measure Regime)
    [IsProbabilityMeasure ν] :
    MeasurePreserving (assemble : (unitInterval × unitInterval × unitInterval × Regime) ×
        Noise Regime × Noise Regime → Noise Regime)
      ((vertexLaw ν).prod ((noiseLaw ν).prod (noiseLaw ν))) (noiseLaw ν) := by
  refine ⟨measurable_assemble, ?_⟩
  rw [noiseLaw_eq]
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  classical
  rw [Measure.map_apply measurable_assemble (measurableSet_pi_finset s ht)]
  set sL := s.preimage (sub 1) ((sub_injective 1).injOn) with hsL
  set sR := s.preimage (sub 2) ((sub_injective 2).injOn) with hsR
  have hpre : (assemble : (unitInterval × unitInterval × unitInterval × Regime) ×
        Noise Regime × Noise Regime → Noise Regime) ⁻¹' Set.pi ↑s t =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ
        (Set.pi ↑sL (fun k => t (sub 1 k)) ×ˢ Set.pi ↑sR (fun k => t (sub 2 k))) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, hsL, hsR,
      Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun k hk => ?_, fun k hk => ?_⟩
      · split_ifs with h0
        · have := h 0 h0; rwa [assemble_zero] at this
        · trivial
      · have := h _ hk; rwa [assemble_sub_one] at this
      · have := h _ hk; rwa [assemble_sub_two] at this
    · rintro ⟨h0, hl, hr⟩ n hn
      rcases heapSplit_spec n with ⟨_, rfl⟩ | ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
      · rw [assemble_zero]; simpa [hn] using h0
      · rw [assemble_sub_one]; exact hl k hn
      · rw [assemble_sub_two]; exact hr k hn
  rw [hpre, Measure.prod_prod, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun k _ => ht _), Measure.infinitePi_pi _ (fun k _ => ht _)]
  have e0 : (vertexLaw ν) (if 0 ∈ s then t 0 else Set.univ) =
      ∏ n ∈ s, (if n = 0 then vertexLaw ν (t n) else 1) := by
    rw [Finset.prod_ite_eq']; split_ifs <;> simp
  have e1 : ∏ k ∈ sL, vertexLaw ν (t (sub 1 k)) =
      ∏ n ∈ s, (if n ∈ Set.range (sub 1) then vertexLaw ν (t n) else 1) := by
    rw [hsL, ← Finset.prod_preimage (sub 1) s ((sub_injective 1).injOn) _
      (fun n _ hn => ite_eq_right hn)]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [ite_eq_left (Set.mem_range_self k)]
  have e2 : ∏ k ∈ sR, vertexLaw ν (t (sub 2 k)) =
      ∏ n ∈ s, (if n ∈ Set.range (sub 2) then vertexLaw ν (t n) else 1) := by
    rw [hsR, ← Finset.prod_preimage (sub 2) s ((sub_injective 2).injOn) _
      (fun n _ hn => ite_eq_right hn)]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [ite_eq_left (Set.mem_range_self k)]
  rw [e0, e1, e2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun n _ => ?_
  rcases heapSplit_spec n with ⟨_, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · have h1 : (0 : ℕ) ∉ Set.range (sub 1) := by
      rintro ⟨k, hk⟩; have := le_sub 1 k; omega
    have h2 : (0 : ℕ) ∉ Set.range (sub 2) := by
      rintro ⟨k, hk⟩; have := le_sub 2 k; omega
    simp [h1, h2]
  · have h0 : sub 1 k ≠ 0 := by have := le_sub 1 k; omega
    have h2 : sub 1 k ∉ Set.range (sub 2) := by
      rintro ⟨k', hk'⟩; have := heapSplit_sub_two k'; rw [hk', hk] at this; simp at this
    simp [h0, h2]
  · have h0 : sub 2 k ≠ 0 := by have := le_sub 2 k; omega
    have h1 : sub 2 k ∉ Set.range (sub 1) := by
      rintro ⟨k', hk'⟩; have := heapSplit_sub_one k'; rw [hk', hk] at this; simp at this
    simp [h0, h1]

/-! ### Resolution and survival events, and their measurability -/

section Events

variable (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval)

/-- The ordinary recursion is resolved at depth `d` from vertex `v`. -/
private def resSet (d v : ℕ) : Set (Noise Regime × Regime × ℝ) :=
  {p | ∃ g, truncatedSample birth death η f p.1 d v p.2.1 p.2.2 = some g}

/-- The ordinary recursion is resolved at depth `d` from `v` with a sampled descendant. -/
private def survSet (d v : ℕ) : Set (Noise Regime × Regime × ℝ) :=
  {p | ∃ g, truncatedSample birth death η f p.1 d v p.2.1 p.2.2 = some (some g)}

private lemma joinSamples_isSome {a : ℝ} {l r : Sample} :
    (∃ g, joinSamples a l r = some g) ↔ (∃ g, l = some g) ∨ (∃ g, r = some g) := by
  rcases l with _ | l <;> rcases r with _ | r <;> simp [joinSamples]

private lemma markShift_isSome {s : Sample} : (∃ g, markShift s = some g) ↔ ∃ g, s = some g := by
  rcases s with _ | s <;> simp [markShift]

variable {birth death η f}

private lemma mem_resSet_succ (d v : ℕ) (p : Noise Regime × Regime × ℝ) :
    p ∈ resSet birth death η f (d + 1) v ↔
      (((birth p.2.1 : ℝ) + death p.2.1 + η) = 0 ∨
          p.2.2 < -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∨
      (¬(((birth p.2.1 : ℝ) + death p.2.1 + η) = 0 ∨
          p.2.2 < -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∧
        ((((p.1 v).2.1 : ℝ) < (birth p.2.1 : ℝ) / ((birth p.2.1 : ℝ) + death p.2.1 + η) ∧
          (p.1, p.2.1, p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∈
            resSet birth death η f d (2 * v + 1) ∧
          (p.1, p.2.1, p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∈
            resSet birth death η f d (2 * v + 2)) ∨
         (¬((p.1 v).2.1 : ℝ) < (birth p.2.1 : ℝ) / ((birth p.2.1 : ℝ) + death p.2.1 + η) ∧
          (((p.1 v).2.1 : ℝ) < ((birth p.2.1 : ℝ) + death p.2.1) /
              ((birth p.2.1 : ℝ) + death p.2.1 + η) ∨
           (p.1, (p.1 v).2.2.2,
              p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∈
            resSet birth death η f d (2 * v + 1))))) := by
  obtain ⟨u, i, t⟩ := p
  simp only [resSet, Set.mem_ofPred_eq, truncatedSample_succ]
  set r : ℝ := (birth i : ℝ) + death i + η
  set τ : ℝ := t - -Real.log (u v).1 / r
  by_cases h1 : r = 0 ∨ t < -Real.log (u v).1 / r
  · simp [h1]
  simp only [h1, ↓reduceIte, false_or, not_false_eq_true, true_and]
  by_cases h2 : ((u v).2.1 : ℝ) < (birth i : ℝ) / r
  · simp only [h2, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
    rcases hl : truncatedSample birth death η f u d (2 * v + 1) i τ with _ | l <;>
      rcases hr : truncatedSample birth death η f u d (2 * v + 2) i τ with _ | r' <;> simp
  simp only [h2, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]
  by_cases h3 : ((u v).2.1 : ℝ) < ((birth i : ℝ) + death i) / r
  · simp [h3]
  simp only [h3, ↓reduceIte, false_or]
  rcases truncatedSample birth death η f u d (2 * v + 1) (u v).2.2.2 τ with _ | c <;> simp

private lemma mem_survSet_succ (d v : ℕ) (p : Noise Regime × Regime × ℝ) :
    p ∈ survSet birth death η f (d + 1) v ↔
      ((((birth p.2.1 : ℝ) + death p.2.1 + η) = 0 ∨
          p.2.2 < -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∧
        ((p.1 v).2.2.1 : ℝ) < f) ∨
      (¬(((birth p.2.1 : ℝ) + death p.2.1 + η) = 0 ∨
          p.2.2 < -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∧
        ((((p.1 v).2.1 : ℝ) < (birth p.2.1 : ℝ) / ((birth p.2.1 : ℝ) + death p.2.1 + η) ∧
          (p.1, p.2.1, p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∈
            resSet birth death η f d (2 * v + 1) ∧
          (p.1, p.2.1, p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∈
            resSet birth death η f d (2 * v + 2) ∧
          ((p.1, p.2.1, p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∈
            survSet birth death η f d (2 * v + 1) ∨
           (p.1, p.2.1, p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∈
            survSet birth death η f d (2 * v + 2))) ∨
         (¬((p.1 v).2.1 : ℝ) < (birth p.2.1 : ℝ) / ((birth p.2.1 : ℝ) + death p.2.1 + η) ∧
          ¬((p.1 v).2.1 : ℝ) < ((birth p.2.1 : ℝ) + death p.2.1) /
              ((birth p.2.1 : ℝ) + death p.2.1 + η) ∧
           (p.1, (p.1 v).2.2.2,
              p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∈
            survSet birth death η f d (2 * v + 1)))) := by
  obtain ⟨u, i, t⟩ := p
  simp only [resSet, survSet, Set.mem_ofPred_eq, truncatedSample_succ]
  set r : ℝ := (birth i : ℝ) + death i + η
  set τ : ℝ := t - -Real.log (u v).1 / r
  by_cases h1 : r = 0 ∨ t < -Real.log (u v).1 / r
  · simp only [h1, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
    split_ifs <;> simp [*]
  simp only [h1, ↓reduceIte, false_and, false_or, not_false_eq_true, true_and]
  by_cases h2 : ((u v).2.1 : ℝ) < (birth i : ℝ) / r
  · simp only [h2, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
    rcases hl : truncatedSample birth death η f u d (2 * v + 1) i τ with _ | l <;>
      rcases hr : truncatedSample birth death η f u d (2 * v + 2) i τ with _ | r' <;>
      simp only [reduceCtorEq, exists_false, false_and, and_false, Option.some.injEq,
        exists_eq', true_and]
    rcases l with _ | l <;> rcases r' with _ | r' <;> simp [joinSamples]
  simp only [h2, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]
  by_cases h3 : ((u v).2.1 : ℝ) < ((birth i : ℝ) + death i) / r
  · simp [h3]
  simp only [h3, ↓reduceIte, not_false_eq_true, true_and]
  rcases truncatedSample birth death η f u d (2 * v + 1) (u v).2.2.2 τ with _ | c
  · simp
  · rcases c with _ | c <;> simp [markShift]

private lemma measurableSet_res_surv [MeasurableSpace Regime] (hbirth : Measurable birth)
    (hdeath : Measurable death) :
    ∀ d v, MeasurableSet (resSet birth death η f d v) ∧
      MeasurableSet (survSet birth death η f d v) := by
  intro d
  induction d with
  | zero => intro v; simp [resSet, survSet, truncatedSample]
  | succ d ih =>
    intro v
    have hR : Measurable fun p : Noise Regime × Regime × ℝ =>
        (birth p.2.1 : ℝ) + death p.2.1 + η :=
      ((measurable_coe_nnreal_real.comp (hbirth.comp measurable_snd.fst)).add
        (measurable_coe_nnreal_real.comp (hdeath.comp measurable_snd.fst))).add_const _
    have hP : Measurable fun p : Noise Regime × Regime × ℝ => p.1 v :=
      (measurable_pi_apply v).comp measurable_fst
    have hU : Measurable fun p : Noise Regime × Regime × ℝ => ((p.1 v).1 : ℝ) :=
      measurable_subtype_coe.comp hP.fst
    have hV : Measurable fun p : Noise Regime × Regime × ℝ => ((p.1 v).2.1 : ℝ) :=
      measurable_subtype_coe.comp hP.snd.fst
    have hT : Measurable fun p : Noise Regime × Regime × ℝ => ((p.1 v).2.2.1 : ℝ) :=
      measurable_subtype_coe.comp hP.snd.snd.fst
    have hW : Measurable fun p : Noise Regime × Regime × ℝ =>
        -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η) :=
      (Real.measurable_log.comp hU).neg.div hR
    have hF : Measurable fun p : Noise Regime × Regime × ℝ =>
        (p.1, p.2.1, p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) :=
      measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.sub hW))
    have hG : Measurable fun p : Noise Regime × Regime × ℝ =>
        (p.1, (p.1 v).2.2.2,
          p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) :=
      measurable_fst.prodMk (hP.snd.snd.snd.prodMk (measurable_snd.snd.sub hW))
    have htip : Measurable fun p : Noise Regime × Regime × ℝ =>
        ((birth p.2.1 : ℝ) + death p.2.1 + η) = 0 ∨
          p.2.2 < -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η) :=
      (measurableSet_setOfPred.mp (measurableSet_eq_fun hR measurable_const)).or
        (measurableSet_setOfPred.mp (measurableSet_lt measurable_snd.snd hW))
    have hB : Measurable fun p : Noise Regime × Regime × ℝ =>
        ((p.1 v).2.1 : ℝ) < (birth p.2.1 : ℝ) / ((birth p.2.1 : ℝ) + death p.2.1 + η) :=
      measurableSet_setOfPred.mp (measurableSet_lt hV
        ((measurable_coe_nnreal_real.comp (hbirth.comp measurable_snd.fst)).div hR))
    have hD : Measurable fun p : Noise Regime × Regime × ℝ =>
        ((p.1 v).2.1 : ℝ) < ((birth p.2.1 : ℝ) + death p.2.1) /
          ((birth p.2.1 : ℝ) + death p.2.1 + η) :=
      measurableSet_setOfPred.mp (measurableSet_lt hV
        (((measurable_coe_nnreal_real.comp (hbirth.comp measurable_snd.fst)).add
          (measurable_coe_nnreal_real.comp (hdeath.comp measurable_snd.fst))).div hR))
    have hTf : Measurable fun p : Noise Regime × Regime × ℝ => ((p.1 v).2.2.1 : ℝ) < f :=
      measurableSet_setOfPred.mp (measurableSet_lt hT measurable_const)
    have pre : ∀ {S : Set (Noise Regime × Regime × ℝ)} {φ : Noise Regime × Regime × ℝ →
        Noise Regime × Regime × ℝ}, Measurable φ → MeasurableSet S →
        Measurable fun p => φ p ∈ S := fun hφ hS => measurableSet_setOfPred.mp (hφ hS)
    constructor
    · rw [show resSet birth death η f (d + 1) v = {p | _} from Set.ext (mem_resSet_succ d v)]
      exact measurableSet_setOfPred.mpr (htip.or (htip.not.and
        ((hB.and ((pre hF (ih _).1).and (pre hF (ih _).1))).or
          (hB.not.and (hD.or (pre hG (ih _).1))))))
    · rw [show survSet birth death η f (d + 1) v = {p | _} from Set.ext (mem_survSet_succ d v)]
      have hbr := hB.and ((pre hF (ih (2 * v + 1)).1).and ((pre hF (ih (2 * v + 2)).1).and
        ((pre hF (ih (2 * v + 1)).2).or (pre hF (ih (2 * v + 2)).2))))
      have hsh := hB.not.and (hD.not.and (pre hG (ih (2 * v + 1)).2))
      exact measurableSet_setOfPred.mpr ((htip.and hTf).or (htip.not.and (hbr.or hsh)))

variable (birth death η f) in
/-- The forced recursion is resolved at depth `d` from vertex `v`. -/
private def fresSet (a : ℝ) (j : Regime) (d v : ℕ) : Set (Noise Regime × Regime × ℝ) :=
  {p | ∃ g, truncatedForcedShiftSample birth death η f p.1 a j d v p.2.1 p.2.2 = some g}

variable (birth death η f) in
/-- The forced recursion is resolved at depth `d` from `v` with a sampled descendant. -/
private def fsurvSet (a : ℝ) (j : Regime) (d v : ℕ) : Set (Noise Regime × Regime × ℝ) :=
  {p | ∃ g, truncatedForcedShiftSample birth death η f p.1 a j d v p.2.1 p.2.2 = some (some g)}

private lemma mem_fresSet_succ (a : ℝ) (j : Regime) (d v : ℕ) (p : Noise Regime × Regime × ℝ) :
    p ∈ fresSet birth death η f a j (d + 1) v ↔
      ((((birth p.2.1 : ℝ) + death p.2.1 + η) = 0 ∨
          p.2.2 - a < -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∧
        (p.1, j, a) ∈ resSet birth death η f d (2 * v + 1)) ∨
      (¬(((birth p.2.1 : ℝ) + death p.2.1 + η) = 0 ∨
          p.2.2 - a < -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∧
        ((((p.1 v).2.1 : ℝ) < (birth p.2.1 : ℝ) / ((birth p.2.1 : ℝ) + death p.2.1 + η) ∧
          (p.1, p.2.1, p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∈
            fresSet birth death η f a j d (2 * v + 1) ∧
          (p.1, p.2.1, p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∈
            resSet birth death η f d (2 * v + 2)) ∨
         (¬((p.1 v).2.1 : ℝ) < (birth p.2.1 : ℝ) / ((birth p.2.1 : ℝ) + death p.2.1 + η) ∧
          (((p.1 v).2.1 : ℝ) < ((birth p.2.1 : ℝ) + death p.2.1) /
              ((birth p.2.1 : ℝ) + death p.2.1 + η) ∨
           (p.1, (p.1 v).2.2.2,
              p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∈
            fresSet birth death η f a j d (2 * v + 1))))) := by
  obtain ⟨u, i, t⟩ := p
  simp only [resSet, fresSet, Set.mem_ofPred_eq, truncatedForcedShiftSample_succ]
  set r : ℝ := (birth i : ℝ) + death i + η
  set τ : ℝ := t - -Real.log (u v).1 / r
  by_cases h1 : r = 0 ∨ t - a < -Real.log (u v).1 / r
  · simp only [h1, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
    rcases truncatedSample birth death η f u d (2 * v + 1) j a with _ | c <;> simp
  simp only [h1, ↓reduceIte, false_and, false_or, not_false_eq_true, true_and]
  by_cases h2 : ((u v).2.1 : ℝ) < (birth i : ℝ) / r
  · simp only [h2, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
    rcases truncatedForcedShiftSample birth death η f u a j d (2 * v + 1) i τ with _ | l <;>
      rcases truncatedSample birth death η f u d (2 * v + 2) i τ with _ | r' <;> simp
  simp only [h2, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]
  by_cases h3 : ((u v).2.1 : ℝ) < ((birth i : ℝ) + death i) / r
  · simp [h3]
  simp only [h3, ↓reduceIte, false_or]
  rcases truncatedForcedShiftSample birth death η f u a j d (2 * v + 1) (u v).2.2.2 τ
    with _ | c <;> simp

private lemma mem_fsurvSet_succ (a : ℝ) (j : Regime) (d v : ℕ) (p : Noise Regime × Regime × ℝ) :
    p ∈ fsurvSet birth death η f a j (d + 1) v ↔
      ((((birth p.2.1 : ℝ) + death p.2.1 + η) = 0 ∨
          p.2.2 - a < -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∧
        (p.1, j, a) ∈ survSet birth death η f d (2 * v + 1)) ∨
      (¬(((birth p.2.1 : ℝ) + death p.2.1 + η) = 0 ∨
          p.2.2 - a < -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∧
        ((((p.1 v).2.1 : ℝ) < (birth p.2.1 : ℝ) / ((birth p.2.1 : ℝ) + death p.2.1 + η) ∧
          (p.1, p.2.1, p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∈
            fresSet birth death η f a j d (2 * v + 1) ∧
          (p.1, p.2.1, p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∈
            resSet birth death η f d (2 * v + 2) ∧
          ((p.1, p.2.1, p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∈
            fsurvSet birth death η f a j d (2 * v + 1) ∨
           (p.1, p.2.1, p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∈
            survSet birth death η f d (2 * v + 2))) ∨
         (¬((p.1 v).2.1 : ℝ) < (birth p.2.1 : ℝ) / ((birth p.2.1 : ℝ) + death p.2.1 + η) ∧
          ¬((p.1 v).2.1 : ℝ) < ((birth p.2.1 : ℝ) + death p.2.1) /
              ((birth p.2.1 : ℝ) + death p.2.1 + η) ∧
           (p.1, (p.1 v).2.2.2,
              p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) ∈
            fsurvSet birth death η f a j d (2 * v + 1)))) := by
  obtain ⟨u, i, t⟩ := p
  simp only [resSet, survSet, fresSet, fsurvSet, Set.mem_ofPred_eq,
    truncatedForcedShiftSample_succ]
  set r : ℝ := (birth i : ℝ) + death i + η
  set τ : ℝ := t - -Real.log (u v).1 / r
  by_cases h1 : r = 0 ∨ t - a < -Real.log (u v).1 / r
  · simp only [h1, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
    rcases truncatedSample birth death η f u d (2 * v + 1) j a with _ | c
    · simp
    · rcases c with _ | c <;> simp [markShift]
  simp only [h1, ↓reduceIte, false_and, false_or, not_false_eq_true, true_and]
  by_cases h2 : ((u v).2.1 : ℝ) < (birth i : ℝ) / r
  · simp only [h2, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
    rcases truncatedForcedShiftSample birth death η f u a j d (2 * v + 1) i τ with _ | l <;>
      rcases truncatedSample birth death η f u d (2 * v + 2) i τ with _ | r' <;>
      simp only [reduceCtorEq, exists_false, false_and, and_false, Option.some.injEq,
        exists_eq', true_and]
    rcases l with _ | l <;> rcases r' with _ | r' <;> simp [joinSamples]
  simp only [h2, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]
  by_cases h3 : ((u v).2.1 : ℝ) < ((birth i : ℝ) + death i) / r
  · simp [h3]
  simp only [h3, ↓reduceIte, not_false_eq_true, true_and]
  rcases truncatedForcedShiftSample birth death η f u a j d (2 * v + 1) (u v).2.2.2 τ with _ | c
  · simp
  · rcases c with _ | c <;> simp [markShift]

private lemma measurableSet_fres_fsurv [MeasurableSpace Regime] (hbirth : Measurable birth)
    (hdeath : Measurable death) (a : ℝ) (j : Regime) :
    ∀ d v, MeasurableSet (fresSet birth death η f a j d v) ∧
      MeasurableSet (fsurvSet birth death η f a j d v) := by
  intro d
  induction d with
  | zero => intro v; simp [fresSet, fsurvSet, truncatedForcedShiftSample]
  | succ d ih =>
    intro v
    have hR : Measurable fun p : Noise Regime × Regime × ℝ =>
        (birth p.2.1 : ℝ) + death p.2.1 + η :=
      ((measurable_coe_nnreal_real.comp (hbirth.comp measurable_snd.fst)).add
        (measurable_coe_nnreal_real.comp (hdeath.comp measurable_snd.fst))).add_const _
    have hP : Measurable fun p : Noise Regime × Regime × ℝ => p.1 v :=
      (measurable_pi_apply v).comp measurable_fst
    have hU : Measurable fun p : Noise Regime × Regime × ℝ => ((p.1 v).1 : ℝ) :=
      measurable_subtype_coe.comp hP.fst
    have hV : Measurable fun p : Noise Regime × Regime × ℝ => ((p.1 v).2.1 : ℝ) :=
      measurable_subtype_coe.comp hP.snd.fst
    have hW : Measurable fun p : Noise Regime × Regime × ℝ =>
        -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η) :=
      (Real.measurable_log.comp hU).neg.div hR
    have hF : Measurable fun p : Noise Regime × Regime × ℝ =>
        (p.1, p.2.1, p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) :=
      measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.sub hW))
    have hG : Measurable fun p : Noise Regime × Regime × ℝ =>
        (p.1, (p.1 v).2.2.2,
          p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) :=
      measurable_fst.prodMk (hP.snd.snd.snd.prodMk (measurable_snd.snd.sub hW))
    have hJ : Measurable fun p : Noise Regime × Regime × ℝ => (p.1, j, a) :=
      measurable_fst.prodMk measurable_const
    have hcross : Measurable fun p : Noise Regime × Regime × ℝ =>
        ((birth p.2.1 : ℝ) + death p.2.1 + η) = 0 ∨
          p.2.2 - a < -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η) :=
      (measurableSet_setOfPred.mp (measurableSet_eq_fun hR measurable_const)).or
        (measurableSet_setOfPred.mp (measurableSet_lt (measurable_snd.snd.sub_const a) hW))
    have hB : Measurable fun p : Noise Regime × Regime × ℝ =>
        ((p.1 v).2.1 : ℝ) < (birth p.2.1 : ℝ) / ((birth p.2.1 : ℝ) + death p.2.1 + η) :=
      measurableSet_setOfPred.mp (measurableSet_lt hV
        ((measurable_coe_nnreal_real.comp (hbirth.comp measurable_snd.fst)).div hR))
    have hD : Measurable fun p : Noise Regime × Regime × ℝ =>
        ((p.1 v).2.1 : ℝ) < ((birth p.2.1 : ℝ) + death p.2.1) /
          ((birth p.2.1 : ℝ) + death p.2.1 + η) :=
      measurableSet_setOfPred.mp (measurableSet_lt hV
        (((measurable_coe_nnreal_real.comp (hbirth.comp measurable_snd.fst)).add
          (measurable_coe_nnreal_real.comp (hdeath.comp measurable_snd.fst))).div hR))
    have pre : ∀ {S : Set (Noise Regime × Regime × ℝ)} {φ : Noise Regime × Regime × ℝ →
        Noise Regime × Regime × ℝ}, Measurable φ → MeasurableSet S →
        Measurable fun p => φ p ∈ S := fun hφ hS => measurableSet_setOfPred.mp (hφ hS)
    have ho := measurableSet_res_surv (η := η) (f := f) hbirth hdeath d
    constructor
    · rw [show fresSet birth death η f a j (d + 1) v = {p | _} from
        Set.ext (mem_fresSet_succ a j d v)]
      have hbr := hB.and ((pre hF (ih (2 * v + 1)).1).and (pre hF (ho (2 * v + 2)).1))
      have hsh := hB.not.and (hD.or (pre hG (ih (2 * v + 1)).1))
      exact measurableSet_setOfPred.mpr ((hcross.and (pre hJ (ho (2 * v + 1)).1)).or
        (hcross.not.and (hbr.or hsh)))
    · rw [show fsurvSet birth death η f a j (d + 1) v = {p | _} from
        Set.ext (mem_fsurvSet_succ a j d v)]
      have hbr := hB.and ((pre hF (ih (2 * v + 1)).1).and ((pre hF (ho (2 * v + 2)).1).and
        ((pre hF (ih (2 * v + 1)).2).or (pre hF (ho (2 * v + 2)).2))))
      have hsh := hB.not.and (hD.not.and (pre hG (ih (2 * v + 1)).2))
      exact measurableSet_setOfPred.mpr ((hcross.and (pre hJ (ho (2 * v + 1)).2)).or
        (hcross.not.and (hbr.or hsh)))

end Events

/-! ### Pathwise facts: shorter horizons, forced resolution, and the regime coupling -/

section Pathwise

variable {birth death : Regime → ℝ≥0} {η : ℝ≥0} {f : unitInterval} {u : Noise Regime}

/-- Resolution survives shortening the horizon. -/
private lemma truncatedSample_res_anti : ∀ {d v i t t' g}, t' ≤ t →
    truncatedSample birth death η f u d v i t = some g →
    ∃ g', truncatedSample birth death η f u d v i t' = some g' := by
  intro d
  induction d with
  | zero => intro v i t t' g _ h; simp [truncatedSample] at h
  | succ d ih =>
    intro v i t t' g htt h
    rw [truncatedSample_succ] at h ⊢
    set r : ℝ := (birth i : ℝ) + death i + η
    set w : ℝ := -Real.log (u v).1 / r
    by_cases h1' : r = 0 ∨ t' < w
    · simp [h1']
    have h1 : ¬(r = 0 ∨ t < w) := by
      simp only [not_or, not_lt] at h1' ⊢; exact ⟨h1'.1, le_trans h1'.2 htt⟩
    simp only [h1, h1', ↓reduceIte] at h ⊢
    have hτ : t' - w ≤ t - w := by linarith
    split_ifs at h ⊢ with h2 h3
    · rcases hl : truncatedSample birth death η f u d (2 * v + 1) i (t - w) with _ | l
      · rw [hl] at h; simp at h
      rcases hr : truncatedSample birth death η f u d (2 * v + 2) i (t - w) with _ | r'
      · rw [hl, hr] at h; simp at h
      obtain ⟨l', hl'⟩ := ih hτ hl
      obtain ⟨r'', hr'⟩ := ih hτ hr
      rw [hl', hr']; simp
    · simp
    · rcases hc : truncatedSample birth death η f u d (2 * v + 1) (u v).2.2.2 (t - w) with _ | c
      · rw [hc] at h; simp at h
      obtain ⟨c', hc'⟩ := ih hτ hc
      rw [hc']; simp

/-- The forced recursion resolves wherever the ordinary one does, provided the fresh process
started at every vertex in the forced regime at the forced age resolves. -/
private lemma forced_res_of_res {a : ℝ} (ha : 0 ≤ a) {j : Regime}
    (hj : ∀ x, ∃ d g, truncatedSample birth death η f u d x j a = some g) :
    ∀ {d v i t g}, truncatedSample birth death η f u d v i t = some g →
      ∃ d' g', truncatedForcedShiftSample birth death η f u a j d' v i t = some g' := by
  intro d
  induction d with
  | zero => intro v i t g h; simp [truncatedSample] at h
  | succ d ih =>
    intro v i t g h
    rw [truncatedSample_succ] at h
    set r : ℝ := (birth i : ℝ) + death i + η with hrdef
    set w : ℝ := -Real.log (u v).1 / r with hwdef
    by_cases hc : r = 0 ∨ t - a < w
    · obtain ⟨d1, g1, h1⟩ := hj (2 * v + 1)
      refine ⟨d1 + 1, markShift g1, ?_⟩
      rw [truncatedForcedShiftSample_succ, ← hrdef, ← hwdef]
      simp only [hc, ↓reduceIte, h1, Option.map_some]
    have h1 : ¬(r = 0 ∨ t < w) := by
      simp only [not_or, not_lt] at hc ⊢; exact ⟨hc.1, by linarith [hc.2]⟩
    simp only [h1, ↓reduceIte] at h
    split_ifs at h with h2 h3
    · rcases hl : truncatedSample birth death η f u d (2 * v + 1) i (t - w) with _ | l
      · rw [hl] at h; simp at h
      rcases hr : truncatedSample birth death η f u d (2 * v + 2) i (t - w) with _ | r'
      · rw [hl, hr] at h; simp at h
      obtain ⟨d1, l', hl'⟩ := ih hl
      refine ⟨max d1 d + 1, joinSamples (t - w) l' r', ?_⟩
      rw [truncatedForcedShiftSample_succ, ← hrdef, ← hwdef]
      simp only [hc, h2, ↓reduceIte, truncatedForcedShiftSample_mono_le (le_max_left d1 d) hl',
        truncatedSample_mono_le (le_max_right d1 d) hr]
    · exact ⟨d + 1, none, by
        rw [truncatedForcedShiftSample_succ, ← hrdef, ← hwdef]; simp only [hc, h2, h3, ↓reduceIte]⟩
    · rcases hc' : truncatedSample birth death η f u d (2 * v + 1) (u v).2.2.2 (t - w)
        with _ | c
      · rw [hc'] at h; simp at h
      obtain ⟨d1, c', hc''⟩ := ih hc'
      refine ⟨d1 + 1, markShift c', ?_⟩
      rw [truncatedForcedShiftSample_succ, ← hrdef, ← hwdef]
      simp only [hc, h2, h3, ↓reduceIte, hc'', Option.map_some]

/-- Coupling of two regimes with the same birth rate: with the same noise, a sampled descendant
in the regime with the larger death rate forces one in the other, at any shorter horizon. -/
private lemma coupling_surv {birth death : Regime → ℝ≥0} {u : Noise Regime} {i j : Regime}
    (hb : birth i = birth j) (hd : death i < death j)
    (hG : ∀ x, ((u x).2.1 : ℝ) < 1 ∧ ((u x).2.2.1 : ℝ) < 1) :
    ∀ {d v s s'}, s' ≤ s → (u, j, s) ∈ survSet birth death 0 1 d v →
      (u, i, s') ∈ resSet birth death 0 1 d v → (u, i, s') ∈ survSet birth death 0 1 d v := by
  intro d
  induction d with
  | zero => intro v s s' _ h; simp [survSet, truncatedSample] at h
  | succ d ih =>
    intro v s s' hss hj hi
    rw [mem_survSet_succ] at hj ⊢
    rw [mem_resSet_succ] at hi
    simp only [NNReal.coe_zero, add_zero] at hj hi ⊢
    set L : ℝ := -Real.log (u v).1 with hL
    have hL0 : 0 ≤ L := by
      rw [hL, neg_nonneg]
      exact Real.log_nonpos (u v).1.2.1 (u v).1.2.2
    have hμ : (death i : ℝ) < death j := by exact_mod_cast hd
    have hμi : (0 : ℝ) ≤ death i := (death i).2
    have hlam : (0 : ℝ) ≤ birth i := (birth i).2
    rw [← hb] at hj
    have hrj : 0 < (birth i : ℝ) + death j := by linarith
    have hrij : (birth i : ℝ) + death i ≤ (birth i : ℝ) + death j := by linarith
    obtain ⟨hV1, hT1⟩ := hG v
    -- the larger regime's clock rings first
    have hw : ∀ (hri : 0 < (birth i : ℝ) + death i),
        L / ((birth i : ℝ) + death j) ≤ L / ((birth i : ℝ) + death i) := fun hri =>
      div_le_div_of_nonneg_left hL0 hri hrij
    by_cases hti : (birth i : ℝ) + death i = 0 ∨ s' < L / ((birth i : ℝ) + death i)
    · exact Or.inl ⟨hti, by exact_mod_cast hT1⟩
    right
    refine ⟨hti, ?_⟩
    simp only [not_or, not_lt] at hti
    have hri : 0 < (birth i : ℝ) + death i := lt_of_le_of_ne (by linarith) (Ne.symm hti.1)
    rcases hj with ⟨htj, _⟩ | ⟨htj, hjb | hjs⟩
    · exfalso
      have h' := htj.resolve_left hrj.ne'
      have := hw hri
      linarith [hti.2]
    · obtain ⟨hB, hl, hr, hsurv⟩ := hjb
      have hBi : ((u v).2.1 : ℝ) < (birth i : ℝ) / ((birth i : ℝ) + death i) :=
        lt_of_lt_of_le hB (div_le_div_of_nonneg_left hlam hri hrij)
      rcases hi with hti' | ⟨_, ⟨_, hil, hir⟩ | ⟨hnB, _⟩⟩
      · exact absurd hti' (by simp only [not_or, not_lt]; exact hti)
      · left
        have hτ : s' - L / ((birth i : ℝ) + death i) ≤ s - L / ((birth i : ℝ) + death j) := by
          linarith [hw hri]
        refine ⟨hBi, hil, hir, ?_⟩
        rcases hsurv with hsl | hsr
        · exact Or.inl (ih hτ hsl hil)
        · exact Or.inr (ih hτ hsr hir)
      · exact absurd hBi hnB
    · obtain ⟨_, hnD, _⟩ := hjs
      exact absurd (by rw [div_self hrj.ne']; exact hV1) hnD

end Pathwise

/-! ### Survival and resolution at some depth -/

section Limits

variable [MeasurableSpace Regime] (birth death : Regime → ℝ≥0)

/-- Survival of the ordinary process (`η = 0`, complete sampling), at some depth. -/
private def survAt (k : Regime) (s : ℝ) : Set (Noise Regime) :=
  {u | ∃ d, (u, k, s) ∈ survSet birth death 0 1 d 0}

/-- Resolution of the ordinary process, at some depth. -/
private def resAt (k : Regime) (s : ℝ) : Set (Noise Regime) :=
  {u | ∃ d, (u, k, s) ∈ resSet birth death 0 1 d 0}

/-- Survival of the forced process, at some depth. -/
private def fsurvAt (a : ℝ) (j k : Regime) (s : ℝ) : Set (Noise Regime) :=
  {u | ∃ d, (u, k, s) ∈ fsurvSet birth death 0 1 a j d 0}

/-- Resolution of the forced process, at some depth. -/
private def fresAt (a : ℝ) (j k : Regime) (s : ℝ) : Set (Noise Regime) :=
  {u | ∃ d, (u, k, s) ∈ fresSet birth death 0 1 a j d 0}

variable {birth death}

omit [MeasurableSpace Regime] in
private lemma resSet_mono {d v} {p : Noise Regime × Regime × ℝ}
    (h : p ∈ resSet birth death 0 1 d v) : ∀ {d'}, d ≤ d' → p ∈ resSet birth death 0 1 d' v :=
  fun hdd => by obtain ⟨g, hg⟩ := h; exact ⟨g, truncatedSample_mono_le hdd hg⟩

omit [MeasurableSpace Regime] in
private lemma survSet_mono {d v} {p : Noise Regime × Regime × ℝ}
    (h : p ∈ survSet birth death 0 1 d v) : ∀ {d'}, d ≤ d' → p ∈ survSet birth death 0 1 d' v :=
  fun hdd => by obtain ⟨g, hg⟩ := h; exact ⟨g, truncatedSample_mono_le hdd hg⟩

omit [MeasurableSpace Regime] in
private lemma fresSet_mono {a j d v} {p : Noise Regime × Regime × ℝ}
    (h : p ∈ fresSet birth death 0 1 a j d v) :
    ∀ {d'}, d ≤ d' → p ∈ fresSet birth death 0 1 a j d' v :=
  fun hdd => by obtain ⟨g, hg⟩ := h; exact ⟨g, truncatedForcedShiftSample_mono_le hdd hg⟩

omit [MeasurableSpace Regime] in
private lemma fsurvSet_mono {a j d v} {p : Noise Regime × Regime × ℝ}
    (h : p ∈ fsurvSet birth death 0 1 a j d v) :
    ∀ {d'}, d ≤ d' → p ∈ fsurvSet birth death 0 1 a j d' v :=
  fun hdd => by obtain ⟨g, hg⟩ := h; exact ⟨g, truncatedForcedShiftSample_mono_le hdd hg⟩

variable (hbirth : Measurable birth) (hdeath : Measurable death)
include hbirth hdeath

private lemma measurableSet_survAt_joint (k : Regime) :
    MeasurableSet {p : Noise Regime × ℝ | p.1 ∈ survAt birth death k p.2} := by
  have : {p : Noise Regime × ℝ | p.1 ∈ survAt birth death k p.2} =
      ⋃ d, (fun p : Noise Regime × ℝ => (p.1, k, p.2)) ⁻¹' survSet birth death 0 1 d 0 := by
    ext p; simp [survAt]
  rw [this]
  exact MeasurableSet.iUnion fun d => (measurable_fst.prodMk (measurable_const.prodMk
    measurable_snd)) (measurableSet_res_surv hbirth hdeath d 0).2

private lemma measurableSet_fsurvAt_joint (a : ℝ) (j k : Regime) :
    MeasurableSet {p : Noise Regime × ℝ | p.1 ∈ fsurvAt birth death a j k p.2} := by
  have : {p : Noise Regime × ℝ | p.1 ∈ fsurvAt birth death a j k p.2} =
      ⋃ d, (fun p : Noise Regime × ℝ => (p.1, k, p.2)) ⁻¹' fsurvSet birth death 0 1 a j d 0 := by
    ext p; simp [fsurvAt]
  rw [this]
  exact MeasurableSet.iUnion fun d => (measurable_fst.prodMk (measurable_const.prodMk
    measurable_snd)) (measurableSet_fres_fsurv hbirth hdeath a j d 0).2

private lemma measurableSet_survAt (k : Regime) (s : ℝ) :
    MeasurableSet (survAt birth death k s) :=
  (measurable_id.prodMk measurable_const) (measurableSet_survAt_joint hbirth hdeath k)

private lemma measurableSet_resAt (k : Regime) (s : ℝ) :
    MeasurableSet (resAt birth death k s) := by
  have : resAt birth death k s =
      ⋃ d, (fun u : Noise Regime => (u, k, s)) ⁻¹' resSet birth death 0 1 d 0 := by
    ext u; simp [resAt]
  rw [this]
  exact MeasurableSet.iUnion fun d =>
    (measurable_id.prodMk measurable_const) (measurableSet_res_surv hbirth hdeath d 0).1

private lemma measurableSet_fsurvAt (a : ℝ) (j k : Regime) (s : ℝ) :
    MeasurableSet (fsurvAt birth death a j k s) :=
  (measurable_id.prodMk measurable_const) (measurableSet_fsurvAt_joint hbirth hdeath a j k)

private lemma measurableSet_fresAt (a : ℝ) (j k : Regime) (s : ℝ) :
    MeasurableSet (fresAt birth death a j k s) := by
  have : fresAt birth death a j k s =
      ⋃ d, (fun u : Noise Regime => (u, k, s)) ⁻¹' fresSet birth death 0 1 a j d 0 := by
    ext u; simp [fresAt]
  rw [this]
  exact MeasurableSet.iUnion fun d =>
    (measurable_id.prodMk measurable_const) (measurableSet_fres_fsurv hbirth hdeath a j d 0).1


end Limits

section FirstStep

variable [MeasurableSpace Regime] {birth death : Regime → ℝ≥0}

omit [MeasurableSpace Regime] in
private lemma mem_resSet_sub {d v n} {u : Noise Regime} {k : Regime} {s : ℝ} :
    (u, k, s) ∈ resSet birth death 0 1 d (sub v n) ↔
      ((fun m => u (sub v m)), k, s) ∈ resSet birth death 0 1 d n := by
  simp only [resSet, Set.mem_ofPred_eq, truncatedSample_sub]

omit [MeasurableSpace Regime] in
private lemma mem_survSet_sub {d v n} {u : Noise Regime} {k : Regime} {s : ℝ} :
    (u, k, s) ∈ survSet birth death 0 1 d (sub v n) ↔
      ((fun m => u (sub v m)), k, s) ∈ survSet birth death 0 1 d n := by
  simp only [survSet, Set.mem_ofPred_eq, truncatedSample_sub]

omit [MeasurableSpace Regime] in
private lemma mem_fresSet_sub {a j d v n} {u : Noise Regime} {k : Regime} {s : ℝ} :
    (u, k, s) ∈ fresSet birth death 0 1 a j d (sub v n) ↔
      ((fun m => u (sub v m)), k, s) ∈ fresSet birth death 0 1 a j d n := by
  simp only [fresSet, Set.mem_ofPred_eq, truncatedForcedShiftSample_sub]

omit [MeasurableSpace Regime] in
private lemma mem_fsurvSet_sub {a j d v n} {u : Noise Regime} {k : Regime} {s : ℝ} :
    (u, k, s) ∈ fsurvSet birth death 0 1 a j d (sub v n) ↔
      ((fun m => u (sub v m)), k, s) ∈ fsurvSet birth death 0 1 a j d n := by
  simp only [fsurvSet, Set.mem_ofPred_eq, truncatedForcedShiftSample_sub]


omit [MeasurableSpace Regime] in
private lemma mem_resSet_one {d} {u : Noise Regime} {k : Regime} {s : ℝ} :
    (u, k, s) ∈ resSet birth death 0 1 d 1 ↔
      ((fun m => u (sub 1 m)), k, s) ∈ resSet birth death 0 1 d 0 := by
  rw [← mem_resSet_sub, sub_zero]

omit [MeasurableSpace Regime] in
private lemma mem_resSet_two {d} {u : Noise Regime} {k : Regime} {s : ℝ} :
    (u, k, s) ∈ resSet birth death 0 1 d 2 ↔
      ((fun m => u (sub 2 m)), k, s) ∈ resSet birth death 0 1 d 0 := by
  rw [← mem_resSet_sub, sub_zero]

omit [MeasurableSpace Regime] in
private lemma mem_survSet_one {d} {u : Noise Regime} {k : Regime} {s : ℝ} :
    (u, k, s) ∈ survSet birth death 0 1 d 1 ↔
      ((fun m => u (sub 1 m)), k, s) ∈ survSet birth death 0 1 d 0 := by
  rw [← mem_survSet_sub, sub_zero]

omit [MeasurableSpace Regime] in
private lemma mem_survSet_two {d} {u : Noise Regime} {k : Regime} {s : ℝ} :
    (u, k, s) ∈ survSet birth death 0 1 d 2 ↔
      ((fun m => u (sub 2 m)), k, s) ∈ survSet birth death 0 1 d 0 := by
  rw [← mem_survSet_sub, sub_zero]

omit [MeasurableSpace Regime] in
private lemma mem_fresSet_one {a j d} {u : Noise Regime} {k : Regime} {s : ℝ} :
    (u, k, s) ∈ fresSet birth death 0 1 a j d 1 ↔
      ((fun m => u (sub 1 m)), k, s) ∈ fresSet birth death 0 1 a j d 0 := by
  rw [← mem_fresSet_sub, sub_zero]

omit [MeasurableSpace Regime] in
private lemma mem_fsurvSet_one {a j d} {u : Noise Regime} {k : Regime} {s : ℝ} :
    (u, k, s) ∈ fsurvSet birth death 0 1 a j d 1 ↔
      ((fun m => u (sub 1 m)), k, s) ∈ fsurvSet birth death 0 1 a j d 0 := by
  rw [← mem_fsurvSet_sub, sub_zero]

omit [MeasurableSpace Regime] in
/-- First-step description of survival: the root's event, then the two subtree noises. -/
private lemma mem_survAt_iff (k : Regime) (s : ℝ) (u : Noise Regime) :
    u ∈ survAt birth death k s ↔
      (((birth k : ℝ) + death k = 0 ∨ s < -Real.log (u 0).1 / ((birth k : ℝ) + death k)) ∧
        ((u 0).2.2.1 : ℝ) < 1) ∨
      (¬((birth k : ℝ) + death k = 0 ∨ s < -Real.log (u 0).1 / ((birth k : ℝ) + death k)) ∧
        ((((u 0).2.1 : ℝ) < (birth k : ℝ) / ((birth k : ℝ) + death k) ∧
          (fun m => u (sub 1 m)) ∈ resAt birth death k
            (s - -Real.log (u 0).1 / ((birth k : ℝ) + death k)) ∧
          (fun m => u (sub 2 m)) ∈ resAt birth death k
            (s - -Real.log (u 0).1 / ((birth k : ℝ) + death k)) ∧
          ((fun m => u (sub 1 m)) ∈ survAt birth death k
              (s - -Real.log (u 0).1 / ((birth k : ℝ) + death k)) ∨
            (fun m => u (sub 2 m)) ∈ survAt birth death k
              (s - -Real.log (u 0).1 / ((birth k : ℝ) + death k)))) ∨
         (¬((u 0).2.1 : ℝ) < (birth k : ℝ) / ((birth k : ℝ) + death k) ∧
          ¬((u 0).2.1 : ℝ) < ((birth k : ℝ) + death k) / ((birth k : ℝ) + death k) ∧
          (fun m => u (sub 1 m)) ∈ survAt birth death (u 0).2.2.2
            (s - -Real.log (u 0).1 / ((birth k : ℝ) + death k))))) := by
  constructor
  · rintro ⟨d, hd⟩
    rcases d with _ | d
    · simp [survSet, truncatedSample] at hd
    rw [mem_survSet_succ] at hd
    simp only [NNReal.coe_zero, add_zero, mul_zero, zero_add, Set.Icc.coe_one, mem_resSet_one,
      mem_resSet_two, mem_survSet_one, mem_survSet_two] at hd
    rcases hd with h | ⟨ht, ⟨hB, hl, hr, hs⟩ | ⟨hB, hD, hs⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨ht, Or.inl ⟨hB, ⟨d, hl⟩, ⟨d, hr⟩,
        hs.imp (fun h => ⟨d, h⟩) (fun h => ⟨d, h⟩)⟩⟩
    · exact Or.inr ⟨ht, Or.inr ⟨hB, hD, ⟨d, hs⟩⟩⟩
  · intro h
    rcases h with h | ⟨ht, ⟨hB, ⟨d1, hl⟩, ⟨d2, hr⟩, hs⟩ | ⟨hB, hD, ⟨d3, hs⟩⟩⟩
    · refine ⟨1, ?_⟩
      rw [mem_survSet_succ]; simp only [NNReal.coe_zero, add_zero, Set.Icc.coe_one]
      exact Or.inl h
    · obtain ⟨d4, hs'⟩ : ∃ d4, ((fun m => u (sub 1 m)), k,
          s - -Real.log (u 0).1 / ((birth k : ℝ) + death k)) ∈ survSet birth death 0 1 d4 0 ∨
          ((fun m => u (sub 2 m)), k,
          s - -Real.log (u 0).1 / ((birth k : ℝ) + death k)) ∈ survSet birth death 0 1 d4 0 := by
        rcases hs with ⟨d4, h4⟩ | ⟨d4, h4⟩
        · exact ⟨d4, Or.inl h4⟩
        · exact ⟨d4, Or.inr h4⟩
      refine ⟨max (max d1 d2) d4 + 1, ?_⟩
      rw [mem_survSet_succ]
      simp only [NNReal.coe_zero, add_zero, mul_zero, zero_add, Set.Icc.coe_one, mem_resSet_one,
        mem_resSet_two, mem_survSet_one, mem_survSet_two]
      refine Or.inr ⟨ht, Or.inl ⟨hB, resSet_mono hl (by omega), resSet_mono hr (by omega),
        hs'.imp (fun h => survSet_mono h (by omega)) (fun h => survSet_mono h (by omega))⟩⟩
    · refine ⟨d3 + 1, ?_⟩
      rw [mem_survSet_succ]
      simp only [NNReal.coe_zero, add_zero, mul_zero, zero_add, Set.Icc.coe_one, mem_survSet_one]
      exact Or.inr ⟨ht, Or.inr ⟨hB, hD, hs⟩⟩

omit [MeasurableSpace Regime] in
/-- First-step description of survival of the forced process. -/
private lemma mem_fsurvAt_iff (a : ℝ) (j k : Regime) (s : ℝ) (u : Noise Regime) :
    u ∈ fsurvAt birth death a j k s ↔
      (((birth k : ℝ) + death k = 0 ∨ s - a < -Real.log (u 0).1 / ((birth k : ℝ) + death k)) ∧
        (fun m => u (sub 1 m)) ∈ survAt birth death j a) ∨
      (¬((birth k : ℝ) + death k = 0 ∨
          s - a < -Real.log (u 0).1 / ((birth k : ℝ) + death k)) ∧
        ((((u 0).2.1 : ℝ) < (birth k : ℝ) / ((birth k : ℝ) + death k) ∧
          (fun m => u (sub 1 m)) ∈ fresAt birth death a j k
            (s - -Real.log (u 0).1 / ((birth k : ℝ) + death k)) ∧
          (fun m => u (sub 2 m)) ∈ resAt birth death k
            (s - -Real.log (u 0).1 / ((birth k : ℝ) + death k)) ∧
          ((fun m => u (sub 1 m)) ∈ fsurvAt birth death a j k
              (s - -Real.log (u 0).1 / ((birth k : ℝ) + death k)) ∨
            (fun m => u (sub 2 m)) ∈ survAt birth death k
              (s - -Real.log (u 0).1 / ((birth k : ℝ) + death k)))) ∨
         (¬((u 0).2.1 : ℝ) < (birth k : ℝ) / ((birth k : ℝ) + death k) ∧
          ¬((u 0).2.1 : ℝ) < ((birth k : ℝ) + death k) / ((birth k : ℝ) + death k) ∧
          (fun m => u (sub 1 m)) ∈ fsurvAt birth death a j (u 0).2.2.2
            (s - -Real.log (u 0).1 / ((birth k : ℝ) + death k))))) := by
  constructor
  · rintro ⟨d, hd⟩
    rcases d with _ | d
    · simp [fsurvSet, truncatedForcedShiftSample] at hd
    rw [mem_fsurvSet_succ] at hd
    simp only [NNReal.coe_zero, add_zero, mul_zero, zero_add, mem_resSet_two, mem_survSet_one,
      mem_survSet_two, mem_fresSet_one, mem_fsurvSet_one] at hd
    rcases hd with ⟨hc, hs⟩ | ⟨ht, ⟨hB, hl, hr, hs⟩ | ⟨hB, hD, hs⟩⟩
    · exact Or.inl ⟨hc, ⟨d, hs⟩⟩
    · exact Or.inr ⟨ht, Or.inl ⟨hB, ⟨d, hl⟩, ⟨d, hr⟩,
        hs.imp (fun h => ⟨d, h⟩) (fun h => ⟨d, h⟩)⟩⟩
    · exact Or.inr ⟨ht, Or.inr ⟨hB, hD, ⟨d, hs⟩⟩⟩
  · intro h
    rcases h with ⟨hc, ⟨d0, hs⟩⟩ | ⟨ht, ⟨hB, ⟨d1, hl⟩, ⟨d2, hr⟩, hs⟩ | ⟨hB, hD, ⟨d3, hs⟩⟩⟩
    · refine ⟨d0 + 1, ?_⟩
      rw [mem_fsurvSet_succ]
      simp only [NNReal.coe_zero, add_zero, mul_zero, zero_add, mem_survSet_one]
      exact Or.inl ⟨hc, hs⟩
    · obtain ⟨d4, hs'⟩ : ∃ d4, ((fun m => u (sub 1 m)), k,
          s - -Real.log (u 0).1 / ((birth k : ℝ) + death k)) ∈
            fsurvSet birth death 0 1 a j d4 0 ∨
          ((fun m => u (sub 2 m)), k,
          s - -Real.log (u 0).1 / ((birth k : ℝ) + death k)) ∈ survSet birth death 0 1 d4 0 := by
        rcases hs with ⟨d4, h4⟩ | ⟨d4, h4⟩
        · exact ⟨d4, Or.inl h4⟩
        · exact ⟨d4, Or.inr h4⟩
      refine ⟨max (max d1 d2) d4 + 1, ?_⟩
      rw [mem_fsurvSet_succ]
      simp only [NNReal.coe_zero, add_zero, mul_zero, zero_add, mem_resSet_two, mem_survSet_two,
        mem_fresSet_one, mem_fsurvSet_one]
      refine Or.inr ⟨ht, Or.inl ⟨hB, fresSet_mono hl (by omega), resSet_mono hr (by omega),
        hs'.imp (fun h => fsurvSet_mono h (by omega)) (fun h => survSet_mono h (by omega))⟩⟩
    · refine ⟨d3 + 1, ?_⟩
      rw [mem_fsurvSet_succ]
      simp only [NNReal.coe_zero, add_zero, mul_zero, zero_add, mem_fsurvSet_one]
      exact Or.inr ⟨ht, Or.inr ⟨hB, hD, hs⟩⟩

end FirstStep

/-! ### First-step formulas for the survival probabilities -/

section Measures

variable [MeasurableSpace Regime] (ν : Measure Regime) [IsProbabilityMeasure ν]

private lemma isProbabilityMeasure_noiseLaw : IsProbabilityMeasure (noiseLaw ν) := by
  rw [noiseLaw_eq]; infer_instance

/-- The measure of a set of noises, through the root's uniforms and the subtree noises. -/
private lemma noiseLaw_eq_lintegral {S : Set (Noise Regime)} (hS : MeasurableSet S) :
    noiseLaw ν S = ∫⁻ x, ((noiseLaw ν).prod (noiseLaw ν)) {q | assemble (x, q) ∈ S}
      ∂vertexLaw ν := by
  have := isProbabilityMeasure_noiseLaw ν
  rw [← (measurePreserving_assemble ν).measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply (measurable_assemble hS)]
  rfl

private lemma assemble_root {X : Type*} (x : X) (q : (ℕ → X) × (ℕ → X)) :
    assemble (x, q) 0 = x ∧ (fun m => assemble (x, q) (sub 1 m)) = q.1 ∧
      (fun m => assemble (x, q) (sub 2 m)) = q.2 :=
  ⟨assemble_zero _, funext fun m => assemble_sub_one _ m, funext fun m => assemble_sub_two _ m⟩

/-- Two independent subtrees: the probability that the first lies in `A` or the second in `B`,
when both also lie in full-measure sets. -/
private lemma prod_measure_or {A B R R' : Set (Noise Regime)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hR : noiseLaw ν Rᶜ = 0) (hR' : noiseLaw ν R'ᶜ = 0) :
    ((noiseLaw ν).prod (noiseLaw ν)) {q | q.1 ∈ R ∧ q.2 ∈ R' ∧ (q.1 ∈ A ∨ q.2 ∈ B)} =
      ENNReal.ofReal (1 - (1 - (noiseLaw ν A).toReal) * (1 - (noiseLaw ν B).toReal)) := by
  have := isProbabilityMeasure_noiseLaw ν
  set M := (noiseLaw ν).prod (noiseLaw ν)
  have hZ : MeasurableSet (A ×ˢ Set.univ ∪ Set.univ ×ˢ B : Set (Noise Regime × Noise Regime)) :=
    (hA.prod MeasurableSet.univ).union (MeasurableSet.univ.prod hB)
  have hN : M (Rᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ R'ᶜ) = 0 := by
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, hR, zero_mul]
    · rw [Measure.prod_prod, hR', mul_zero]
  have heq : M {q | q.1 ∈ R ∧ q.2 ∈ R' ∧ (q.1 ∈ A ∨ q.2 ∈ B)} =
      M (A ×ˢ Set.univ ∪ Set.univ ×ˢ B) := by
    refine le_antisymm (measure_mono fun q hq => ?_) ?_
    · rcases hq.2.2 with h | h
      · exact Or.inl ⟨h, trivial⟩
      · exact Or.inr ⟨trivial, h⟩
    · calc M (A ×ˢ Set.univ ∪ Set.univ ×ˢ B)
          ≤ M ({q | q.1 ∈ R ∧ q.2 ∈ R' ∧ (q.1 ∈ A ∨ q.2 ∈ B)} ∪
              (Rᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ R'ᶜ)) := by
            refine measure_mono fun q hq => ?_
            by_cases h1 : q.1 ∈ R
            · by_cases h2 : q.2 ∈ R'
              · left
                refine ⟨h1, h2, ?_⟩
                rcases hq with ⟨h, _⟩ | ⟨_, h⟩
                · exact Or.inl h
                · exact Or.inr h
              · exact Or.inr (Or.inr ⟨trivial, h2⟩)
            · exact Or.inr (Or.inl ⟨h1, trivial⟩)
        _ ≤ _ := (measure_union_le _ _).trans (by rw [hN, add_zero])
  rw [heq]
  have hc : (A ×ˢ Set.univ ∪ Set.univ ×ˢ B : Set (Noise Regime × Noise Regime))ᶜ =
      Aᶜ ×ˢ Bᶜ := by
    ext q; simp
  have h1 : M (A ×ˢ Set.univ ∪ Set.univ ×ˢ B) = 1 - M (Aᶜ ×ˢ Bᶜ) := by
    rw [← hc, measure_compl hZ (measure_ne_top _ _), measure_univ]
    exact (ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one).symm
  rw [h1, Measure.prod_prod, measure_compl hA (measure_ne_top _ _),
    measure_compl hB (measure_ne_top _ _), measure_univ]
  have hx : noiseLaw ν A ≤ 1 := prob_le_one
  have hy : noiseLaw ν B ≤ 1 := prob_le_one
  have hxy : (1 - noiseLaw ν A) * (1 - noiseLaw ν B) ≤ 1 :=
    mul_le_one' tsub_le_self tsub_le_self
  rw [← ENNReal.ofReal_toReal (a := 1 - (1 - noiseLaw ν A) * (1 - noiseLaw ν B))
    (ENNReal.sub_ne_top ENNReal.one_ne_top)]
  congr 1
  rw [ENNReal.toReal_sub_of_le hxy ENNReal.one_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le hx ENNReal.one_ne_top, ENNReal.toReal_sub_of_le hy ENNReal.one_ne_top,
    ENNReal.toReal_one]

/-- Almost every vertex has choice and sampling uniforms below `1`. -/
private lemma ae_vertex_good :
    ∀ᵐ x ∂vertexLaw ν, ((x.2.1 : unitInterval) : ℝ) < 1 ∧ ((x.2.2.1 : unitInterval) : ℝ) < 1 := by
  have hnull : (volume : Measure unitInterval) {y | ¬ (y : ℝ) < 1} = 0 := by
    refine measure_mono_null (fun y hy => ?_) (measure_singleton (1 : unitInterval))
    simp only [Set.mem_ofPred_eq, not_lt] at hy
    exact Subtype.ext (le_antisymm y.2.2 hy)
  rw [ae_iff]
  set N : Set unitInterval := {y | ¬ (y : ℝ) < 1}
  refine measure_mono_null (t := ((Set.univ : Set unitInterval) ×ˢ (N ×ˢ
      (Set.univ : Set (unitInterval × Regime)))) ∪ ((Set.univ : Set unitInterval) ×ˢ
      ((Set.univ : Set unitInterval) ×ˢ (N ×ˢ (Set.univ : Set Regime))))) ?_ ?_
  · intro x hx
    simp only [Set.mem_ofPred_eq, not_and_or] at hx
    rcases hx with h | h
    · exact Or.inl ⟨trivial, h, trivial⟩
    · exact Or.inr ⟨trivial, trivial, h, trivial⟩
  · refine measure_union_null ?_ ?_
    · rw [vertexLaw, Measure.prod_prod, Measure.prod_prod, hnull]; simp
    · rw [vertexLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, hnull]; simp

variable (birth death : Regime → ℝ≥0)

/-- Survival probability of the ordinary process. -/
private noncomputable def survProb (k : Regime) (s : ℝ) : ℝ :=
  (noiseLaw ν (survAt birth death k s)).toReal

/-- Survival probability of the forced process. -/
private noncomputable def fsurvProb (a : ℝ) (j k : Regime) (s : ℝ) : ℝ :=
  (noiseLaw ν (fsurvAt birth death a j k s)).toReal

/-- The first-step integrand of the ordinary survival probability. -/
private noncomputable def stepOrd (k : Regime) (q : ℝ → ℝ) (s : ℝ)
    (x : unitInterval × unitInterval × unitInterval × Regime) : ℝ :=
  if (birth k : ℝ) + death k = 0 ∨ s < -Real.log x.1 / ((birth k : ℝ) + death k) then 1
  else if (x.2.1 : ℝ) < (birth k : ℝ) / ((birth k : ℝ) + death k) then
    1 - (1 - q (s - -Real.log x.1 / ((birth k : ℝ) + death k))) *
      (1 - q (s - -Real.log x.1 / ((birth k : ℝ) + death k)))
  else 0

/-- The first-step integrand of the forced survival probability. -/
private noncomputable def stepForced (k : Regime) (p : ℝ) (Q q : ℝ → ℝ) (a s : ℝ)
    (x : unitInterval × unitInterval × unitInterval × Regime) : ℝ :=
  if (birth k : ℝ) + death k = 0 ∨ s - a < -Real.log x.1 / ((birth k : ℝ) + death k) then p
  else if (x.2.1 : ℝ) < (birth k : ℝ) / ((birth k : ℝ) + death k) then
    1 - (1 - Q (s - -Real.log x.1 / ((birth k : ℝ) + death k))) *
      (1 - q (s - -Real.log x.1 / ((birth k : ℝ) + death k)))
  else 0

variable {birth death}

private lemma neg_log_nonneg (x : unitInterval) : 0 ≤ -Real.log x :=
  neg_nonneg.mpr (Real.log_nonpos x.2.1 x.2.2)

private lemma not_tip_imp {r s L : ℝ} (h : ¬(r = 0 ∨ s < L / r)) (hL : 0 ≤ L) (hr : 0 ≤ r) :
    0 < r ∧ L / r ≤ s ∧ 0 ≤ L / r := by
  simp only [not_or, not_lt] at h
  exact ⟨lt_of_le_of_ne hr (Ne.symm h.1), h.2, div_nonneg hL hr⟩

variable (hbirth : Measurable birth) (hdeath : Measurable death)
include hbirth hdeath

/-- First-step formula for the ordinary survival probability. -/
private lemma noiseLaw_survAt (k : Regime) (s : ℝ)
    (hres : ∀ τ ≤ s, noiseLaw ν (resAt birth death k τ)ᶜ = 0) :
    noiseLaw ν (survAt birth death k s) =
      ∫⁻ x, ENNReal.ofReal (stepOrd birth death k (survProb ν birth death k) s x)
        ∂vertexLaw ν := by
  have := isProbabilityMeasure_noiseLaw ν
  rw [noiseLaw_eq_lintegral ν (measurableSet_survAt hbirth hdeath k s)]
  refine lintegral_congr_ae ((ae_vertex_good ν).mono fun x hx => ?_)
  obtain ⟨hV, hT⟩ := hx
  have hsec : ∀ q : Noise Regime × Noise Regime, assemble (x, q) ∈ survAt birth death k s ↔
      (((birth k : ℝ) + death k = 0 ∨ s < -Real.log x.1 / ((birth k : ℝ) + death k)) ∧
        ((x.2.2.1 : unitInterval) : ℝ) < 1) ∨
      (¬((birth k : ℝ) + death k = 0 ∨ s < -Real.log x.1 / ((birth k : ℝ) + death k)) ∧
        (((x.2.1 : ℝ) < (birth k : ℝ) / ((birth k : ℝ) + death k) ∧
          q.1 ∈ resAt birth death k (s - -Real.log x.1 / ((birth k : ℝ) + death k)) ∧
          q.2 ∈ resAt birth death k (s - -Real.log x.1 / ((birth k : ℝ) + death k)) ∧
          (q.1 ∈ survAt birth death k (s - -Real.log x.1 / ((birth k : ℝ) + death k)) ∨
            q.2 ∈ survAt birth death k (s - -Real.log x.1 / ((birth k : ℝ) + death k)))) ∨
         (¬(x.2.1 : ℝ) < (birth k : ℝ) / ((birth k : ℝ) + death k) ∧
          ¬(x.2.1 : ℝ) < ((birth k : ℝ) + death k) / ((birth k : ℝ) + death k) ∧
          q.1 ∈ survAt birth death x.2.2.2 (s - -Real.log x.1 / ((birth k : ℝ) + death k))))) := by
    intro q
    rw [mem_survAt_iff, (assemble_root x q).1, (assemble_root x q).2.1, (assemble_root x q).2.2]
  simp only at hsec ⊢
  simp_rw [hsec]
  unfold stepOrd
  set r : ℝ := (birth k : ℝ) + death k with hrdef
  set w : ℝ := -Real.log x.1 / r with hwdef
  by_cases htip : r = 0 ∨ s < w
  · simp only [htip, hT, and_self, true_or, ↓reduceIte, Set.ofPred_true, measure_univ,
      ENNReal.ofReal_one]
  obtain ⟨hr, hws, hw0⟩ := not_tip_imp htip (neg_log_nonneg x.1) (by positivity)
  simp only [htip, false_and, not_false_eq_true, true_and, false_or, ↓reduceIte]
  by_cases hB : (x.2.1 : ℝ) < (birth k : ℝ) / r
  · simp only [hB, true_and, not_true_eq_false, false_and, or_false, ↓reduceIte]
    exact prod_measure_or ν (measurableSet_survAt hbirth hdeath k _)
      (measurableSet_survAt hbirth hdeath k _) (hres _ (by linarith)) (hres _ (by linarith))
  · have hD : (x.2.1 : ℝ) < r / r := by rw [div_self hr.ne']; exact hV
    simp only [hB, false_and, not_false_eq_true, true_and, false_or, ↓reduceIte, hD,
      not_true_eq_false, Set.ofPred_false, measure_empty, ENNReal.ofReal_zero]

/-- First-step formula for the forced survival probability. -/
private lemma noiseLaw_fsurvAt (a : ℝ) (j k : Regime) (s : ℝ)
    (hres : ∀ τ ≤ s, noiseLaw ν (resAt birth death k τ)ᶜ = 0)
    (hfres : ∀ τ ≤ s, noiseLaw ν (fresAt birth death a j k τ)ᶜ = 0) :
    noiseLaw ν (fsurvAt birth death a j k s) =
      ∫⁻ x, ENNReal.ofReal (stepForced birth death k (survProb ν birth death j a)
        (fsurvProb ν birth death a j k) (survProb ν birth death k) a s x) ∂vertexLaw ν := by
  have := isProbabilityMeasure_noiseLaw ν
  rw [noiseLaw_eq_lintegral ν (measurableSet_fsurvAt hbirth hdeath a j k s)]
  refine lintegral_congr_ae ((ae_vertex_good ν).mono fun x hx => ?_)
  obtain ⟨hV, hT⟩ := hx
  have hsec : ∀ q : Noise Regime × Noise Regime, assemble (x, q) ∈ fsurvAt birth death a j k s ↔
      (((birth k : ℝ) + death k = 0 ∨ s - a < -Real.log x.1 / ((birth k : ℝ) + death k)) ∧
        q.1 ∈ survAt birth death j a) ∨
      (¬((birth k : ℝ) + death k = 0 ∨ s - a < -Real.log x.1 / ((birth k : ℝ) + death k)) ∧
        (((x.2.1 : ℝ) < (birth k : ℝ) / ((birth k : ℝ) + death k) ∧
          q.1 ∈ fresAt birth death a j k (s - -Real.log x.1 / ((birth k : ℝ) + death k)) ∧
          q.2 ∈ resAt birth death k (s - -Real.log x.1 / ((birth k : ℝ) + death k)) ∧
          (q.1 ∈ fsurvAt birth death a j k (s - -Real.log x.1 / ((birth k : ℝ) + death k)) ∨
            q.2 ∈ survAt birth death k (s - -Real.log x.1 / ((birth k : ℝ) + death k)))) ∨
         (¬(x.2.1 : ℝ) < (birth k : ℝ) / ((birth k : ℝ) + death k) ∧
          ¬(x.2.1 : ℝ) < ((birth k : ℝ) + death k) / ((birth k : ℝ) + death k) ∧
          q.1 ∈ fsurvAt birth death a j x.2.2.2
            (s - -Real.log x.1 / ((birth k : ℝ) + death k))))) := by
    intro q
    rw [mem_fsurvAt_iff, (assemble_root x q).1, (assemble_root x q).2.1,
      (assemble_root x q).2.2]
  simp only at hsec ⊢
  simp_rw [hsec]
  unfold stepForced
  set r : ℝ := (birth k : ℝ) + death k with hrdef
  set w : ℝ := -Real.log x.1 / r with hwdef
  by_cases hc : r = 0 ∨ s - a < w
  · simp only [hc, true_and, not_true_eq_false, false_and, or_false, ↓reduceIte]
    have : {q : Noise Regime × Noise Regime | q.1 ∈ survAt birth death j a} =
        survAt birth death j a ×ˢ Set.univ := by ext q; simp
    rw [this, Measure.prod_prod, measure_univ, mul_one, survProb,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hc' := hc
  simp only [not_or, not_lt] at hc'
  have hr : 0 < r := lt_of_le_of_ne (by positivity) (Ne.symm hc'.1)
  have hw0 : 0 ≤ w := div_nonneg (neg_log_nonneg x.1) hr.le
  simp only [hc, false_and, not_false_eq_true, true_and, false_or, ↓reduceIte]
  by_cases hB : (x.2.1 : ℝ) < (birth k : ℝ) / r
  · simp only [hB, true_and, not_true_eq_false, false_and, or_false, ↓reduceIte]
    exact prod_measure_or ν (measurableSet_fsurvAt hbirth hdeath a j k _)
      (measurableSet_survAt hbirth hdeath k _) (hfres _ (by linarith)) (hres _ (by linarith))
  · have hD : (x.2.1 : ℝ) < r / r := by rw [div_self hr.ne']; exact hV
    simp only [hB, false_and, not_false_eq_true, true_and, false_or, ↓reduceIte, hD,
      not_true_eq_false, Set.ofPred_false, measure_empty, ENNReal.ofReal_zero]

end Measures

/-! ### Rescaling the clock uniform -/

section Scaling

/-- Multiply a point of the unit interval by `c ∈ [0, 1]`. -/
private def scaleI {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (U : unitInterval) : unitInterval :=
  ⟨c * U, mul_nonneg hc0 U.2.1, (mul_le_mul hc1 U.2.2 U.2.1 zero_le_one).trans_eq (one_mul 1)⟩

private lemma measurable_scaleI {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Measurable (scaleI hc0 hc1) :=
  (measurable_const.mul measurable_subtype_coe).subtype_mk

/-- On the unit interval, integrating over `[0, c)` is `c` times integrating the rescaled
function. -/
private lemma integral_lt_eq_mul_integral_scale {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {g : unitInterval → ℝ} (hg : Measurable g) (hgb : ∀ U, |g U| ≤ 1) :
    ∫ U : unitInterval, (if (U : ℝ) < c then g U else 0) =
      c * ∫ U : unitInterval, g (scaleI hc0.le hc1 U) := by
  set G : ℝ → ℝ := fun x => g (Set.projIcc 0 1 zero_le_one x) with hG
  have hGm : Measurable G := hg.comp (continuous_projIcc.measurable)
  have hgG : ∀ U : unitInterval, g U = G U := fun U => by simp [hG, Set.projIcc_val]
  have hGb : ∀ x, |G x| ≤ 1 := fun x => hgb _
  have hGi : ∀ a b : ℝ, IntervalIntegrable G volume a b := fun a b =>
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hGm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa using hGb x)
  have lhs : ∫ U : unitInterval, (if (U : ℝ) < c then g U else 0) =
      ∫ x in (0 : ℝ)..c, G x := by
    have h1 : ∫ U : unitInterval, (if (U : ℝ) < c then g U else 0) =
        ∫ x in Set.Icc (0 : ℝ) 1, (if x < c then G x else 0) := by
      rw [← unitInterval.measurePreserving_coe.integral_comp
        unitInterval.measurableEmbedding_coe]
      congr 1; ext U; rw [hgG]
    rw [h1, intervalIntegral.integral_of_le hc0.le, ← integral_Icc_eq_integral_Ioc]
    have h2 : (fun x => if x < c then G x else 0) = Set.indicator (Set.Iio c) G := by
      ext x; simp [Set.indicator]
    rw [h2, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have h3 : Set.Iio c ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 c := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [h3]
    exact setIntegral_congr_set Ico_ae_eq_Icc
  have rhs : ∫ U : unitInterval, g (scaleI hc0.le hc1 U) = ∫ x in (0 : ℝ)..1, G (c * x) := by
    have h1 : ∫ U : unitInterval, g (scaleI hc0.le hc1 U) =
        ∫ x in Set.Icc (0 : ℝ) 1, G (c * x) := by
      rw [← unitInterval.measurePreserving_coe.integral_comp
        unitInterval.measurableEmbedding_coe]
      congr 1; ext U; rw [hgG]; rfl
    rw [h1, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  rw [lhs, rhs, intervalIntegral.integral_comp_mul_left (fun x => G x) hc0.ne', mul_zero,
    mul_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]

private lemma integrable_of_abs_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {F : α → ℝ} (hF : Measurable F) (hFb : ∀ x, |F x| ≤ 1) :
    Integrable F μ :=
  (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa using hFb x)

/-- The rescaling identity for the clock uniform of a vertex. -/
private lemma integral_vertex_lt_eq [MeasurableSpace Regime] (ν : Measure Regime)
    [IsProbabilityMeasure ν] {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {F : unitInterval × unitInterval × unitInterval × Regime → ℝ} (hF : Measurable F)
    (hFb : ∀ x, |F x| ≤ 1) :
    ∫ x, (if ((x.1 : unitInterval) : ℝ) < c then F x else 0) ∂vertexLaw ν =
      c * ∫ x, F (scaleI hc0.le hc1 x.1, x.2) ∂vertexLaw ν := by
  have hmeas1 : Measurable fun x : unitInterval × unitInterval × unitInterval × Regime =>
      if ((x.1 : unitInterval) : ℝ) < c then F x else 0 :=
    Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp measurable_fst)
      measurable_const) hF measurable_const
  have hmeas2 : Measurable fun x : unitInterval × unitInterval × unitInterval × Regime =>
      F (scaleI hc0.le hc1 x.1, x.2) :=
    hF.comp (((measurable_scaleI hc0.le hc1).comp measurable_fst).prodMk measurable_snd)
  rw [vertexLaw, integral_prod_symm _ (integrable_of_abs_le_one hmeas1 fun x => by
      split_ifs <;> simp [hFb]),
    integral_prod_symm _ (integrable_of_abs_le_one hmeas2 fun x => hFb _), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  exact integral_lt_eq_mul_integral_scale hc0 hc1 (hF.comp (measurable_id.prodMk measurable_const))
    (fun U => hFb _)

/-- Almost every clock uniform lies strictly between `0` and `1`. -/
private lemma ae_vertex_clock [MeasurableSpace Regime] (ν : Measure Regime)
    [IsProbabilityMeasure ν] :
    ∀ᵐ x ∂vertexLaw ν, 0 < ((x.1 : unitInterval) : ℝ) ∧ ((x.1 : unitInterval) : ℝ) < 1 := by
  have hnull : (volume : Measure unitInterval)
      {y | ¬ (0 < (y : ℝ) ∧ (y : ℝ) < 1)} = 0 := by
    refine measure_mono_null (t := {0, 1}) (fun y hy => ?_) ?_
    · simp only [Set.mem_ofPred_eq, not_and_or, not_lt] at hy
      rcases hy with h | h
      · exact Or.inl (Subtype.ext (le_antisymm h y.2.1))
      · exact Or.inr (Subtype.ext (le_antisymm y.2.2 h))
    · exact measure_union_null (measure_singleton _) (measure_singleton _)
  rw [ae_iff]
  refine measure_mono_null (t := {y : unitInterval | ¬ (0 < (y : ℝ) ∧ (y : ℝ) < 1)} ×ˢ
    (Set.univ : Set (unitInterval × unitInterval × Regime))) (fun x hx => ⟨hx, trivial⟩) ?_
  rw [vertexLaw, Measure.prod_prod, hnull, zero_mul]

private lemma neg_log_scale {r s a c : ℝ} (hr : 0 < r) (hc : c = Real.exp (-r * (s - a)))
    {U : ℝ} (hU : 0 < U) : -Real.log (c * U) / r = (s - a) + -Real.log U / r := by
  rw [hc, Real.log_mul (Real.exp_pos _).ne' hU.ne', Real.log_exp]
  field_simp
  ring

end Scaling

/-! ### The comparison of the two survival probabilities -/

section Analysis

variable [MeasurableSpace Regime] (ν : Measure Regime) [IsProbabilityMeasure ν]
  {birth death : Regime → ℝ≥0}

private lemma measurable_neg_log_div (r : ℝ) :
    Measurable fun x : unitInterval × unitInterval × unitInterval × Regime =>
      -Real.log x.1 / r :=
  (Real.measurable_log.comp (measurable_subtype_coe.comp measurable_fst)).neg.div_const r

private lemma measurable_stepOrd (k : Regime) {q : ℝ → ℝ} (hq : Measurable q) (s : ℝ) :
    Measurable (stepOrd birth death k q s) := by
  unfold stepOrd
  have hw := measurable_neg_log_div (Regime := Regime) ((birth k : ℝ) + death k)
  refine Measurable.ite (measurableSet_setOfPred.mpr (measurable_const.or
    (measurableSet_setOfPred.mp (measurableSet_lt measurable_const hw)))) measurable_const
    (Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp measurable_snd.fst)
      measurable_const) ?_ measurable_const)
  exact measurable_const.sub (((measurable_const.sub (hq.comp (measurable_const.sub hw)))).mul
    (measurable_const.sub (hq.comp (measurable_const.sub hw))))

private lemma measurable_stepForced (k : Regime) (p : ℝ) {Q q : ℝ → ℝ} (hQ : Measurable Q)
    (hq : Measurable q) (a s : ℝ) : Measurable (stepForced birth death k p Q q a s) := by
  unfold stepForced
  have hw := measurable_neg_log_div (Regime := Regime) ((birth k : ℝ) + death k)
  refine Measurable.ite (measurableSet_setOfPred.mpr (measurable_const.or
    (measurableSet_setOfPred.mp (measurableSet_lt measurable_const hw)))) measurable_const
    (Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp measurable_snd.fst)
      measurable_const) ?_ measurable_const)
  exact measurable_const.sub (((measurable_const.sub (hQ.comp (measurable_const.sub hw)))).mul
    (measurable_const.sub (hq.comp (measurable_const.sub hw))))

private lemma abs_one_sub_mul_le {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    |1 - (1 - x) * (1 - y)| ≤ 1 := by
  rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

omit [MeasurableSpace Regime] in
private lemma abs_stepOrd_le (k : Regime) {q : ℝ → ℝ} (hq : ∀ s, 0 ≤ q s ∧ q s ≤ 1) (s : ℝ)
    (x : unitInterval × unitInterval × unitInterval × Regime) :
    |stepOrd birth death k q s x| ≤ 1 := by
  unfold stepOrd; split_ifs
  · simp
  · exact abs_one_sub_mul_le (hq _) (hq _)
  · simp

omit [MeasurableSpace Regime] in
private lemma abs_stepForced_le (k : Regime) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) {Q q : ℝ → ℝ}
    (hQ : ∀ s, 0 ≤ Q s ∧ Q s ≤ 1) (hq : ∀ s, 0 ≤ q s ∧ q s ≤ 1) (a s : ℝ)
    (x : unitInterval × unitInterval × unitInterval × Regime) :
    |stepForced birth death k p Q q a s x| ≤ 1 := by
  unfold stepForced; split_ifs
  · rw [abs_le]; constructor <;> linarith [hp.1, hp.2]
  · exact abs_one_sub_mul_le (hQ _) (hq _)
  · simp

private lemma scaleI_coe {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (U : unitInterval) :
    ((scaleI hc0 hc1 U : unitInterval) : ℝ) = c * U := rfl

omit [MeasurableSpace Regime] in
/-- Memorylessness of the clock: below the threshold, the step from age `s` is the step
from age `a`. -/
private lemma stepOrd_scale (k : Regime) (q : ℝ → ℝ) {a s c : ℝ}
    (hr : 0 < (birth k : ℝ) + death k) (hc : c = Real.exp (-((birth k : ℝ) + death k) * (s - a)))
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x : unitInterval × unitInterval × unitInterval × Regime)
    (hx : 0 < ((x.1 : unitInterval) : ℝ)) :
    stepOrd birth death k q s (scaleI hc0 hc1 x.1, x.2) = stepOrd birth death k q a x := by
  unfold stepOrd
  rw [scaleI_coe, neg_log_scale hr hc hx]
  have hr0 : ¬((birth k : ℝ) + death k = 0) := hr.ne'
  simp only [hr0, false_or]
  by_cases h : a < -Real.log x.1 / ((birth k : ℝ) + death k)
  · rw [ite_eq_left (by linarith), ite_eq_left h]
  · rw [ite_eq_right (by linarith), ite_eq_right h]
    have e : s - (s - a + -Real.log x.1 / ((birth k : ℝ) + death k)) =
        a - -Real.log x.1 / ((birth k : ℝ) + death k) := by ring
    rw [e]

omit [MeasurableSpace Regime] in
/-- Below the threshold, the forced lineage crosses the forced age before its next event. -/
private lemma stepForced_scale (k : Regime) (p : ℝ) (Q q : ℝ → ℝ) {a s c : ℝ}
    (hr : 0 < (birth k : ℝ) + death k) (hc : c = Real.exp (-((birth k : ℝ) + death k) * (s - a)))
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x : unitInterval × unitInterval × unitInterval × Regime)
    (hx : 0 < ((x.1 : unitInterval) : ℝ) ∧ ((x.1 : unitInterval) : ℝ) < 1) :
    stepForced birth death k p Q q a s (scaleI hc0 hc1 x.1, x.2) = p := by
  unfold stepForced
  rw [scaleI_coe, neg_log_scale hr hc hx.1]
  have hw : 0 < -Real.log x.1 / ((birth k : ℝ) + death k) :=
    div_pos (neg_pos.mpr (Real.log_neg hx.1 hx.2)) hr
  rw [ite_eq_left (Or.inr (by linarith))]

omit [MeasurableSpace Regime] in
/-- Above the threshold, the two steps differ only through the continuing lineage. -/
private lemma stepOrd_sub_stepForced (k : Regime) (p : ℝ) (Q q : ℝ → ℝ) {a s c : ℝ}
    (ha : 0 < a) (hr : 0 < (birth k : ℝ) + death k)
    (hc : c = Real.exp (-((birth k : ℝ) + death k) * (s - a)))
    (x : unitInterval × unitInterval × unitInterval × Regime)
    (hcx : c ≤ ((x.1 : unitInterval) : ℝ)) :
    stepOrd birth death k q s x - stepForced birth death k p Q q a s x =
      if ((x.2.1 : unitInterval) : ℝ) < (birth k : ℝ) / ((birth k : ℝ) + death k) then
        (1 - q (s - -Real.log x.1 / ((birth k : ℝ) + death k))) *
          (q (s - -Real.log x.1 / ((birth k : ℝ) + death k)) -
            Q (s - -Real.log x.1 / ((birth k : ℝ) + death k))) else 0 := by
  have hlog : -((birth k : ℝ) + death k) * (s - a) ≤ Real.log x.1 := by
    rw [← Real.log_exp (-((birth k : ℝ) + death k) * (s - a)), ← hc]
    exact Real.log_le_log (hc ▸ Real.exp_pos _) hcx
  have hw : -Real.log x.1 / ((birth k : ℝ) + death k) ≤ s - a := by
    rw [div_le_iff₀ hr]; nlinarith
  unfold stepOrd stepForced
  have hr0 : ¬((birth k : ℝ) + death k = 0) := hr.ne'
  have hO : ¬((birth k : ℝ) + death k = 0 ∨ s < -Real.log x.1 / ((birth k : ℝ) + death k)) := by
    simp only [hr0, false_or, not_lt]; linarith
  have hF : ¬((birth k : ℝ) + death k = 0 ∨
      s - a < -Real.log x.1 / ((birth k : ℝ) + death k)) := by
    simp only [hr0, false_or, not_lt]; linarith
  simp only [hO, hF, ↓reduceIte]
  split_ifs <;> ring

/-- The difference of the two survival probabilities satisfies a renewal identity. -/
private lemma D_identity (i : Regime) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) {q Q : ℝ → ℝ}
    (hqm : Measurable q) (hQm : Measurable Q) (hq : ∀ s, 0 ≤ q s ∧ q s ≤ 1)
    (hQ : ∀ s, 0 ≤ Q s ∧ Q s ≤ 1) {a s : ℝ} (ha : 0 < a) (has : a ≤ s)
    (hr : 0 < (birth i : ℝ) + death i)
    (hqs : q s = ∫ x, stepOrd birth death i q s x ∂vertexLaw ν)
    (hqa : q a = ∫ x, stepOrd birth death i q a x ∂vertexLaw ν)
    (hQs : Q s = ∫ x, stepForced birth death i p Q q a s x ∂vertexLaw ν) :
    q s - Q s = Real.exp (-((birth i : ℝ) + death i) * (s - a)) * (q a - p) +
      ∫ x, (if Real.exp (-((birth i : ℝ) + death i) * (s - a)) ≤
          ((x.1 : unitInterval) : ℝ) then
        (if ((x.2.1 : unitInterval) : ℝ) < (birth i : ℝ) / ((birth i : ℝ) + death i) then
          (1 - q (s - -Real.log x.1 / ((birth i : ℝ) + death i))) *
            (q (s - -Real.log x.1 / ((birth i : ℝ) + death i)) -
              Q (s - -Real.log x.1 / ((birth i : ℝ) + death i))) else 0) else 0)
        ∂vertexLaw ν := by
  set c := Real.exp (-((birth i : ℝ) + death i) * (s - a)) with hcdef
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hr, has])
  have hfOm := measurable_stepOrd (birth := birth) (death := death) i hqm s
  have hfFm := measurable_stepForced (birth := birth) (death := death) i p hQm hqm a s
  have hfOb := abs_stepOrd_le (birth := birth) (death := death) i hq s
  have hfFb := abs_stepForced_le (birth := birth) (death := death) i hp hQ hq a s
  have hU : Measurable fun x : unitInterval × unitInterval × unitInterval × Regime =>
      ((x.1 : unitInterval) : ℝ) := measurable_subtype_coe.comp measurable_fst
  have hlt : ∀ {F : unitInterval × unitInterval × unitInterval × Regime → ℝ}, Measurable F →
      (∀ x, |F x| ≤ 1) → Integrable (fun x => if ((x.1 : unitInterval) : ℝ) < c then F x else 0)
        (vertexLaw ν) := fun hF hFb =>
    integrable_of_abs_le_one (Measurable.ite (measurableSet_lt hU measurable_const) hF
      measurable_const) (fun x => by split_ifs <;> simp [hFb])
  have hge : ∀ {F : unitInterval × unitInterval × unitInterval × Regime → ℝ}, Measurable F →
      (∀ x, |F x| ≤ 1) → Integrable (fun x => if c ≤ ((x.1 : unitInterval) : ℝ) then F x else 0)
        (vertexLaw ν) := fun hF hFb =>
    integrable_of_abs_le_one (Measurable.ite (measurableSet_le measurable_const hU) hF
      measurable_const) (fun x => by split_ifs <;> simp [hFb])
  have hsplit : ∀ {F : unitInterval × unitInterval × unitInterval × Regime → ℝ}, Measurable F →
      (∀ x, |F x| ≤ 1) → ∫ x, F x ∂vertexLaw ν =
        ∫ x, (if ((x.1 : unitInterval) : ℝ) < c then F x else 0) ∂vertexLaw ν +
          ∫ x, (if c ≤ ((x.1 : unitInterval) : ℝ) then F x else 0) ∂vertexLaw ν := by
    intro F hF hFb
    rw [← integral_add (hlt hF hFb) (hge hF hFb)]
    congr 1; ext x
    by_cases h : ((x.1 : unitInterval) : ℝ) < c
    · rw [ite_eq_left h, ite_eq_right (not_le.mpr h), add_zero]
    · rw [ite_eq_right h, ite_eq_left (not_lt.mp h), zero_add]
  have S1 : ∫ x, (if ((x.1 : unitInterval) : ℝ) < c then stepOrd birth death i q s x else 0)
      ∂vertexLaw ν = c * q a := by
    rw [integral_vertex_lt_eq ν hc0 hc1 hfOm hfOb, hqa]
    congr 1
    exact integral_congr_ae ((ae_vertex_clock ν).mono fun x hx =>
      stepOrd_scale i q hr hcdef hc0.le hc1 x hx.1)
  have S2 : ∫ x, (if ((x.1 : unitInterval) : ℝ) < c then
      stepForced birth death i p Q q a s x else 0) ∂vertexLaw ν = c * p := by
    rw [integral_vertex_lt_eq ν hc0 hc1 hfFm hfFb]
    congr 1
    rw [integral_congr_ae ((ae_vertex_clock ν).mono fun x hx =>
      stepForced_scale i p Q q hr hcdef hc0.le hc1 x hx)]
    simp
  have S3 : ∫ x, (if c ≤ ((x.1 : unitInterval) : ℝ) then stepOrd birth death i q s x else 0)
        ∂vertexLaw ν -
      ∫ x, (if c ≤ ((x.1 : unitInterval) : ℝ) then stepForced birth death i p Q q a s x else 0)
        ∂vertexLaw ν =
      ∫ x, (if c ≤ ((x.1 : unitInterval) : ℝ) then
        (if ((x.2.1 : unitInterval) : ℝ) < (birth i : ℝ) / ((birth i : ℝ) + death i) then
          (1 - q (s - -Real.log x.1 / ((birth i : ℝ) + death i))) *
            (q (s - -Real.log x.1 / ((birth i : ℝ) + death i)) -
              Q (s - -Real.log x.1 / ((birth i : ℝ) + death i))) else 0) else 0)
        ∂vertexLaw ν := by
    rw [← integral_sub (hge hfOm hfOb) (hge hfFm hfFb)]
    refine integral_congr_ae ((ae_vertex_clock ν).mono fun x hx => ?_)
    by_cases h : c ≤ ((x.1 : unitInterval) : ℝ)
    · simp only [h, ↓reduceIte]
      exact stepOrd_sub_stepForced i p Q q ha hr hcdef x h
    · simp only [h, ↓reduceIte, sub_self]
  rw [hqs, hQs, hsplit hfOm hfOb, hsplit hfFm hfFb, S1, S2, ← S3, mul_sub]
  ring

private lemma tau_mem {r s a c U : ℝ} (hr : 0 < r) (hc : c = Real.exp (-r * (s - a)))
    (hU : 0 < U) (hU1 : U ≤ 1) (hcU : c ≤ U) :
    a ≤ s - -Real.log U / r ∧ s - -Real.log U / r ≤ s := by
  have hlog : -r * (s - a) ≤ Real.log U := by
    rw [← Real.log_exp (-r * (s - a)), ← hc]
    exact Real.log_le_log (hc ▸ Real.exp_pos _) hcU
  have hw : -Real.log U / r ≤ s - a := by rw [div_le_iff₀ hr]; nlinarith
  have hw0 : 0 ≤ -Real.log U / r := div_nonneg (neg_nonneg.mpr (Real.log_nonpos hU.le hU1)) hr.le
  constructor <;> linarith

/-- From the renewal identity and a positive gap at the forced age, the forced survival
probability is strictly smaller. -/
private lemma lt_of_renewal (i : Regime) {p : ℝ} {q Q : ℝ → ℝ}
    (hqm : Measurable q) (hQm : Measurable Q) (hq : ∀ s, 0 ≤ q s ∧ q s ≤ 1)
    (hQ : ∀ s, 0 ≤ Q s ∧ Q s ≤ 1) {a t : ℝ} (hat : a < t)
    (hr : 0 < (birth i : ℝ) + death i) (hgap : p < q a)
    (hD : ∀ s, a ≤ s → s ≤ t → q s - Q s =
      Real.exp (-((birth i : ℝ) + death i) * (s - a)) * (q a - p) +
      ∫ x, (if Real.exp (-((birth i : ℝ) + death i) * (s - a)) ≤
          ((x.1 : unitInterval) : ℝ) then
        (if ((x.2.1 : unitInterval) : ℝ) < (birth i : ℝ) / ((birth i : ℝ) + death i) then
          (1 - q (s - -Real.log x.1 / ((birth i : ℝ) + death i))) *
            (q (s - -Real.log x.1 / ((birth i : ℝ) + death i)) -
              Q (s - -Real.log x.1 / ((birth i : ℝ) + death i))) else 0) else 0)
        ∂vertexLaw ν) :
    Q t < q t := by
  set r := (birth i : ℝ) + death i with hrdef
  set Ir : ℝ → (unitInterval × unitInterval × unitInterval × Regime) → ℝ := fun s x =>
    if Real.exp (-r * (s - a)) ≤ ((x.1 : unitInterval) : ℝ) then
      (if ((x.2.1 : unitInterval) : ℝ) < (birth i : ℝ) / r then
        (1 - q (s - -Real.log x.1 / r)) * (q (s - -Real.log x.1 / r) -
          Q (s - -Real.log x.1 / r)) else 0) else 0 with hIdef
  have hw := measurable_neg_log_div (Regime := Regime) r
  have hIm : ∀ s, Measurable (Ir s) := fun s =>
    Measurable.ite (measurableSet_le measurable_const (measurable_subtype_coe.comp
      measurable_fst)) (Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp
        measurable_snd.fst) measurable_const) ((measurable_const.sub (hqm.comp
          (measurable_const.sub hw))).mul ((hqm.comp (measurable_const.sub hw)).sub
            (hQm.comp (measurable_const.sub hw)))) measurable_const) measurable_const
  have hIb : ∀ s x, |Ir s x| ≤ 1 := by
    intro s x
    simp only [hIdef]
    split_ifs
    · set y := s - -Real.log x.1 / r
      rw [abs_le]
      constructor <;> nlinarith [hq y, hQ y]
    · simp
    · simp
  have hDb : ∀ s, |q s - Q s| ≤ 1 := fun s => by
    rw [abs_le]; constructor <;> linarith [hq s, hQ s]
  have hU : Measurable fun x : unitInterval × unitInterval × unitInterval × Regime =>
      ((x.1 : unitInterval) : ℝ) := measurable_subtype_coe.comp measurable_fst
  -- the integral of a constant over the event that the clock uniform is at least `c`
  have hprob : ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ m : ℝ, |m| ≤ 1 →
      ∫ x, (if c ≤ ((x.1 : unitInterval) : ℝ) then m else 0) ∂vertexLaw ν = (1 - c) * m := by
    intro c hc0 hc1 m hm
    have h1 := integral_vertex_lt_eq ν hc0 hc1 (F := fun _ => m) measurable_const (fun _ => hm)
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    have hi1 : Integrable (fun x : unitInterval × unitInterval × unitInterval × Regime =>
        if ((x.1 : unitInterval) : ℝ) < c then m else 0) (vertexLaw ν) :=
      integrable_of_abs_le_one (Measurable.ite (measurableSet_lt hU measurable_const)
        measurable_const measurable_const) (fun x => by split_ifs <;> simp [hm])
    have hi2 : Integrable (fun x : unitInterval × unitInterval × unitInterval × Regime =>
        if c ≤ ((x.1 : unitInterval) : ℝ) then m else 0) (vertexLaw ν) :=
      integrable_of_abs_le_one (Measurable.ite (measurableSet_le measurable_const hU)
        measurable_const measurable_const) (fun x => by split_ifs <;> simp [hm])
    have hsum : ∫ x, (if ((x.1 : unitInterval) : ℝ) < c then m else 0) ∂vertexLaw ν +
        ∫ x, (if c ≤ ((x.1 : unitInterval) : ℝ) then m else 0) ∂vertexLaw ν = m := by
      rw [← integral_add hi1 hi2]
      have : (fun x : unitInterval × unitInterval × unitInterval × Regime =>
          (if ((x.1 : unitInterval) : ℝ) < c then m else 0) +
            (if c ≤ ((x.1 : unitInterval) : ℝ) then m else 0)) = fun _ => m := by
        ext x
        by_cases h : ((x.1 : unitInterval) : ℝ) < c
        · rw [ite_eq_left h, ite_eq_right (not_le.mpr h), add_zero]
        · rw [ite_eq_right h, ite_eq_left (not_lt.mp h), zero_add]
      rw [this]; simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [h1] at hsum
    linarith
  -- the renewal term is controlled by the deficit over the interval
  have hpt : ∀ s, a ≤ s → s ≤ t → ∀ x : unitInterval × unitInterval × unitInterval × Regime,
      0 < ((x.1 : unitInterval) : ℝ) → Real.exp (-r * (s - a)) ≤ ((x.1 : unitInterval) : ℝ) →
      a ≤ s - -Real.log x.1 / r ∧ s - -Real.log x.1 / r ≤ t := by
    intro s has hst x hx hcx
    have := tau_mem hr rfl hx x.1.2.2 hcx
    exact ⟨this.1, this.2.trans hst⟩
  -- step 1: the difference is nonnegative on `[a, t]`
  have : Nonempty (Set.Icc a t) := ⟨⟨a, le_rfl, hat.le⟩⟩
  set M : ℝ := ⨆ s : Set.Icc a t, max 0 (-(q s - Q s)) with hMdef
  have hMbdd : BddAbove (Set.range fun s : Set.Icc a t => max 0 (-(q s - Q s))) :=
    ⟨1, by rintro _ ⟨s, rfl⟩; exact max_le zero_le_one (by linarith [(abs_le.mp (hDb s)).1])⟩
  have hM0 : 0 ≤ M := le_trans (le_max_left 0 _)
    (le_ciSup hMbdd ⟨a, le_refl a, hat.le⟩)
  have hM1 : M ≤ 1 := ciSup_le fun s => max_le zero_le_one
    (by linarith [(abs_le.mp (hDb s)).1])
  have hle : ∀ s : Set.Icc a t, -(q s - Q s) ≤ M := fun s =>
    le_trans (le_max_right 0 _) (le_ciSup hMbdd s)
  set κ : ℝ := 1 - Real.exp (-r * (t - a)) with hκ
  have hstep : ∀ s, a ≤ s → s ≤ t → max 0 (-(q s - Q s)) ≤ κ * M := by
    intro s has hst
    set c := Real.exp (-r * (s - a)) with hc
    have hc0 : 0 < c := Real.exp_pos _
    have hc1 : c ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hct : Real.exp (-r * (t - a)) ≤ c := Real.exp_le_exp.mpr (by nlinarith)
    have hneg : ∫ x, -Ir s x ∂vertexLaw ν ≤
        ∫ x, (if c ≤ ((x.1 : unitInterval) : ℝ) then M else 0) ∂vertexLaw ν := by
      refine integral_mono_ae (integrable_of_abs_le_one (hIm s).neg (fun x => by
        rw [abs_neg]; exact hIb s x))
        (integrable_of_abs_le_one (Measurable.ite (measurableSet_le measurable_const hU)
          measurable_const measurable_const) (fun x => by
            split_ifs <;> simp [abs_of_nonneg hM0, hM1]))
        ((ae_vertex_clock ν).mono fun x hx => ?_)
      simp only [hIdef]
      by_cases hcx : c ≤ ((x.1 : unitInterval) : ℝ)
      · simp only [← hc, hcx, ↓reduceIte]
        obtain ⟨hτ1, hτ2⟩ := hpt s has hst x hx.1 hcx
        set y := s - -Real.log x.1 / r
        have hy := hle ⟨y, hτ1, hτ2⟩
        simp only at hy
        split_ifs
        · nlinarith [hq y, hQ y]
        · simp [hM0]
      · simp only [← hc, hcx, ↓reduceIte, neg_zero, le_refl]
    rw [hprob c hc0 hc1 M (by rw [abs_of_nonneg hM0]; exact hM1), integral_neg] at hneg
    have hDs := hD s has hst
    simp only [← hc] at hDs
    have hIs : ∫ x, Ir s x ∂vertexLaw ν = q s - Q s - c * (q a - p) := by
      rw [hDs]; simp only [hIdef, ← hc]; ring
    rw [hIs] at hneg
    have hκ0 : 0 ≤ κ := by
      simp only [hκ, sub_nonneg]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    refine max_le (mul_nonneg hκ0 hM0) ?_
    have : (1 - c) * M ≤ κ * M := mul_le_mul_of_nonneg_right (by linarith) hM0
    nlinarith [hgap, hc0]
  have hMκ : M ≤ κ * M := ciSup_le fun s => hstep s s.2.1 s.2.2
  have hκ1 : κ < 1 := by simp only [hκ]; linarith [Real.exp_pos (-r * (t - a))]
  have hM : M ≤ 0 := by nlinarith
  have hDnn : ∀ s, a ≤ s → s ≤ t → 0 ≤ q s - Q s := fun s has hst => by
    have := hle ⟨s, has, hst⟩; simp only at this; linarith
  -- step 2: strict inequality at `t`
  have hIt : 0 ≤ ∫ x, Ir t x ∂vertexLaw ν := by
    refine integral_nonneg_of_ae ((ae_vertex_clock ν).mono fun x hx => ?_)
    rw [Pi.zero_apply, hIdef]
    dsimp only
    split_ifs with hcx hV
    · obtain ⟨hτ1, hτ2⟩ := hpt t hat.le le_rfl x hx.1 hcx
      exact mul_nonneg (by linarith [(hq (t - -Real.log x.1 / r)).2]) (hDnn _ hτ1 hτ2)
    · exact le_refl 0
    · exact le_refl 0
  have hDt := hD t hat.le le_rfl
  have hpos : 0 < Real.exp (-r * (t - a)) * (q a - p) :=
    mul_pos (Real.exp_pos _) (by linarith)
  have : ∫ x, Ir t x ∂vertexLaw ν = q t - Q t - Real.exp (-r * (t - a)) * (q a - p) := by
    rw [hDt]; simp only [hIdef]; ring
  linarith

private lemma survProb_mem (k : Regime) (s : ℝ) :
    0 ≤ survProb ν birth death k s ∧ survProb ν birth death k s ≤ 1 := by
  have := isProbabilityMeasure_noiseLaw ν
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [survProb, ← ENNReal.toReal_one]
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr prob_le_one

private lemma fsurvProb_mem (a : ℝ) (j k : Regime) (s : ℝ) :
    0 ≤ fsurvProb ν birth death a j k s ∧ fsurvProb ν birth death a j k s ≤ 1 := by
  have := isProbabilityMeasure_noiseLaw ν
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [fsurvProb, ← ENNReal.toReal_one]
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr prob_le_one

omit [MeasurableSpace Regime] in
private lemma stepOrd_nonneg (k : Regime) {q : ℝ → ℝ} (hq : ∀ s, 0 ≤ q s ∧ q s ≤ 1) (s : ℝ)
    (x : unitInterval × unitInterval × unitInterval × Regime) :
    0 ≤ stepOrd birth death k q s x := by
  unfold stepOrd; split_ifs
  · exact zero_le_one
  · nlinarith [hq (s - -Real.log x.1 / ((birth k : ℝ) + death k))]
  · exact le_refl 0

omit [MeasurableSpace Regime] in
private lemma stepForced_nonneg (k : Regime) {p : ℝ} (hp : 0 ≤ p) {Q q : ℝ → ℝ}
    (hQ : ∀ s, 0 ≤ Q s ∧ Q s ≤ 1) (hq : ∀ s, 0 ≤ q s ∧ q s ≤ 1) (a s : ℝ)
    (x : unitInterval × unitInterval × unitInterval × Regime) :
    0 ≤ stepForced birth death k p Q q a s x := by
  unfold stepForced; split_ifs
  · exact hp
  · nlinarith [hq (s - -Real.log x.1 / ((birth k : ℝ) + death k)),
      hQ (s - -Real.log x.1 / ((birth k : ℝ) + death k))]
  · exact le_refl 0

variable (hbirth : Measurable birth) (hdeath : Measurable death)
include hbirth hdeath

private lemma measurable_survProb (k : Regime) : Measurable (survProb ν birth death k) := by
  have := isProbabilityMeasure_noiseLaw ν
  exact (measurable_measure_prodMk_right (μ := noiseLaw ν)
    (measurableSet_survAt_joint hbirth hdeath k)).ennreal_toReal

private lemma measurable_fsurvProb (a : ℝ) (j k : Regime) :
    Measurable (fsurvProb ν birth death a j k) := by
  have := isProbabilityMeasure_noiseLaw ν
  exact (measurable_measure_prodMk_right (μ := noiseLaw ν)
    (measurableSet_fsurvAt_joint hbirth hdeath a j k)).ennreal_toReal

/-- First-step formula for the ordinary survival probability, as a real integral. -/
private lemma survProb_eq_integral (k : Regime) (s : ℝ)
    (hres : ∀ τ ≤ s, noiseLaw ν (resAt birth death k τ)ᶜ = 0) :
    survProb ν birth death k s =
      ∫ x, stepOrd birth death k (survProb ν birth death k) s x ∂vertexLaw ν := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x =>
      stepOrd_nonneg k (survProb_mem ν k) s x)
    ((measurable_stepOrd k (measurable_survProb ν hbirth hdeath k) s).aestronglyMeasurable),
    ← noiseLaw_survAt ν hbirth hdeath k s hres]
  rfl

/-- First-step formula for the forced survival probability, as a real integral. -/
private lemma fsurvProb_eq_integral (a : ℝ) (j k : Regime) (s : ℝ)
    (hres : ∀ τ ≤ s, noiseLaw ν (resAt birth death k τ)ᶜ = 0)
    (hfres : ∀ τ ≤ s, noiseLaw ν (fresAt birth death a j k τ)ᶜ = 0) :
    fsurvProb ν birth death a j k s =
      ∫ x, stepForced birth death k (survProb ν birth death j a)
        (fsurvProb ν birth death a j k) (survProb ν birth death k) a s x ∂vertexLaw ν := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x =>
      stepForced_nonneg k (survProb_mem ν j a).1 (fsurvProb_mem ν a j k) (survProb_mem ν k) a s x)
    ((measurable_stepForced k _ (measurable_fsurvProb ν hbirth hdeath a j k)
      (measurable_survProb ν hbirth hdeath k) a s).aestronglyMeasurable),
    ← noiseLaw_fsurvAt ν hbirth hdeath a j k s hres hfres]
  rfl

end Analysis

/-! ### Almost-sure resolution and the gap at the forced age -/

section AlmostSure

variable [MeasurableSpace Regime] (ν : Measure Regime) [IsProbabilityMeasure ν]
  {birth death : Regime → ℝ≥0} (hbirth : Measurable birth) (hdeath : Measurable death)
include hbirth hdeath

omit [IsProbabilityMeasure ν] hbirth hdeath in
private lemma res_null {k : Regime} {s₀ : ℝ}
    (hfin : ∀ᵐ u ∂noiseLaw ν, ∃ d g, truncatedSample birth death 0 1 u d 0 k s₀ = some g) :
    ∀ τ ≤ s₀, noiseLaw ν (resAt birth death k τ)ᶜ = 0 := by
  intro τ hτ
  refine measure_mono_null (fun u hu => ?_) (ae_iff.mp hfin)
  rintro ⟨d, g, hg⟩
  apply hu
  obtain ⟨g', hg'⟩ := truncatedSample_res_anti hτ hg
  exact ⟨d, g', hg'⟩

omit hbirth hdeath in
private lemma eval_null {S : Set (unitInterval × unitInterval × unitInterval × Regime)}
    (hS : MeasurableSet S) (h : vertexLaw ν S = 0) (x : ℕ) :
    noiseLaw ν ((fun u : Noise Regime => u x) ⁻¹' S) = 0 := by
  rw [← Measure.map_apply (measurable_pi_apply x) hS, noiseLaw_eq,
    Measure.infinitePi_map_eval]
  exact h

private lemma fres_null {a : ℝ} (ha : 0 ≤ a) {i j : Regime} {t : ℝ}
    (hfi : ∀ᵐ u ∂noiseLaw ν, ∃ d g, truncatedSample birth death 0 1 u d 0 i t = some g)
    (hfj : ∀ᵐ u ∂noiseLaw ν, ∃ d g, truncatedSample birth death 0 1 u d 0 j a = some g) :
    ∀ τ ≤ t, noiseLaw ν (fresAt birth death a j i τ)ᶜ = 0 := by
  intro τ hτ
  have hx : ∀ x : ℕ, noiseLaw ν {u | ¬∃ d g, truncatedSample birth death 0 1 u d x j a = some g}
      = 0 := by
    intro x
    have hpre : {u : Noise Regime | ¬∃ d g, truncatedSample birth death 0 1 u d x j a = some g} =
        (fun u : Noise Regime => fun n => u (sub x n)) ⁻¹' (resAt birth death j a)ᶜ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, resAt, resSet]
      conv_lhs => rw [show x = sub x 0 from (sub_zero x).symm]
      simp only [truncatedSample_sub]
    rw [hpre, (measurePreserving_reindex ν (sub x) (sub_injective x)).measure_preimage
      (measurableSet_resAt hbirth hdeath j a).compl.nullMeasurableSet]
    exact res_null ν hfj a le_rfl
  refine measure_mono_null (t := (resAt birth death i τ)ᶜ ∪
    ⋃ x : ℕ, {u | ¬∃ d g, truncatedSample birth death 0 1 u d x j a = some g}) ?_ ?_
  · intro u hu
    by_contra hcon
    rw [Set.mem_union, not_or, Set.mem_compl_iff, not_not] at hcon
    obtain ⟨hr, hj⟩ := hcon
    have hj' : ∀ x, ∃ d g, truncatedSample birth death 0 1 u d x j a = some g := fun x => by
      by_contra h; exact hj (Set.mem_iUnion.mpr ⟨x, h⟩)
    obtain ⟨d, g, hg⟩ := hr
    obtain ⟨d', g', hg'⟩ := forced_res_of_res ha hj' hg
    exact hu ⟨d', g', hg'⟩
  · exact measure_union_null (res_null ν hfi τ hτ) (measure_iUnion_null hx)

omit hbirth hdeath in
/-- Almost every noise has all choice and sampling uniforms below `1`. -/
private lemma good_null :
    noiseLaw ν {u : Noise Regime | ¬ ∀ x, ((u x).2.1 : ℝ) < 1 ∧ ((u x).2.2.1 : ℝ) < 1} = 0 := by
  have hS : MeasurableSet {y : unitInterval × unitInterval × unitInterval × Regime |
      (y.2.1 : ℝ) < 1 ∧ (y.2.2.1 : ℝ) < 1}ᶜ :=
    ((measurableSet_lt (measurable_subtype_coe.comp measurable_snd.fst) measurable_const).inter
      (measurableSet_lt (measurable_subtype_coe.comp measurable_snd.snd.fst)
        measurable_const)).compl
  have h0 : vertexLaw ν {y : unitInterval × unitInterval × unitInterval × Regime |
      (y.2.1 : ℝ) < 1 ∧ (y.2.2.1 : ℝ) < 1}ᶜ = 0 := ae_iff.mp (ae_vertex_good ν)
  refine measure_mono_null (fun u hu => ?_) (measure_iUnion_null fun x => eval_null ν hS h0 x)
  simp only [Set.mem_ofPred_eq, not_forall] at hu
  obtain ⟨x, hx⟩ := hu
  exact Set.mem_iUnion.mpr ⟨x, hx⟩

omit hbirth hdeath in
private lemma volume_unitInterval_pos {e₁ e₂ : ℝ} (h0 : 0 ≤ e₁) (h12 : e₁ < e₂) (h1 : e₂ ≤ 1) :
    0 < (volume : Measure unitInterval) {U : unitInterval | e₁ ≤ (U : ℝ) ∧ (U : ℝ) < e₂} := by
  rw [unitInterval.volume_apply]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ico e₁ e₂) fun y hy =>
    ⟨⟨y, le_trans h0 hy.1, le_trans hy.2.le h1⟩, ⟨hy.1, hy.2⟩, rfl⟩)
  rw [Real.volume_Ico, ENNReal.ofReal_pos]; linarith

omit hbirth hdeath in
/-- With equal birth rates, a strictly larger death rate strictly lowers the survival
probability at any positive horizon. -/
private lemma survProb_gap {i j : Regime} (hb : birth i = birth j) (hd : death i < death j)
    {a : ℝ} (ha : 0 < a) (hres : noiseLaw ν (resAt birth death i a)ᶜ = 0) :
    survProb ν birth death j a < survProb ν birth death i a := by
  have := isProbabilityMeasure_noiseLaw ν
  have hμ : (death i : ℝ) < death j := by exact_mod_cast hd
  have hμi : (0 : ℝ) ≤ death i := (death i).2
  have hlam : (0 : ℝ) ≤ birth i := (birth i).2
  set ri : ℝ := (birth i : ℝ) + death i with hri
  set rj : ℝ := (birth i : ℝ) + death j with hrj
  have hrj0 : 0 < rj := by linarith
  have hri0 : 0 ≤ ri := by linarith
  set e₁ := Real.exp (-rj * a) with he₁
  set e₂ := Real.exp (-ri * a) with he₂
  set l := (birth i : ℝ) / rj with hl
  have he₁0 : 0 < e₁ := Real.exp_pos _
  have he₁₂ : e₁ < e₂ := Real.exp_lt_exp.mpr (by nlinarith)
  have he₂1 : e₂ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hl0 : 0 ≤ l := div_nonneg hlam hrj0.le
  have hl1 : l < 1 := by rw [hl, div_lt_one hrj0]; linarith
  set C : Set (Noise Regime) :=
    {u | e₁ ≤ ((u 0).1 : ℝ) ∧ ((u 0).1 : ℝ) < e₂ ∧ l ≤ ((u 0).2.1 : ℝ)} with hC
  set G : Set (Noise Regime) := {u | ∀ x, ((u x).2.1 : ℝ) < 1 ∧ ((u x).2.2.1 : ℝ) < 1}
  have hCm : MeasurableSet C := by
    have hU : Measurable fun u : Noise Regime => ((u 0).1 : ℝ) :=
      measurable_subtype_coe.comp (measurable_pi_apply 0).fst
    have hV : Measurable fun u : Noise Regime => ((u 0).2.1 : ℝ) :=
      measurable_subtype_coe.comp (measurable_pi_apply 0).snd.fst
    exact (measurableSet_le measurable_const hU).inter ((measurableSet_lt hU measurable_const).inter
      (measurableSet_le measurable_const hV))
  -- the root event of `C` makes the first regime a sampled tip and kills the second
  have hCsurv : ∀ u ∈ C, u ∈ G → u ∈ survAt birth death i a ∧ u ∉ survAt birth death j a := by
    intro u hu hG
    obtain ⟨hU1, hU2, hV⟩ := hu
    obtain ⟨hV1, hT1⟩ := hG 0
    have hU0 : 0 < ((u 0).1 : ℝ) := lt_of_lt_of_le he₁0 hU1
    have hlogj : -rj * a ≤ Real.log (u 0).1 := by
      rw [← Real.log_exp (-rj * a)]; exact Real.log_le_log he₁0 hU1
    have hlogi : Real.log (u 0).1 < -ri * a := by
      rw [← Real.log_exp (-ri * a)]; exact Real.log_lt_log hU0 hU2
    constructor
    · rw [mem_survAt_iff]
      refine Or.inl ⟨?_, hT1⟩
      by_cases hr0 : ri = 0
      · exact Or.inl hr0
      · right
        have hrpos : 0 < ri := lt_of_le_of_ne hri0 (Ne.symm hr0)
        rw [lt_div_iff₀ hrpos]; nlinarith
    · rw [mem_survAt_iff, ← hb]
      have hnt : ¬(rj = 0 ∨ a < -Real.log (u 0).1 / rj) := by
        simp only [hrj0.ne', false_or, not_lt]
        rw [div_le_iff₀ hrj0]; nlinarith
      simp only [← hrj, hnt, false_and, false_or, not_false_eq_true, true_and]
      rintro (⟨hB, _⟩ | ⟨_, hD, _⟩)
      · exact absurd hB (not_lt.mpr hV)
      · exact hD (by rw [div_self hrj0.ne']; exact hV1)
  -- the coupling, on good noise resolved in the first regime
  have hcpl : ∀ u ∈ G, u ∈ resAt birth death i a → u ∈ survAt birth death j a →
      u ∈ survAt birth death i a := by
    rintro u hG ⟨d₁, h₁⟩ ⟨d₂, h₂⟩
    exact ⟨max d₁ d₂, coupling_surv hb hd hG le_rfl (survSet_mono h₂ (le_max_right _ _))
      (resSet_mono h₁ (le_max_left _ _))⟩
  set N := Gᶜ ∪ (resAt birth death i a)ᶜ
  have hN : noiseLaw ν N = 0 := measure_union_null (good_null ν) hres
  have hsub : survAt birth death j a ∪ C ⊆ survAt birth death i a ∪ N := by
    intro u hu
    by_cases hG : u ∈ G
    · by_cases hR : u ∈ resAt birth death i a
      · left
        rcases hu with h | h
        · exact hcpl u hG hR h
        · exact (hCsurv u h hG).1
      · exact Or.inr (Or.inr hR)
    · exact Or.inr (Or.inl hG)
  have hinter : survAt birth death j a ∩ C ⊆ N := by
    rintro u ⟨hA, hCu⟩
    by_contra hcon
    simp only [N, Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hcon
    exact (hCsurv u hCu hcon.1).2 hA
  have hCpos : 0 < noiseLaw ν C := by
    have hC0 : C = (fun u : Noise Regime => u 0) ⁻¹'
        ({U : unitInterval | e₁ ≤ (U : ℝ) ∧ (U : ℝ) < e₂} ×ˢ
          ({V : unitInterval | l ≤ (V : ℝ)} ×ˢ (Set.univ : Set (unitInterval × Regime)))) := by
      ext u; simp [hC, and_assoc]
    rw [hC0, ← Measure.map_apply (measurable_pi_apply 0), noiseLaw_eq,
      Measure.infinitePi_map_eval, vertexLaw, Measure.prod_prod, Measure.prod_prod,
      measure_univ, mul_one]
    · refine ENNReal.mul_pos (volume_unitInterval_pos he₁0.le he₁₂ he₂1).ne'
        (ne_of_gt ?_)
      have := volume_unitInterval_pos hl0 hl1 le_rfl
      exact lt_of_lt_of_le this (measure_mono fun V hV => hV.1)
    · exact ((measurableSet_le measurable_const measurable_subtype_coe).inter
        (measurableSet_lt measurable_subtype_coe measurable_const)).prod
        ((measurableSet_le measurable_const measurable_subtype_coe).prod MeasurableSet.univ)
  have hineq : noiseLaw ν (survAt birth death j a) + noiseLaw ν C ≤
      noiseLaw ν (survAt birth death i a) := by
    rw [← measure_union_add_inter _ hCm, measure_mono_null hinter hN, add_zero]
    calc noiseLaw ν (survAt birth death j a ∪ C) ≤ noiseLaw ν (survAt birth death i a ∪ N) :=
          measure_mono hsub
      _ ≤ noiseLaw ν (survAt birth death i a) + noiseLaw ν N := measure_union_le _ _
      _ = _ := by rw [hN, add_zero]
  have hlt : noiseLaw ν (survAt birth death j a) < noiseLaw ν (survAt birth death i a) :=
    lt_of_lt_of_le (ENNReal.lt_add_right (measure_ne_top _ _) hCpos.ne') hineq
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr hlt

end AlmostSure

/-! ### Identifying the quantities of the statement -/

section Identify

variable [MeasurableSpace Regime] (ν : Measure Regime) [IsProbabilityMeasure ν]
  {birth death : Regime → ℝ≥0}

omit [MeasurableSpace Regime] in
private lemma survAt_eq (k : Regime) (s : ℝ) :
    survAt birth death k s = {u | sampledGenealogy birth death 0 1 k s u ≠ none} := by
  ext u
  simp only [survAt, survSet, Set.mem_ofPred_eq, sampledGenealogy_ne_none_iff]

omit [MeasurableSpace Regime] in
private lemma fsurvAt_eq (a : ℝ) (j k : Regime) (s : ℝ) :
    fsurvAt birth death a j k s = {u | forcedShiftGenealogy birth death 0 1 k j s a u ≠ none} := by
  ext u
  simp only [fsurvAt, fsurvSet, Set.mem_ofPred_eq, forcedShiftGenealogy_ne_none_iff]

variable (hbirth : Measurable birth) (hdeath : Measurable death)
include hbirth hdeath

private lemma E_eq (k : Regime) (s : ℝ) :
    E ν birth death 0 1 k s = 1 - survProb ν birth death k s := by
  have := isProbabilityMeasure_noiseLaw ν
  have hset : {u | sampledGenealogy birth death 0 1 k s u = none} = (survAt birth death k s)ᶜ := by
    rw [survAt_eq]; ext u; simp
  rw [E, hset, measure_compl (measurableSet_survAt hbirth hdeath k s) (measure_ne_top _ _),
    measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
    survProb]

omit [IsProbabilityMeasure ν] hbirth hdeath in
private lemma forcedShiftSurvival_eq (i j : Regime) (t a : ℝ) :
    forcedShiftSurvival ν birth death 0 i j t a = fsurvProb ν birth death a j i t := by
  rw [forcedShiftSurvival, fsurvProb, fsurvAt_eq]

omit hbirth hdeath in
private lemma forcedShiftCrownSurvival_eq (i j : Regime) (t a : ℝ) :
    forcedShiftCrownSurvival ν birth death 0 i j t a =
      fsurvProb ν birth death a j i t * survProb ν birth death i t := by
  have := isProbabilityMeasure_noiseLaw ν
  have hset : {u : Noise Regime × Noise Regime |
      forcedShiftGenealogy birth death 0 1 i j t a u.1 ≠ none ∧
        sampledGenealogy birth death 0 1 i t u.2 ≠ none} =
      fsurvAt birth death a j i t ×ˢ survAt birth death i t := by
    rw [fsurvAt_eq, survAt_eq]; rfl
  rw [forcedShiftCrownSurvival, hset, Measure.prod_prod, ENNReal.toReal_mul, fsurvProb,
    survProb]

/-- The forced survival probability is strictly below the ordinary one. -/
private lemma fsurvProb_lt_survProb
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death 0 1 u d 0 i t = some g)
    {i j : Regime} {a t : ℝ} (ha : 0 < a) (hat : a < t) (hb : birth i = birth j)
    (hd : death i < death j) :
    fsurvProb ν birth death a j i t < survProb ν birth death i t := by
  have hres : ∀ τ ≤ t, noiseLaw ν (resAt birth death i τ)ᶜ = 0 :=
    res_null ν (hfinite i t (by linarith))
  have hfres : ∀ τ ≤ t, noiseLaw ν (fresAt birth death a j i τ)ᶜ = 0 :=
    fres_null ν hbirth hdeath ha.le (hfinite i t (by linarith)) (hfinite j a ha.le)
  have hgap := survProb_gap ν hb hd ha (hres a hat.le)
  set q := survProb ν birth death i
  set Q := fsurvProb ν birth death a j i
  set p := survProb ν birth death j a
  have hqs : ∀ s ≤ t, q s = ∫ x, stepOrd birth death i q s x ∂vertexLaw ν := fun s hs =>
    survProb_eq_integral ν hbirth hdeath i s fun τ hτ => hres τ (hτ.trans hs)
  have hQs : ∀ s ≤ t, Q s = ∫ x, stepForced birth death i p Q q a s x ∂vertexLaw ν :=
    fun s hs => fsurvProb_eq_integral ν hbirth hdeath a j i s (fun τ hτ => hres τ (hτ.trans hs))
      (fun τ hτ => hfres τ (hτ.trans hs))
  by_cases hr : (birth i : ℝ) + death i = 0
  · -- with no events in the root regime, the forced lineage always reaches the forced age
    have hq1 : ∀ s ≤ t, q s = 1 := fun s hs => by
      rw [hqs s hs]
      simp [stepOrd, hr]
    have hQp : Q t = p := by
      rw [hQs t le_rfl]
      simp [stepForced, hr]
    rw [hQp, hq1 t le_rfl]
    have := hq1 a hat.le
    linarith
  have hrpos : 0 < (birth i : ℝ) + death i :=
    lt_of_le_of_ne (by positivity) (Ne.symm hr)
  exact lt_of_renewal ν i (measurable_survProb ν hbirth hdeath i)
    (measurable_fsurvProb ν hbirth hdeath a j i) (survProb_mem ν i) (fsurvProb_mem ν a j i)
    hat hrpos hgap fun s has hst =>
      D_identity ν i (survProb_mem ν j a) (measurable_survProb ν hbirth hdeath i)
        (measurable_fsurvProb ν hbirth hdeath a j i) (survProb_mem ν i) (fsurvProb_mem ν a j i)
        ha has hrpos (hqs s hst) (hqs a hat.le) (hQs s hst)

end Identify

end Helpers

/-- **Crown-survival conditioning of a rate-shift likelihood.** The MEA scheme (the source's
Equation (3)) divides the branchwise likelihood, including speciation factors, by `(1 -
E_R(t₀))²`, computed from the root regime, the background shift rate and the shift law, not from
the shifts placed on the history. Every valid augmentation with the same root regime and crown
age gets the same positive divisor whenever `1 - E_R(t₀) > 0`.

The divisor ignores the augmentation, even for a history with a shift to a regime with high
extinction on one crown lineage. For a precise sufficient case, assume no background shifts, equal
birth rates in the root and shifted regimes, a strictly larger death rate in the shifted regime, and
`0 < a < t₀`. The forced shift follows the first daughter at each earlier birth, leaving side
daughters unshifted. Its survival probability is defined by the branching noise, is strictly below
`1 - E_R(t₀)`, and gives a strictly smaller probability of both crown lineages surviving than the
unchanged divisor. Almost-sure resolution of the forced construction is included in this comparison,
rather than assuming the survival inequality.

Complete sampling identifies the prerequisite's no-sampled-descendant probability with extinction.
Regime law, rates, and background shift rate are fixed; rates are measurable and the ordinary
construction resolves almost surely at finite horizons. `B i a` is a nonnegative unit-terminal
backward solution; multiplying by the younger boundary likelihood gives a branch's `D`. The
normalization is required on valid histories with positive reference survival.

Sources: D. L. Rabosky, J. S. Mitchell and J. Chang, "Is BAMM flawed? Theoretical and practical
concerns in the analysis of multi-rate diversification models", Systematic Biology (2017),
https://doi.org/10.1093/sysbio/syx037, section "Likelihoods of Rate-Shift Models", subsection
"Likelihood of Rate Shifts under MEA", equations (1)–(3), Table 2; S. Nee, R. M. May and P. H.
Harvey, "The reconstructed evolutionary process", Philosophical Transactions of the Royal Society B
(1994). -/
@[no_expose] public noncomputable def crown_survival_conditioning {Regime : Type*}
    [MeasurableSpace Regime]
    (ν : Measure Regime) [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (hbirth : Measurable birth) (hdeath : Measurable death)
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death η 1 u d 0 i t = some g)
    (B : Regime → ℝ → ℝ → ℝ)
    (hB : ∀ i a t, 0 ≤ a → a ≤ t →
      HasDerivWithinAt (B i a)
        (-((birth i : ℝ) + death i + η) * B i a t +
          2 * birth i * B i a t * E ν birth death η 1 i t) (Ici a) t)
    (hterminal : ∀ i a, 0 ≤ a → B i a a = 1)
    (hnonneg : ∀ i a t, 0 ≤ a → a ≤ t → 0 ≤ B i a t) :
    { Lc : CrownHistory Regime → ℝ //
      (∀ h, h.Valid → 0 < 1 - E ν birth death η 1 h.rootRegime h.crownAge →
        0 < survivalDivisor ν birth death η h ∧
        Lc h = h.likelihood birth B /
          (1 - E ν birth death η 1 h.rootRegime h.crownAge) ^ 2) ∧
      (∀ h₁ h₂, h₁.Valid → h₂.Valid →
        0 < 1 - E ν birth death η 1 h₁.rootRegime h₁.crownAge →
        h₁.rootRegime = h₂.rootRegime → h₁.crownAge = h₂.crownAge →
        survivalDivisor ν birth death η h₁ = survivalDivisor ν birth death η h₂ ∧
        Lc h₂ = h₂.likelihood birth B / survivalDivisor ν birth death η h₁) ∧
      (η = 0 → ∀ i j a t, 0 < a → a < t → birth i = birth j → death i < death j →
        0 < 1 - E ν birth death η 1 i t →
        (∀ᵐ u ∂noiseLaw ν, ∃ d g,
          truncatedForcedShiftSample birth death η 1 u a j d 0 i t = some g) ∧
        forcedShiftSurvival ν birth death η i j t a < 1 - E ν birth death η 1 i t ∧
        forcedShiftCrownSurvival ν birth death η i j t a =
          forcedShiftSurvival ν birth death η i j t a * (1 - E ν birth death η 1 i t) ∧
        forcedShiftCrownSurvival ν birth death η i j t a <
          survivalDivisor ν birth death η (singleShiftHistory i j t a)) } := by
  have _ := hB
  have _ := hterminal
  have _ := hnonneg
  refine ⟨fun h => h.likelihood birth B / (1 - E ν birth death η 1 h.rootRegime h.crownAge) ^ 2,
    fun h _ hpos => ⟨pow_pos hpos 2, rfl⟩, fun h₁ h₂ _ _ _ hroot hage => ?_,
    fun hη i j a t ha hat hb hd hpos => ?_⟩
  · have hS : survivalDivisor ν birth death η h₁ = survivalDivisor ν birth death η h₂ := by
      simp only [survivalDivisor, hroot, hage]
    refine ⟨hS, ?_⟩
    rw [hS]
    rfl
  · subst hη
    have hE := E_eq ν hbirth hdeath i t
    have hlt := fsurvProb_lt_survProb ν hbirth hdeath hfinite ha hat hb hd
    have hS := forcedShiftSurvival_eq ν (birth := birth) (death := death) i j t a
    have hC := forcedShiftCrownSurvival_eq ν (birth := birth) (death := death) i j t a
    have hq : 0 < survProb ν birth death i t := by linarith
    refine ⟨ae_iff.mpr (fres_null ν hbirth hdeath ha.le (hfinite i t (by linarith))
      (hfinite j a ha.le) t le_rfl), ?_, ?_, ?_⟩
    · rw [hS, hE]; linarith
    · rw [hC, hS, hE]; ring
    · rw [hC, survivalDivisor, singleShiftHistory, hE]
      simp only [sub_sub_cancel, sq]
      exact mul_lt_mul_of_pos_right hlt hq

end WantedExt.Biology.CrownSurvivalConditioningWanted
