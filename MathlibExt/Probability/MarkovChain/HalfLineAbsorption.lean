/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-!
# Absorption of a nearest-neighbor walk on the half-line

Finite-horizon hitting probabilities select the decaying solution of the harmonic equations.
The boundary condition at infinity is essential: the constant one is harmonic as well.
-/

@[expose] public section

open Filter Topology

namespace MathlibExt.Probability.BirthDeathChain

/-- Probability of hitting zero within `t` steps starting at `n`: at time zero it is the
indicator of zero. Zero absorbs; from `k + 1` the walk moves up with probability `p k` and
otherwise down. For arbitrary real weights the same recursion is defined algebraically.

Sources: R. Durrett, *Probability: Theory and Examples*, 5th ed., §5.3 (birth–death chains).
-/
noncomputable def hitZeroWithin (p : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | _ + 1, 0 => 1
  | t + 1, k + 1 => p k * hitZeroWithin p t (k + 2) + (1 - p k) * hitZeroWithin p t k

private theorem hit_zero (p : ℕ → ℝ) (t : ℕ) : hitZeroWithin p t 0 = 1 := by
  cases t <;> rfl

/-- A nonnegative harmonic function on the half-line, equal to one at zero and tending to zero
at infinity, is the eventual probability of hitting zero: finite-horizon probabilities converge
to it from each initial state. From `k + 1` the up probability `p k` is positive and at most one.

Sources: derived here by monotone convergence and the first-step equations; see R. Durrett,
*Probability: Theory and Examples*, 5th ed., §5.3.
-/
theorem tendsto_hitZeroWithin_of_harmonic {p f : ℕ → ℝ} (hp : ∀ k, 0 < p k ∧ p k ≤ 1)
    (hf : ∀ k, 0 ≤ f k) (hzero : f 0 = 1) (hinf : Tendsto f atTop (𝓝 0))
    (hh : ∀ k, f (k + 1) = p k * f (k + 2) + (1 - p k) * f k) (i : ℕ) :
    Tendsto (fun t => hitZeroWithin p t i) atTop (𝓝 (f i)) ∧
      (⨆ t, hitZeroWithin p t i) = f i := by
  have hm {u v : ℕ → ℝ} (h : ∀ k, u k ≤ v k) (k : ℕ) :
      p k * u (k + 2) + (1 - p k) * u k ≤ p k * v (k + 2) + (1 - p k) * v k :=
    add_le_add (mul_le_mul_of_nonneg_left (h _) (hp k).1.le)
      (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr (hp k).2))
  have hnon (t : ℕ) : ∀ k, 0 ≤ hitZeroWithin p t k := by
    induction t with
    | zero => intro k; simp [hitZeroWithin]; split <;> norm_num
    | succ t ih =>
      intro k
      cases k with
      | zero => rw [hit_zero]; norm_num
      | succ k => simpa [hitZeroWithin] using hm (u := fun _ => 0) ih k
  have hmono (t : ℕ) : ∀ k, hitZeroWithin p t k ≤ hitZeroWithin p (t + 1) k := by
    induction t with
    | zero =>
      intro k
      cases k with
      | zero => simp only [hit_zero, le_refl]
      | succ k => exact hnon 1 (k + 1)
    | succ t ih =>
      intro k
      cases k with
      | zero => simp only [hit_zero, le_refl]
      | succ k => exact hm ih k
  have hbound (t : ℕ) : ∀ k, hitZeroWithin p t k ≤ f k := by
    induction t with
    | zero => intro k; cases k with
              | zero => exact hzero.ge
              | succ k => exact hf _
    | succ t ih =>
      intro k
      cases k with
      | zero => simpa only [hit_zero] using hzero.ge
      | succ k => exact (hm ih k).trans_eq (hh k).symm
  let g (k : ℕ) := ⨆ t, hitZeroWithin p t k
  have hlim (k : ℕ) : Tendsto (fun t => hitZeroWithin p t k) atTop (𝓝 (g k)) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun t => hmono t k)
      ⟨f k, fun _ ⟨t, ht⟩ => ht ▸ hbound t k⟩
  have hg0 : g 0 = 1 := tendsto_nhds_unique (hlim 0) (by simpa only [hit_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  have hg (k : ℕ) : g (k + 1) = p k * g (k + 2) + (1 - p k) * g k :=
    tendsto_nhds_unique ((hlim (k + 1)).comp (tendsto_add_atTop_nat 1))
      (((hlim (k + 2)).const_mul (p k)).add ((hlim k).const_mul (1 - p k)))
  let u (k : ℕ) := f k - g k
  have hu (k : ℕ) : 0 ≤ u k := sub_nonneg.mpr (le_of_tendsto (hlim k)
    (Eventually.of_forall fun t => hbound t k))
  have hstep (k : ℕ) : u k ≤ u (k + 1) := by
    induction k with
    | zero => simpa [u, hzero, hg0] using hu 1
    | succ k ih =>
      have hbal : p k * (u (k + 2) - u (k + 1)) = (1 - p k) * (u (k + 1) - u k) := by
        dsimp [u]
        linarith only [hh k, hg k]
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
        (hbal.ge.trans' (mul_nonneg (sub_nonneg.mpr (hp k).2) (sub_nonneg.mpr ih))) (hp k).1)
  have hui : u i ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hinf <|
    (eventually_ge_atTop i).mono fun k hk => (monotone_nat_of_le_succ hstep hk).trans
      (sub_le_self _ (ge_of_tendsto (hlim k) (Eventually.of_forall fun t => hnon t k)))
  have he : f i = g i := sub_eq_zero.mp (le_antisymm hui (hu i))
  exact ⟨he ▸ hlim i, he.symm⟩

open MeasureTheory

/-- The transition average of `g` for a half-line walk: zero absorbs, and from `k+1` the up
weight is `p k`, the down weight `1-p k`. The formula also accepts arbitrary real weights.

Sources: R. Durrett, *Probability: Theory and Examples*, 5th ed., §5.3.
-/
noncomputable def halfLineMean (p g : ℕ → ℝ) : ℕ → ℝ
  | 0 => g 0
  | k + 1 => p k * g (k + 2) + (1 - p k) * g k

/-- On a finite measure space, let `X` be adapted to a discrete-time filtration and have the
conditional half-line transition rule with weights `p` for all test functions of absolute value
at most one. If `f` is such a function and is harmonic at every positive state, then `f(Xₜ)` is
a martingale. No restriction on the initial distribution is needed.

Sources: R. Durrett, *Probability: Theory and Examples*, 5th ed., §§4.2, 5.3; derived here
from the one-step conditional expectation rule.
-/
theorem martingale_halfLine_of_harmonic {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m} {X : ℕ → Ω → ℕ}
    {p f : ℕ → ℝ} (hX : Adapted ℱ X) (hf : ∀ k, |f k| ≤ 1)
    (hstep : ∀ t (g : ℕ → ℝ), (∀ k, |g k| ≤ 1) →
      μ[fun ω => g (X (t + 1) ω) | ℱ t] =ᵐ[μ] fun ω => halfLineMean p g (X t ω))
    (hh : ∀ k, f (k + 1) = p k * f (k + 2) + (1 - p k) * f k) :
    Martingale (fun t ω => f (X t ω)) ℱ μ := by
  have hm : Measurable f := (continuous_of_discreteTopology : Continuous f).measurable
  have had : StronglyAdapted ℱ (fun t ω => f (X t ω)) :=
    fun t => (hm.comp (hX t)).stronglyMeasurable
  apply martingale_nat had
  · intro t
    apply (integrable_const (μ := μ) (1 : ℝ)).mono'
    · exact ((had t).mono (ℱ.le t)).aestronglyMeasurable
    · exact Eventually.of_forall fun ω => hf (X t ω)
  · intro t
    filter_upwards [hstep t f hf] with ω hω
    rw [hω]; cases X t ω with
    | zero => rfl
    | succ k => exact hh k

end MathlibExt.Probability.BirthDeathChain
