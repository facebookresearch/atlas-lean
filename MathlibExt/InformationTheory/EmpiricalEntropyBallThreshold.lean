/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.Linarith

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators

namespace InformationTheory

private theorem entropyBall_frequency {α : Type*} [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsProbabilityMeasure ν] (a : α) :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ => ν)),
      Tendsto (fun n : ℕ =>
        (((Finset.univ.filter (fun i : Fin n => ω i = a)).card : ℝ) / (n : ℝ)))
        atTop (𝓝 (ν.real {a})) := by
  classical
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  let g : α → ℝ := ({a} : Set α).indicator (1 : α → ℝ)
  let Y (i : ℕ) (ω : ℕ → α) : ℝ := g (ω i)
  have hg : Measurable g := measurable_const.indicator (measurableSet_singleton a)
  have hgi : Integrable g ν := (integrable_const (1 : ℝ)).indicator (measurableSet_singleton a)
  have hid (i : ℕ) : IdentDistrib (Y i) g P ν := by
    have he := measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i
    have hi : IdentDistrib (Function.eval i) id P ν :=
      ⟨he.measurable.aemeasurable, measurable_id.aemeasurable,
        he.map_eq.trans Measure.map_id.symm⟩
    exact hi.comp hg
  have hind : iIndepFun Y P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => g) (fun _ => hg)
  have hs := strong_law_ae_real Y ((hid 0).symm.integrable_snd hgi)
    (fun i j hij => hind.indepFun hij) (fun i => (hid i).trans (hid 0).symm)
  have hmean : (∫ ω, Y 0 ω ∂P) = ν.real {a} :=
    (hid 0).integral_eq.trans (integral_indicator_one (measurableSet_singleton a))
  rw [hmean] at hs
  filter_upwards [hs] with ω hω
  refine hω.congr fun n => ?_
  change (∑ i ∈ Finset.range n, g (ω i)) / (n : ℝ) =
    (((Finset.univ.filter (fun i : Fin n => ω i = a)).card : ℝ) / (n : ℝ))
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => g (ω i)) n]
  simp only [g, Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, Finset.sum_boole]

private theorem entropyBall_prob_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : ℕ → Set Ω)
    (hs : ∀ n, MeasurableSet (s n)) (v : ℝ)
    (hv : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, (s n).indicator (1 : Ω → ℝ) ω = v) :
    Tendsto (fun n => P.real (s n)) atTop (𝓝 v) := by
  classical
  have hl : ∀ᵐ ω ∂P, Tendsto (fun n => (s n).indicator (1 : Ω → ℝ) ω)
      atTop (𝓝 v) := by
    filter_upwards [hv] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono fun _ h => h.symm)
  have h := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n => (s n).indicator (1 : Ω → ℝ)) (f := fun _ => v)
    (fun _ => (1 : ℝ))
    (fun n => (measurable_const.indicator (hs n)).aestronglyMeasurable)
    (integrable_const 1)
    (fun n => ae_of_all _ fun ω => by
      by_cases hω : ω ∈ s n <;> simp [hω])
    hl
  simpa only [integral_indicator_one (hs _), integral_const, probReal_univ, one_smul] using h

/-- **Product probability of an empirical-entropy ball.**
Sample $n$ letters
independently from a probability law $\nu$ on a finite alphabet. Let $B_n$
contain the words whose empirical Shannon entropy in nats is at most $r$.
The product probability of $B_n$ tends to one if $H(\nu)<r$ and to zero
if $r<H(\nu)$. Zero-probability letters are allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part IV, Exercise IV.10(c), p. 463, asks for the two probability limits
of the Fitingof ball about the zero word for product noise on a finite abelian group. Its
membership condition uses only empirical entropy; no group operation is needed here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem empirical_entropy_ball_threshold {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsProbabilityMeasure ν] (r : ℝ) :
    let H := ∑ a : α, Real.negMulLog (ν.real {a})
    let B := fun n : ℕ => {w : Fin n → α |
      (∑ a : α, Real.negMulLog
        ((((Finset.univ.filter (fun i : Fin n => w i = a)).card : ℝ) / (n : ℝ)))) ≤ r}
    (H < r → Tendsto (fun n => (Measure.pi (fun _ : Fin n => ν)).real (B n))
      atTop (𝓝 1)) ∧
    (r < H → Tendsto (fun n => (Measure.pi (fun _ : Fin n => ν)).real (B n))
      atTop (𝓝 0)) := by
  classical
  let H := ∑ a : α, Real.negMulLog (ν.real {a})
  let h (n : ℕ) (w : Fin n → α) := ∑ a : α, Real.negMulLog
    ((((Finset.univ.filter (fun i : Fin n => w i = a)).card : ℝ) / (n : ℝ)))
  let B (n : ℕ) : Set (Fin n → α) := {w | h n w ≤ r}
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  let R (n : ℕ) (ω : ℕ → α) (i : Fin n) := ω i
  have hR (n : ℕ) : MeasurePreserving (R n) P (Measure.pi (fun _ : Fin n => ν)) := by
    refine ⟨by dsimp [R]; fun_prop,?_⟩
    dsimp only [R,P];rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
        Measure.infinitePi_eq_pi]
  have hB (n : ℕ) : MeasurableSet (B n) := (B n).toFinite.measurableSet
  have hpre (n : ℕ) :
      P.real (R n ⁻¹' B n) = (Measure.pi (fun _ : Fin n => ν)).real (B n) :=
    congrArg ENNReal.toReal ((hR n).measure_preimage (hB n).nullMeasurableSet)
  have hH : ∀ᵐ ω ∂P, Tendsto (fun n => h n (R n ω)) atTop (𝓝 H) := by
    filter_upwards [ae_all_iff.mpr (entropyBall_frequency ν)] with ω hω
    apply tendsto_finsetSum
    intro a _
    exact (Real.continuous_negMulLog.tendsto (ν.real {a})).comp (hω a)
  have pass (v : ℝ)
      (hv : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        (R n ⁻¹' B n).indicator (1 : (ℕ → α) → ℝ) ω = v) :
      Tendsto (fun n => (Measure.pi (fun _ : Fin n => ν)).real (B n))
        atTop (𝓝 v) := by
    simpa only [hpre] using entropyBall_prob_limit P (fun n => R n ⁻¹' B n)
      (fun n => (hR n).measurable (hB n)) v hv
  constructor
  · intro hr
    apply pass 1
    filter_upwards [hH] with ω hω
    filter_upwards [hω.eventually (Iio_mem_nhds hr)] with n hn
    have hm : ω ∈ R n ⁻¹' B n := (show h n (R n ω) < r from hn).le
    simp [Set.indicator_of_mem hm]
  · intro hr
    apply pass 0
    filter_upwards [hH] with ω hω
    filter_upwards [hω.eventually (Ioi_mem_nhds hr)] with n hn
    have hm : ω ∉ R n ⁻¹' B n := not_le.mpr (show r < h n (R n ω) from hn)
    simp [Set.indicator_of_notMem hm]

end InformationTheory
