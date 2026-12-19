/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Topology.Order.Basic
import MathlibExt.Probability.BirkhoffErgodicL1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open MeasureTheory Filter Set Finset
open scoped Topology
open MathlibExt.Probability.BirkhoffErgodicL1

private lemma correlation_identity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → Ω} (hT : MeasurePreserving T P P)
    (A B : Set Ω) (hb : MeasurableSet B) (n : ℕ) :
    let g := B.indicator (fun _ => (1 : ℝ))
    let r := (∑ k ∈ range n, P.real (A ∩ T^[k] ⁻¹' B)) / n
    r - P.real A * P.real B = ∫ x in A, birkhoffAverage ℝ T g n x - P.real B ∂P := by
  classical
  intro g r
  have integrable_g : Integrable g P := (integrable_const 1).indicator hb
  have hi k : Integrable (fun x => g (T^[k] x)) P :=
    (hT.iterate k).integrable_comp_of_integrable integrable_g
  have terms k : (∫ x in A,g (T^[k] x) ∂P) = P.real (A ∩ T^[k] ⁻¹' B) := by
    have eq : (fun x => g (T^[k] x)) = (T^[k] ⁻¹' B).indicator (fun _ => (1:ℝ)) := by
      funext x;by_cases h : T^[k] x ∈ B <;> simp [g,Set.indicator, h]
    rw [eq,setIntegral_indicator ((hT.iterate k).measurable hb),setIntegral_const]
    simp [smul_eq_mul]
  have avg : (∫ x in A,birkhoffAverage ℝ T g n x ∂P) = r := by
    change (∫ x in A, (n:ℝ)⁻¹ * (∑ k ∈ range n,g (T^[k] x)) ∂P) = _
    rw [integral_const_mul,integral_finsetSum _ (fun k _ => (hi k).integrableOn)]
    simp_rw [terms];exact (div_eq_inv_mul ..).symm
  rw [integral_sub (integrable_birkhoffAverage_of_measurePreserving
    hT integrable_g n).integrableOn (integrable_const _),avg,setIntegral_const];rfl

/-- **Ergodicity is equivalent to Cesàro decorrelation of events.**
Let $T$ be a measurable map preserving a probability measure $P$; no invertibility is assumed.
For events $A, B$ write $T^{-k}B$ for the preimage of $B$ under the $k$-fold iterate of $T$, and
let $c_n(A,B) = \frac1n\sum_{k=0}^{n-1} P(A\cap T^{-k}B)$, which is $0$ at $n = 0$. Then $T$ is
ergodic if and only if $c_n(A,B) \to P(A)P(B)$ for all measurable $A$ and $B$. Moreover, if $T$
is ergodic, then for every measurable $B$ and every $\varepsilon > 0$ there is $N$ such that
$|c_n(A,B) - P(A)P(B)| < \varepsilon$ for all $n \ge N$ and all measurable $A$: the threshold
depends on $B$ and $\varepsilon$ only.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part II, Exercise II.12, p. 268, asks for the event-correlation criterion.
The uniformity over the first event is proved here using the integrable ergodic theorem;
the converse tests a single invariant event against itself.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem ergodic_event_correlations {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → Ω} (hT : MeasurePreserving T P P) :
    let corr := fun n (A B : Set Ω) => (∑ k ∈ range n, P.real (A ∩ T^[k] ⁻¹' B))/(n:ℝ)
    (Ergodic T P ↔ ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n => corr n A B) atTop (𝓝 (P.real A * P.real B))) ∧
    (Ergodic T P → ∀ B, MeasurableSet B → ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∀ A, MeasurableSet A → |corr n A B - P.real A * P.real B| < ε) := by
  intro corr
  have uniform (erg : Ergodic T P) (B : Set Ω) (hb : MeasurableSet B) (ε : ℝ) (he : 0<ε) := by
    let g := B.indicator (fun _ => (1:ℝ))
    have hg : Integrable g P := (integrable_const 1).indicator hb
    have mean : (∫ x,g x ∂P)=P.real B := integral_indicator_one hb
    have cv := birkhoff_ergodic_theorem_L1 erg hg
    rw [mean] at cv
    have ev := cv.eventually_lt_const he
    suffices ∀ᶠ n : ℕ in atTop, ∀ A, MeasurableSet A → |corr n A B-P.real A*P.real B|<ε from this
    filter_upwards [ev] with n hn;intro A _
    have id := correlation_identity hT A B hb n
    change corr n A B - _ = ∫ x in A,birkhoffAverage ℝ T g n x-P.real B ∂P at id
    rw [id];apply lt_of_le_of_lt _ hn
    exact (norm_integral_le_integral_norm _).trans (integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun _ => norm_nonneg _) ((integrable_birkhoffAverage_of_measurePreserving
        hT hg n).sub (integrable_const _)).norm)
  refine ⟨⟨?_,?_⟩,uniform⟩
  · intro erg A B ha hb;apply Metric.tendsto_nhds.mpr;intro ε he
    exact (uniform erg B hb ε he).mono fun n hn => by simpa [Real.dist_eq] using hn A ha
  · intro hc;apply Ergodic.of_preimage_eq hT;intro A ha hinv
    have inv (k : ℕ) : T^[k] ⁻¹' A=A := by
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ,Set.preimage_comp,ih,hinv]
    have ev : (fun n => corr n A A) =ᶠ[atTop] (fun _ => P.real A) := by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      simp [corr,inv,nsmul_eq_mul,show (n:ℝ)≠0 by positivity]
    have eq : P.real A * P.real A=P.real A :=
      tendsto_nhds_unique (hc A A ha ha) (tendsto_const_nhds.congr' ev.symm)
    have z : P.real A=0 ∨ P.real A=1 := by
      apply (mul_eq_zero.mp (show P.real A*(P.real A-1)=0 by linarith)).imp id
        (fun h => by linarith)
    rw [eventuallyEmptyOrUniv_iff']
    rcases z with z | z
    · left;apply ae_eq_empty.mpr;exact (measureReal_eq_zero_iff (measure_ne_top P A)).mp z
    · right;apply ae_eq_univ.mpr
      have c : P.real Aᶜ=0 := by rw [probReal_compl_eq_one_sub ha,z,sub_self]
      exact (measureReal_eq_zero_iff (measure_ne_top P Aᶜ)).mp c

end InformationTheory
