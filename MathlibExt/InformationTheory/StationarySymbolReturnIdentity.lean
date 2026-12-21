/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

namespace InformationTheory
open MeasureTheory Set Function Filter
open scoped ENNReal

private lemma visit_identity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Ω → Ω) (mp : MeasurePreserving T μ μ) (A : Set Ω) (hA : MeasurableSet A) :
    (∑' n : ℕ, μ {w ∈ A | ∀ j < n, T^[j+1] w ∉ A}) = μ {w | ∃ n : ℕ, T^[n] w ∈ A} := by
  classical
  let avoid := fun n : ℕ => {w : Ω | ∀ j < n, T^[j] w ∉ A}
  let first := fun n : ℕ => avoid n \ avoid (n+1)
  have am (n) : MeasurableSet (avoid n) := by
    have eq : avoid n = ⋂ j ∈ Finset.range n, (T^[j] ⁻¹' A)ᶜ := by ext w;simp [avoid]
    rw [eq];exact (Finset.range n).measurableSet_biInter
      (fun j _ => (hA.preimage (mp.iterate j).measurable).compl)
  have sub (n : ℕ) : avoid (n+1) ⊆ avoid n := fun _ hw j hj => hw j (by omega)
  have succ (n : ℕ) : avoid (n+1) = Aᶜ ∩ (T ⁻¹' avoid n) := by
    ext w;constructor
    · intro h;refine ⟨h 0 (by omega),fun j hj => ?_⟩
      exact h (j+1) (by omega)
    · rintro ⟨h0,hs⟩ j hj;cases j with
      | zero => exact h0
      | succ j => exact hs j (by omega)
  have diff (n : ℕ) : {w ∈ A | ∀ j < n,T^[j+1] w ∉ A} = (T ⁻¹' avoid n) \ avoid (n+1) := by
    rw [succ];ext w;change (_ ∧ w ∈ T ⁻¹' avoid n) ↔ _
    simp only [Set.mem_sdiff,mem_inter_iff,mem_compl_iff];tauto
  have each (n : ℕ) : μ {w ∈ A | ∀ j < n,T^[j+1] w ∉ A}=μ (first n) := by
    dsimp only [first]
    rw [diff,measure_sdiff (by rw [succ];exact inter_subset_right)
      (am _).nullMeasurableSet (measure_ne_top _ _),
      mp.measure_preimage (am n).nullMeasurableSet,measure_sdiff (sub n)
        (am _).nullMeasurableSet (measure_ne_top _ _)]
  have fe (n : ℕ) (w : Ω) : w ∈ first n ↔ w ∈ avoid n ∧ T^[n] w ∈ A := by
    change (_ ∧ ¬∀ j < n+1, T^[j] w ∉ A) ↔ _
    constructor
    · rintro ⟨hn,h⟩;refine ⟨hn,?_⟩;by_contra ne;apply h;intro j hj
      by_cases e : j=n
      · exact e ▸ ne
      · exact hn j (by omega)
    · rintro ⟨hn,h⟩;exact ⟨hn,fun bad => bad n (by omega) h⟩
  have dis : Pairwise (Function.onFun Disjoint first) := by
    intro i j ne;apply Set.disjoint_left.mpr;intro w hi hj
    obtain ⟨ai,bi⟩ := (fe i w).mp hi;obtain ⟨aj,bj⟩ := (fe j w).mp hj
    rcases lt_or_gt_of_ne ne with h | h
    · exact aj i h bi
    · exact ai j h bj
  have un : (⋃ n,first n) = {w | ∃ n : ℕ, T^[n] w ∈ A} := by
    ext w;constructor
    · intro hw;obtain ⟨n,h⟩ := mem_iUnion.mp hw;exact ⟨n,((fe n w).mp h).2⟩
    · intro hw;let h : ∃ n : ℕ,T^[n] w ∈ A := hw
      exact mem_iUnion.mpr ⟨Nat.find h,(fe _ w).mpr ⟨fun j hj => Nat.find_min h hj,Nat.find_spec h⟩⟩
  simp_rw [each];rw [←measure_iUnion dis (fun n => (am n).diff (am _)),un]

open scoped Classical in
/-- **The mean return time of the current symbol counts the symbols visited by a stationary path.**
Let $T$ preserve a probability measure $\mu$ and let $X$ take values in a finite alphabet,
with measurable level sets $\{X=a\}$. The return time of a point $w$ is the first time
$j\ge1$ (times $1,2,\dots$) with $X(T^jw)=X(w)$, infinite if there is none; its integer tails
are summed, with values in $[0,\infty]$. The visitation probability of a letter $a$ is the
measure of the points whose orbit has $X(T^kw)=a$ at some time $k\ge0$ (times $0,1,\dots$).
For each letter $a$, the unnormalised sum over $n\ge0$ of the measures of the sets where
$X(w)=a$ and $a$ does not occur at times $1,\dots,n$ equals the visitation probability of
$a$ (it is not a mean conditioned on the cylinder $\{X=a\}$). The mean return time equals
the sum of the visitation probabilities over all letters; no ergodicity is assumed for these
identities. If every visitation probability is $1$, the mean return time is the alphabet size.
Finally, if $T$ is ergodic and every cylinder $\{X=a\}$ has positive measure, every
visitation probability is $1$, so the mean return time is the alphabet size.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §13.8, Lemma 13.4 and (13.40)–(13.46), pp. 262–263, gives the recurrence
identity for a stationary ergodic source. The forward-time visitation form for a possibly
nonergodic stationary source is derived here by comparing return tails and first-hit events.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem stationary_symbol_return_identity {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Ω) (mp : MeasurePreserving T μ μ)
    (X : Ω → A) (hX : ∀ a, MeasurableSet {w | X w=a}) :
    let visit := fun a => μ {w | ∃ k : ℕ, X (T^[k] w) = a}
    let wait := fun w => ∑' n : ℕ, (if ∀ j < n, X (T^[j+1] w) ≠ X w then 1 else 0 : ℝ≥0∞)
    (∀ a, (∑' n : ℕ, μ {w | X w=a ∧ ∀ j < n, X (T^[j+1] w) ≠ a}) = visit a) ∧
      (∫⁻ w, wait w ∂μ) = ∑ a, visit a ∧
      ((∀ a, visit a=1) → (∫⁻ w, wait w ∂μ) = (Fintype.card A : ℝ≥0∞)) ∧
      (Ergodic T μ → (∀ a, μ {w | X w=a} ≠ 0) → ∀ a,visit a=1) := by
  classical
  intro visit wait
  let S := fun (a : A) (n : ℕ) => {w : Ω | X w=a ∧ ∀ j < n, X (T^[j+1] w) ≠ a}
  have each (a : A) : (∑' n, μ (S a n))=visit a := visit_identity μ T mp _ (hX a)
  have sm (a n) : MeasurableSet (S a n) := by
    have eq : S a n = {w | X w=a} ∩ ⋂ j ∈ Finset.range n, (T^[j+1] ⁻¹' {w | X w=a})ᶜ := by
      ext w;simp [S]
    rw [eq];exact (hX a).inter ((Finset.range n).measurableSet_biInter (fun j _ =>
      ((hX a).preimage (mp.iterate (j+1)).measurable).compl))
  let f := fun a n => (S a n).indicator (1 : Ω → ℝ≥0∞)
  have fm (a n) : Measurable (f a n) := measurable_const.indicator (sm a n)
  have rep (w : Ω) : wait w=∑ a,∑' n,f a n w := by
    rw [Finset.sum_eq_single (X w)]
    · apply tsum_congr;intro n
      by_cases h : ∀ j < n,X (T^[j+1] w) ≠ X w
      · have hs : w ∈ S (X w) n := ⟨rfl,h⟩
        rw [ite_eq_left h];exact (indicator_of_mem hs (1 : Ω → ℝ≥0∞)).symm
      · have hs : w ∉ S (X w) n := fun z => h z.2
        rw [ite_eq_right h];exact (indicator_of_notMem hs (1 : Ω → ℝ≥0∞)).symm
    · intro a _ ne;have z (n : ℕ) : f a n w=0 := by simp [f,S,Ne.symm ne]
      simp only [z,tsum_zero]
    · simp
  have fmSum a : Measurable (fun w => ∑' n,f a n w) := by
    simp_rw [ENNReal.tsum_eq_iSup_nat];exact Measurable.iSup (fun n =>
      (Finset.range n).measurable_fun_sum (fun j _ => fm a j))
  have mean : (∫⁻ w, wait w ∂μ) = ∑ a,visit a := by
    simp_rw [rep];rw [lintegral_finsetSum _ (fun a _ => fmSum a)]
    apply Finset.sum_congr rfl;intro a _
    rw [lintegral_tsum (fun n => (fm a n).aemeasurable),←each]
    exact tsum_congr fun n => lintegral_indicator_one (sm a n)
  refine ⟨each,mean,fun h => by rw [mean];simp [h],?_⟩
  intro erg pos a
  let B := {w : Ω | ∃ k : ℕ, X (T^[k] w)=a}
  have bm : MeasurableSet B := by
    have eq : B = ⋃ k : ℕ, T^[k] ⁻¹' {w | X w=a} := by ext w;simp [B]
    rw [eq];exact MeasurableSet.iUnion fun k => (hX a).preimage (mp.iterate k).measurable
  have back : T ⁻¹' B ⊆ B := by rintro w ⟨k,h⟩;exact ⟨k+1,h⟩
  rcases erg.ae_empty_or_univ_of_preimage_ae_le bm.nullMeasurableSet (ae_of_all _ back) with z | u
  · have zero := measure_congr z
    rw [measure_empty] at zero
    exact False.elim (pos a (nonpos_iff_eq_zero.mp ((measure_mono
      (show {w | X w=a} ⊆ B from fun w h => ⟨0,h⟩)).trans_eq zero)))
  · exact (measure_congr u).trans (measure_univ)

end InformationTheory
