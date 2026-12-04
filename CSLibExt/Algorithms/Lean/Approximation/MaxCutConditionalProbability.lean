/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MaxCutConditional
public import MathlibExt.Probability.HoeffdingBounded
public import Mathlib.Probability.UniformOn
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith

/-!
# Weighted MAX-CUT: the random cut as a random variable

This file reads the finite statements of `MaxCutConditional` under a probability law. The cut
weight of a random assignment `X : V → Ω → Bool` is a random variable, and by linearity of
expectation its mean is the weight of each edge times the probability that the edge is cut
(`integral_cutWeight`), for any law of the bits: linearity needs no independence. When the two
endpoints of each edge are independent and fair, every edge is cut with probability one half, so
the mean cut weight is half the total weight (`integral_cutWeight_of_pairwise`), and hence at
least `OPT / 2` for nonnegative weights. This is a statement about the mean: a single run can
cut nothing, and bits that are fair but equal cut nothing at all (`integral_cutWeight_const`).

`fairBits V` is the uniform law on assignments; it is the product of fair coins at the vertices
(`fairBits_eq_pi`), so its bits are independent and fair. For every partial assignment `p`, the
event that the bits fixed by `p` take their values has positive probability, the law conditioned
on it is uniform on the completions of `p`, and `condAvg f p` is the conditional expectation of
`f` given it (`condAvg_eq_integral_cond`, `cutScore_eq_integral_cond`).

For `k` independent runs, Hoeffding's inequality for averages of bounded independent variables
bounds the probability that every run cuts at most `(∑ w) / 2 - t` by
`exp (-2 k t² / (∑ w)²)` (`measureReal_forall_cutWeight_le_le`), and the probability that the
average of the runs is at least `t` away from `(∑ w) / 2` by twice that
(`measureReal_abs_avg_cutWeight_sub_ge_le`). `measureReal_fairRuns_forall_cutWeight_le_le`
instantiates the first bound with independent uniform runs.

## Main results

* `integral_cutWeight`: linearity of expectation for the cut weight, for any law of the bits.
* `measureReal_ne_eq_half`: two independent bits, one of them fair, differ with probability `1/2`.
* `integral_cutWeight_of_pairwise`, `integral_cutWeight_of_iIndepFun`: the mean cut weight is
  half the total weight.
* `maxCutWeight_le_two_mul_integral`: for nonnegative weights, `OPT ≤ 2 E[cut weight]`.
* `integral_cutWeight_fairBits`: the same for the uniform law on assignments.
* `condAvg_eq_integral_uniformOn`, `fairBits_real_completions_pos`, `fairBits_cond_completions`,
  `condAvg_eq_integral_cond`, `cutScore_eq_integral_cond`: the finite conditional averages are
  conditional expectations under the uniform law, for every partial assignment.
* `measureReal_forall_cutWeight_le_le`, `measureReal_abs_avg_cutWeight_sub_ge_le`: tails for
  independent repetitions.

## References

* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
  University Press, 2011, Section 5.1 and Theorem 5.3.
  <https://www.designofapproxalgs.com/>
* W. Hoeffding, Probability inequalities for sums of bounded random variables, J. Amer. Statist.
  Assoc. 58 (1963), Theorem 2.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MaxCut

open MeasureTheory ProbabilityTheory Real Finset

variable {V : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Expectation

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)

/-- Linearity of expectation: the mean cut weight of a random assignment is the weight of each
edge times the probability that it is cut. No independence is assumed. -/
theorem integral_cutWeight [IsFiniteMeasure P] {X : V → Ω → Bool} (hX : ∀ v, Measurable (X v)) :
    ∫ ω, cutWeight G w (fun v => X v ω) ∂P =
      ∑ e ∈ G.edgeFinset, w e * P.real {ω | cutsEdge (fun v => X v ω) e} := by
  have hmeas : Measurable fun ω v => X v ω := measurable_pi_iff.2 hX
  have hset : ∀ e : Sym2 V, MeasurableSet {ω | cutsEdge (fun v => X v ω) e} := fun e =>
    hmeas (MeasurableSet.of_discrete (s := {x : V → Bool | cutsEdge x e}))
  have hind : ∀ e : Sym2 V, (fun ω => if cutsEdge (fun v => X v ω) e then w e else 0) =
      Set.indicator {ω | cutsEdge (fun v => X v ω) e} fun _ => w e := fun e => by
    funext ω
    simp [Set.indicator_apply]
  simp only [cutWeight]
  rw [integral_finsetSum _ fun e _ => by rw [hind e]; exact (integrable_const _).indicator (hset e)]
  refine sum_congr rfl fun e _ => ?_
  rw [hind e, integral_indicator_const _ (hset e), smul_eq_mul, mul_comm]

/-- Two independent bits, the first of them fair, differ with probability one half. -/
theorem measureReal_ne_eq_half [IsProbabilityMeasure P] {Y Z : Ω → Bool} (hY : Measurable Y)
    (hZ : Measurable Z) (hind : IndepFun Y Z P) (hfair : P.real {ω | Y ω = true} = 1 / 2) :
    P.real {ω | Y ω ≠ Z ω} = 1 / 2 := by
  have hT : MeasurableSet {ω | Y ω = true} := hY (measurableSet_singleton true)
  have hZT : MeasurableSet {ω | Z ω = true} := hZ (measurableSet_singleton true)
  have hYF : P.real {ω | Y ω = false} = 1 / 2 := by
    have h := measureReal_compl (μ := P) hT
    rw [probReal_univ, hfair] at h
    have hc : {ω | Y ω = false} = {ω | Y ω = true}ᶜ := by
      ext ω
      simp
    rw [hc, h]
    norm_num
  have hZF : P.real {ω | Z ω = false} = 1 - P.real {ω | Z ω = true} := by
    rw [← probReal_univ (μ := P), ← measureReal_compl hZT]
    congr 1
    ext ω
    simp
  have hmul : ∀ b c : Bool,
      P.real ({ω | Y ω = b} ∩ {ω | Z ω = c}) = P.real {ω | Y ω = b} * P.real {ω | Z ω = c} :=
    fun b c => by
      simp only [measureReal_def]
      rw [← ENNReal.toReal_mul]
      exact congrArg ENNReal.toReal
        (hind.measure_inter_preimage_eq_mul {b} {c} (measurableSet_singleton b)
          (measurableSet_singleton c))
  have hsplit : {ω | Y ω ≠ Z ω} =
      ({ω | Y ω = true} ∩ {ω | Z ω = false}) ∪ ({ω | Y ω = false} ∩ {ω | Z ω = true}) := by
    ext ω
    cases hy : Y ω <;> cases hz : Z ω <;> simp [hy, hz]
  have hdisj : Disjoint ({ω | Y ω = true} ∩ {ω | Z ω = false})
      ({ω | Y ω = false} ∩ {ω | Z ω = true}) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    have ht : Y ω = true := h1.1
    have hf : Y ω = false := h2.1
    rw [ht] at hf
    exact Bool.noConfusion hf
  have hm2 : MeasurableSet ({ω | Y ω = false} ∩ {ω | Z ω = true}) :=
    (hY (measurableSet_singleton false)).inter hZT
  rw [hsplit, measureReal_union hdisj hm2, hmul, hmul, hfair, hYF, hZF]
  ring

variable {G w}

/-- If the two endpoints of every pair of distinct vertices are independent and every bit is
fair, the mean cut weight is half the total weight. Pairwise independence suffices; the edge
indicators need not be independent. -/
theorem integral_cutWeight_of_pairwise [IsProbabilityMeasure P] {X : V → Ω → Bool}
    (hX : ∀ v, Measurable (X v)) (hind : Pairwise fun a b => IndepFun (X a) (X b) P)
    (hfair : ∀ v, P.real {ω | X v ω = true} = 1 / 2) :
    ∫ ω, cutWeight G w (fun v => X v ω) ∂P = totalWeight G w / 2 := by
  rw [integral_cutWeight G w hX, totalWeight, sum_div]
  refine sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b :=
      G.ne_of_adj ((SimpleGraph.mem_edgeSet G).1 (SimpleGraph.mem_edgeFinset.1 he))
    have hset : {ω | cutsEdge (fun v => X v ω) s(a, b)} = {ω | X a ω ≠ X b ω} := by
      ext ω
      simp
    rw [hset, measureReal_ne_eq_half (hX a) (hX b) (hind hab) (hfair a)]
    ring

/-- The same for mutually independent fair bits. -/
theorem integral_cutWeight_of_iIndepFun [IsProbabilityMeasure P] {X : V → Ω → Bool}
    (hX : ∀ v, Measurable (X v)) (hind : iIndepFun X P)
    (hfair : ∀ v, P.real {ω | X v ω = true} = 1 / 2) :
    ∫ ω, cutWeight G w (fun v => X v ω) ∂P = totalWeight G w / 2 :=
  integral_cutWeight_of_pairwise hX (fun _ _ hab => hind.indepFun hab) hfair

/-- For nonnegative weights and independent fair bits, the optimum is at most twice the mean cut
weight. -/
theorem maxCutWeight_le_two_mul_integral [DecidableEq V] [IsProbabilityMeasure P]
    {X : V → Ω → Bool} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (hX : ∀ v, Measurable (X v))
    (hind : Pairwise fun a b => IndepFun (X a) (X b) P)
    (hfair : ∀ v, P.real {ω | X v ω = true} = 1 / 2) :
    maxCutWeight G w ≤ 2 * ∫ ω, cutWeight G w (fun v => X v ω) ∂P := by
  rw [integral_cutWeight_of_pairwise hX hind hfair]
  linarith [maxCutWeight_le_totalWeight hw]

/-- Bits that are all equal cut nothing, whatever their law: fair marginals alone do not give the
mean `(∑ w) / 2`. -/
theorem integral_cutWeight_const (Y : Ω → Bool) :
    ∫ ω, cutWeight G w (fun _ => Y ω) ∂P = 0 := by
  simp [cutWeight_const]

end Expectation

/-! ### The uniform law on assignments -/

section Uniform

variable (V)

/-- The uniform law on the assignments `V → Bool`. -/
noncomputable def fairBits : Measure (V → Bool) :=
  uniformOn Set.univ

instance [Finite V] : IsProbabilityMeasure (fairBits V) := by
  unfold fairBits
  infer_instance

/-- The uniform law on assignments is the product of fair coins at the vertices. -/
theorem fairBits_eq_pi [Fintype V] :
    fairBits V = Measure.pi fun _ : V => uniformOn (Set.univ : Set Bool) := by
  rw [fairBits, ← uniformOn_pi, Set.pi_univ]

theorem iIndepFun_fairBits [Finite V] :
    iIndepFun (fun v (x : V → Bool) => x v) (fairBits V) := by
  have := Fintype.ofFinite V
  rw [fairBits_eq_pi]
  exact iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable

theorem fairBits_real_eval_eq_true [Finite V] (v : V) :
    (fairBits V).real {x | x v = true} = 1 / 2 := by
  have := Fintype.ofFinite V
  rw [fairBits_eq_pi]
  have h := (measurePreserving_eval (fun _ : V => uniformOn (Set.univ : Set Bool)) v
    ).measure_preimage (s := ({true} : Set Bool))
      (measurableSet_singleton true).nullMeasurableSet
  have hset : {x : V → Bool | x v = true} = Function.eval v ⁻¹' ({true} : Set Bool) := rfl
  rw [measureReal_def, hset, h, uniformOn_univ]
  simp

variable {V} [Fintype V]

/-- Under the uniform law, the mean cut weight is half the total weight. -/
theorem integral_cutWeight_fairBits (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    ∫ x, cutWeight G w x ∂fairBits V = totalWeight G w / 2 :=
  integral_cutWeight_of_iIndepFun (X := fun v (x : V → Bool) => x v)
    (fun v => measurable_pi_apply v) (iIndepFun_fairBits V) (fairBits_real_eval_eq_true V)

/-- The mean under the uniform law is the finite average over all `2 ^ |V|` assignments. -/
theorem integral_cutWeight_fairBits_eq_avg [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    ∫ x, cutWeight G w x ∂fairBits V = (∑ x, cutWeight G w x) / 2 ^ Fintype.card V := by
  rw [integral_cutWeight_fairBits, avg_cutWeight]

end Uniform

/-! ### Conditioning on a partial assignment -/

section Conditioning

variable [Fintype V] [DecidableEq V]

/-- The integral against the uniform law on a finite set is the average over the set. -/
private lemma integral_uniformOn_finset {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset α) (f : α → ℝ) :
    ∫ x, f x ∂uniformOn (s : Set α) = (∑ x ∈ s, f x) / s.card := by
  classical
  have := Fintype.ofFinite α
  rw [integral_fintype Integrable.of_finite]
  have h : ∀ x, (uniformOn (s : Set α)).real {x} = if x ∈ s then (s.card : ℝ)⁻¹ else 0 := by
    intro x
    rw [measureReal_def, ← coe_singleton, uniformOn_apply_finset]
    by_cases hx : x ∈ s <;> simp [hx]
  simp only [h, smul_eq_mul, ite_mul, zero_mul, sum_ite_mem, univ_inter]
  rw [sum_div]
  exact sum_congr rfl fun x _ => by ring

/-- `condAvg f p` is the mean of `f` under the uniform law on the completions of `p`. -/
theorem condAvg_eq_integral_uniformOn (f : (V → Bool) → ℝ) (p : V → Option Bool) :
    condAvg f p = ∫ x, f x ∂uniformOn (completions p : Set (V → Bool)) := by
  rw [integral_uniformOn_finset, condAvg]

/-- The event that the bits fixed by `p` take their values has probability
`|completions p| / 2 ^ |V|` under the uniform law on assignments. -/
theorem fairBits_real_completions (p : V → Option Bool) :
    (fairBits V).real (completions p : Set (V → Bool)) =
      (completions p).card / 2 ^ Fintype.card V := by
  rw [measureReal_def, fairBits, uniformOn_univ, Measure.count_apply_finset, Fintype.card_fun,
    Fintype.card_bool]
  simp

/-- That event has positive probability, so conditioning on it is meaningful. -/
theorem fairBits_real_completions_pos (p : V → Option Bool) :
    0 < (fairBits V).real (completions p : Set (V → Bool)) := by
  rw [fairBits_real_completions]
  have := card_completions_pos p
  positivity

/-- The uniform law on assignments conditioned on the completions of `p` is the uniform law on
the completions. -/
theorem fairBits_cond_completions (p : V → Option Bool) :
    (fairBits V)[|(completions p : Set (V → Bool))] =
      uniformOn (completions p : Set (V → Bool)) := by
  rw [fairBits, uniformOn, cond_cond_eq_cond_inter' MeasurableSet.univ
    (Set.toFinite _).measurableSet (Measure.count_apply_lt_top.2 Set.finite_univ).ne,
    Set.univ_inter, uniformOn]

/-- For every partial assignment `p`, `condAvg f p` is the conditional expectation of `f` under
the uniform law on assignments, given the event that the bits fixed by `p` take their values. -/
theorem condAvg_eq_integral_cond (f : (V → Bool) → ℝ) (p : V → Option Bool) :
    condAvg f p = ∫ x, f x ∂(fairBits V)[|{x | ∀ v d, p v = some d → x v = d}] := by
  rw [← coe_completions, fairBits_cond_completions, condAvg_eq_integral_uniformOn]

omit [DecidableEq V] in
/-- The closed-form score is the conditional expected cut weight given the fixed bits. -/
theorem cutScore_eq_integral_cond (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (p : V → Option Bool) :
    cutScore G w p =
      ∫ x, cutWeight G w x ∂(fairBits V)[|{x | ∀ v d, p v = some d → x v = d}] := by
  classical
  rw [cutScore_eq_condAvg, condAvg_eq_integral_cond]

end Conditioning

/-! ### Independent repetitions -/

section Repetitions

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ℝ}

private lemma cutWeight_mem_Icc (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (x : V → Bool) :
    cutWeight G w x ∈ Set.Icc 0 (totalWeight G w) :=
  ⟨cutWeight_nonneg hw x, cutWeight_le_totalWeight hw x⟩

private lemma iIndepFun_cutWeight {k : ℕ} {runs : Fin k → Ω → V → Bool} (hind : iIndepFun runs P) :
    iIndepFun (fun i ω => cutWeight G w (runs i ω)) P :=
  hind.comp (fun _ => cutWeight G w) fun _ => Measurable.of_discrete

private lemma avg_mean_eq {k : ℕ} (hk : 0 < k) {runs : Fin k → Ω → V → Bool}
    (hmean : ∀ i, ∫ ω, cutWeight G w (runs i ω) ∂P = totalWeight G w / 2) :
    (1 / k : ℝ) * ∑ i, ∫ ω, cutWeight G w (runs i ω) ∂P = totalWeight G w / 2 := by
  simp only [hmean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  field_simp

/-- For `k ≥ 1` independent runs whose mean cut weight is `(∑ w) / 2`, the probability that every
run cuts at most `(∑ w) / 2 - t` is at most `exp (-2 k t² / (∑ w)²)`. -/
theorem measureReal_forall_cutWeight_le_le [IsProbabilityMeasure P] {k : ℕ} (hk : 0 < k)
    {runs : Fin k → Ω → V → Bool} (hmeas : ∀ i, Measurable (runs i)) (hind : iIndepFun runs P)
    (hmean : ∀ i, ∫ ω, cutWeight G w (runs i ω) ∂P = totalWeight G w / 2)
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∀ i, cutWeight G w (runs i ω) ≤ totalWeight G w / 2 - t} ≤
      exp (-2 * k * t ^ 2 / totalWeight G w ^ 2) := by
  have hZ : ∀ i, ∀ᵐ ω ∂P, cutWeight G w (runs i ω) ∈ Set.Icc 0 (totalWeight G w) :=
    fun i => Filter.Eventually.of_forall fun ω => cutWeight_mem_Icc hw _
  have h := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_le_neg_le
    (iIndepFun_cutWeight hind)
    (fun i => ((Measurable.of_discrete (f := cutWeight G w)).comp (hmeas i)).aemeasurable) hZ ht
  rw [sub_zero, avg_mean_eq hk hmean] at h
  refine le_trans (measureReal_mono fun ω hω => ?_) h
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hsum : ∑ i, cutWeight G w (runs i ω) ≤ ∑ _i : Fin k, (totalWeight G w / 2 - t) :=
    sum_le_sum fun i _ => hω i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have : (1 / k : ℝ) * ∑ i, cutWeight G w (runs i ω) ≤ totalWeight G w / 2 - t := by
    rw [one_div, inv_mul_le_iff₀ hk']
    linarith
  linarith

/-- The two-sided tail for the average of `k` independent runs. -/
theorem measureReal_abs_avg_cutWeight_sub_ge_le [IsProbabilityMeasure P] {k : ℕ} (hk : 0 < k)
    {runs : Fin k → Ω → V → Bool} (hmeas : ∀ i, Measurable (runs i)) (hind : iIndepFun runs P)
    (hmean : ∀ i, ∫ ω, cutWeight G w (runs i ω) ∂P = totalWeight G w / 2)
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |(1 / k : ℝ) * ∑ i, cutWeight G w (runs i ω) - totalWeight G w / 2|} ≤
      2 * exp (-2 * k * t ^ 2 / totalWeight G w ^ 2) := by
  have hZ : ∀ i, ∀ᵐ ω ∂P, cutWeight G w (runs i ω) ∈ Set.Icc 0 (totalWeight G w) :=
    fun i => Filter.Eventually.of_forall fun ω => cutWeight_mem_Icc hw _
  have h := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le
    (iIndepFun_cutWeight hind)
    (fun i => ((Measurable.of_discrete (f := cutWeight G w)).comp (hmeas i)).aemeasurable) hZ ht
  rwa [sub_zero, avg_mean_eq hk hmean] at h

/-- Independent uniform runs: the probability that each of `k ≥ 1` runs cuts at most
`(∑ w) / 2 - t` is at most `exp (-2 k t² / (∑ w)²)`. -/
theorem measureReal_fairRuns_forall_cutWeight_le_le {k : ℕ} (hk : 0 < k)
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin k => fairBits V).real
        {ω | ∀ i, cutWeight G w (ω i) ≤ totalWeight G w / 2 - t} ≤
      exp (-2 * k * t ^ 2 / totalWeight G w ^ 2) := by
  have hind : iIndepFun (fun (i : Fin k) (ω : Fin k → V → Bool) => ω i)
      (Measure.pi fun _ : Fin k => fairBits V) :=
    iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable
  have hmean : ∀ i, ∫ ω, cutWeight G w ((fun (j : Fin k) (ω : Fin k → V → Bool) => ω j) i ω)
      ∂(Measure.pi fun _ : Fin k => fairBits V) = totalWeight G w / 2 := by
    intro i
    have hmap := (measurePreserving_eval (fun _ : Fin k => fairBits V) i).map_eq
    have h := integral_map (μ := Measure.pi fun _ : Fin k => fairBits V)
      (measurable_pi_apply i).aemeasurable
      (Measurable.of_discrete (f := cutWeight G w)).aestronglyMeasurable
    rw [hmap, integral_cutWeight_fairBits] at h
    exact h.symm
  exact measureReal_forall_cutWeight_le_le hk (fun i => measurable_pi_apply i) hind hmean hw ht

end Repetitions

end Cslib.Algorithms.Lean.MaxCut
