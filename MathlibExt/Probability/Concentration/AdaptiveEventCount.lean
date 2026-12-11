/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.SpecialFunctions.Exp
import MathlibExt.Probability.ProbabilityMassFunction.Expectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-!
# Hoeffding tails for adaptive event counts

The alphabet need not be countable. At each history the step is a discrete law, and only
histories of positive mass need satisfy the one-step probability bound. We use nonnegative
weighted sums so that the tower identity holds without auxiliary integrability conditions.
-/

open MeasureTheory Set Real Finset
open scoped ENNReal

namespace ProbabilityTheory.AdaptiveCount

variable {α : Type*} {n : ℕ}

/-- **Law of an adaptive history.** Starting with the empty history, the distribution on
length-$k$ histories is obtained by sampling each successive coordinate from its prescribed
discrete law given the prefix.

Source: Durrett, *Probability: Theory and Examples*, 5th ed.,
[§5.2, (5.2.1), p. 273](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=281),
for successive transitions, with histories as states. -/
@[expose] public noncomputable def historyLaw (K : (i : Fin n) → (Fin i → α) → PMF α) :
    (k : ℕ) → k ≤ n → PMF (Fin k → α)
  | 0, _ => PMF.pure Fin.elim0
  | k + 1, hk => (historyLaw K k (by omega)).bind fun h ↦
      (K ⟨k, hk⟩ h).map (Fin.snoc h)

open scoped Classical in
/-- **Success count in an adaptive history.** A step contributes one precisely when its value
belongs to the event assigned to its preceding history; the count on the empty history is zero.

Source: Durrett, *Probability: Theory and Examples*, 5th ed.,
[§4.3, proof of Theorem 4.3.4, p. 226](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=234),
for the adapted sum of event indicators. -/
@[expose] public noncomputable def successCount (E : (i : Fin n) → (Fin i → α) → Set α) :
    (k : ℕ) → k ≤ n → (Fin k → α) → ℕ
  | 0, _, _ => 0
  | k + 1, hk, h => successCount E k (by omega) (Fin.init h) +
      if h (Fin.last k) ∈ E ⟨k, hk⟩ (Fin.init h) then 1 else 0

private lemma avg_pure {β : Type*} (a : β) (f : β → ℝ≥0∞) :
    PMF.expectENN (PMF.pure a) f = f a := by
  classical
  simp [PMF.expectENN, PMF.pure_apply, ite_mul]

private lemma avg_bind {β γ : Type*} (p : PMF β) (K : β → PMF γ) (f : γ → ℝ≥0∞) :
    PMF.expectENN (p.bind K) f = PMF.expectENN p (fun h ↦ PMF.expectENN (K h) f) := by
  unfold PMF.expectENN
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [tsum_comm]
  simp only [ENNReal.tsum_mul_left]

private lemma avg_mul {β : Type*} (p : PMF β) (a : ℝ≥0∞) (f : β → ℝ≥0∞) :
    PMF.expectENN p (fun x ↦ a * f x) = a * PMF.expectENN p f := by
  unfold PMF.expectENN; simp_rw [mul_left_comm (p _) a]; exact ENNReal.tsum_mul_left

private lemma avg_mono {β : Type*} (p : PMF β) {f g : β → ℝ≥0∞}
    (h : ∀ x, p x ≠ 0 → f x ≤ g x) : PMF.expectENN p f ≤ PMF.expectENN p g := by
  apply tsum_le_tsum; intro x
  by_cases hx : p x = 0
  · simp [hx]
  · exact mul_le_mul_right (h x hx) _

private noncomputable def ee (v : ℝ) := ENNReal.ofReal (exp v)

private lemma ee_add (v w : ℝ) : ee (v + w) = ee v * ee w := by
  rw [ee, exp_add, ENNReal.ofReal_mul (exp_pos _).le]; rfl

private lemma bernoulli_bound {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    q * exp s + (1 - q) ≤ exp (s * q + s ^ 2 / 8) := by
  let μ := bernoulliMeasure true false (⟨q, hq⟩ : unitInterval)
  let X : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hmean : ∫ b, X b ∂μ = q := by simp [μ, integral_bernoulliMeasure, X]
  have hm : Measurable X := measurable_of_finite X
  have hb : ∀ᵐ b ∂μ, X b ∈ Icc (0 : ℝ) 1 := .of_forall fun b ↦ by cases b <;> norm_num [X]
  have h := (hasSubgaussianMGF_of_mem_Icc hm.aemeasurable hb).mgf_le s
  rw [mgf, hmean, show μ = _ from rfl, integral_bernoulliMeasure] at h
  norm_num [X, NNReal.coe_div] at h
  have he : q * exp (s * (1 - q)) + (1 - q) * exp (s * -q) ≤ exp (s ^ 2 / 8) := by
    convert h using 2 <;> ring_nf
  calc
    q * exp s + (1 - q) = (q * exp (s * (1 - q)) + (1 - q) * exp (s * -q)) * exp (s * q) := by
      rw [add_mul, mul_assoc, mul_assoc, ← exp_add, ← exp_add]
      rw [show s * (1 - q) + s * q = s by ring, show s * -q + s * q = 0 by ring,
        exp_zero, mul_one]
    _ ≤ _ := by rw [exp_add, mul_comm]; exact mul_le_mul_of_nonneg_left he (exp_pos _).le

private lemma indicator_bound (p : PMF α) (A : Set α) (s : ℝ) :
    PMF.expectENN p (fun x ↦ ee (s * A.indicator (fun _ ↦ (1 : ℝ)) x)) ≤
      ee (s * (p.toOuterMeasure A).toReal + s ^ 2 / 8) := by
  classical
  let q := p.toOuterMeasure A
  let r := p.toOuterMeasure Aᶜ
  have hsum : q + r = 1 := by
    rw [show q = _ from p.toOuterMeasure_apply A, show r = _ from p.toOuterMeasure_apply Aᶜ,
      ← tsum_add, ← p.tsum_coe]
    apply tsum_congr; intro x; by_cases hx : x ∈ A <;> simp [hx]
  have hq : q ≠ ⊤ := by intro hh; simp [hh] at hsum
  have hr : r ≠ ⊤ := by intro hh; simp [hh] at hsum
  have hqr : q.toReal + r.toReal = 1 := by rw [← ENNReal.toReal_add hq hr, hsum]; simp
  have hq' : q.toReal ∈ Icc (0 : ℝ) 1 := ⟨ENNReal.toReal_nonneg, by linarith [r.toReal_nonneg]⟩
  calc
    _ = q * ee s + r := by
      unfold PMF.expectENN
      rw [show q = _ from p.toOuterMeasure_apply A, show r = _ from p.toOuterMeasure_apply Aᶜ,
        ← ENNReal.tsum_mul_right, ← tsum_add]
      apply tsum_congr; intro x; by_cases hx : x ∈ A <;> simp [hx, ee]
    _ = ENNReal.ofReal (q.toReal * exp s + (1 - q.toReal)) := by
      rw [ENNReal.ofReal_add (by positivity) (by linarith [r.toReal_nonneg]),
        ENNReal.ofReal_mul q.toReal_nonneg, ENNReal.ofReal_toReal hq,
        show 1 - q.toReal = r.toReal by linarith, ENNReal.ofReal_toReal hr]; rfl
    _ ≤ _ := ENNReal.ofReal_le_ofReal (bernoulli_bound hq' s)

private lemma ee_mono : Monotone ee := fun _ _ h ↦ ENNReal.ofReal_le_ofReal (exp_le_exp.2 h)

private lemma centered_step (p : PMF α) (A : Set α) (s v : ℝ)
    (h : s * (p.toOuterMeasure A).toReal ≤ s * v) :
    PMF.expectENN p (fun x ↦ ee (s * (A.indicator (fun _ ↦ (1 : ℝ)) x - v))) ≤
      ee (s ^ 2 / 8) := by
  have hf (x : α) : ee (s * (A.indicator (fun _ ↦ (1 : ℝ)) x - v)) =
      ee (-(s * v)) * ee (s * A.indicator (fun _ ↦ (1 : ℝ)) x) := by
    rw [← ee_add]; congr 1; ring
  simp_rw [hf]; rw [avg_mul]
  calc
    _ ≤ ee (-(s * v)) * ee (s * (p.toOuterMeasure A).toReal + s ^ 2 / 8) := by
      gcongr; exact indicator_bound p A s
    _ ≤ _ := by rw [← ee_add]; apply ee_mono; linarith

private lemma mgf_count (K : (i : Fin n) → (Fin i → α) → PMF α)
    (E : (i : Fin n) → (Fin i → α) → Set α) (p : Fin n → ℝ) (s : ℝ)
    (hq : ∀ (i : Fin n) h, historyLaw K i i.isLt.le h ≠ 0 →
      s * ((K i h).toOuterMeasure (E i h)).toReal ≤ s * p i) (k : ℕ) (hk : k ≤ n) :
    PMF.expectENN (historyLaw K k hk) (fun h ↦ ee (s * ((successCount E k hk h : ℝ) -
      ∑ i : Fin k, p (i.castLE hk)))) ≤ ee (k * s ^ 2 / 8) := by
  classical
  induction k with
  | zero => simp [historyLaw, avg_pure, successCount, ee]
  | succ k ih =>
    let i : Fin n := ⟨k, hk⟩
    let v (h : Fin k → α) := s * ((successCount E k (by omega) h : ℝ) -
      ∑ j : Fin k, p (j.castLE (by omega)))
    let Z (h : Fin k → α) (x : α) := (E i h).indicator (fun _ ↦ (1 : ℝ)) x
    have hf (h : Fin k → α) (x : α) : ee (s * ((successCount E (k + 1) hk (Fin.snoc h x) : ℝ) -
        ∑ j : Fin (k + 1), p (j.castLE hk))) = ee (v h) * ee (s * (Z h x - p i)) := by
      rw [← ee_add, successCount, Fin.init_snoc, Fin.snoc_last, Fin.sum_univ_castSucc]
      congr 1
      rw [show (Fin.last k).castLE hk = i from rfl]
      have hj (j : Fin k) : j.castSucc.castLE hk = j.castLE (by omega) := rfl
      simp_rw [hj]
      dsimp only [v, Z, i]; by_cases hx : x ∈ E ⟨k, hk⟩ h <;> simp [hx] <;> ring
    rw [historyLaw, avg_bind]; simp_rw [PMF.expectENN_map, Function.comp_def, hf, avg_mul]
    have hh : PMF.expectENN (historyLaw K k (by omega)) (fun h ↦ ee (v h) *
          PMF.expectENN (K i h) (fun x ↦ ee (s * (Z h x - p i)))) ≤
        PMF.expectENN (historyLaw K k (by omega)) (fun h ↦ ee (s ^ 2 / 8) * ee (v h)) := by
      apply avg_mono; intro h hs
      rw [mul_comm (ee (s ^ 2 / 8))]; gcongr
      exact centered_step _ _ _ _ (hq i h hs)
    refine hh.trans ?_
    rw [avg_mul]
    calc _ ≤ ee (s ^ 2 / 8) * ee (k * s ^ 2 / 8) := by gcongr; exact ih (by omega)
         _ = _ := by rw [← ee_add]; congr 1; push_cast; ring

private lemma chernoff (K : (i : Fin n) → (Fin i → α) → PMF α)
    (E : (i : Fin n) → (Fin i → α) → Set α) (p : Fin n → ℝ) (s b : ℝ)
    (hq : ∀ (i : Fin n) h, historyLaw K i i.isLt.le h ≠ 0 →
      s * ((K i h).toOuterMeasure (E i h)).toReal ≤ s * p i)
    (A : Set (Fin n → α)) (ha : ∀ h ∈ A, b ≤ s * ((successCount E n le_rfl h : ℝ) - ∑ i, p i)) :
    (historyLaw K n le_rfl).toOuterMeasure A ≤ ee (n * s ^ 2 / 8 - b) := by
  let P := historyLaw K n le_rfl
  let V (h : Fin n → α) := s * ((successCount E n le_rfl h : ℝ) - ∑ i, p i)
  have hm : PMF.expectENN P (fun h ↦ ee (V h)) ≤ ee (n * s ^ 2 / 8) :=
    mgf_count K E p s hq n le_rfl
  calc
    _ ≤ PMF.expectENN P (fun h ↦ ee (-b) * ee (V h)) := by
      rw [PMF.toOuterMeasure_apply]; apply tsum_le_tsum; intro h
      dsimp only
      by_cases hh : h ∈ A
      · rw [Set.indicator_of_mem hh, ← ee_add]
        apply le_mul_of_one_le_right (by positivity)
        have hb : 0 ≤ -b + V h := by dsimp [V]; linarith [ha h hh]
        simpa [ee] using ee_mono hb
      · rw [Set.indicator_of_notMem hh]; exact bot_le
    _ ≤ _ := by
      rw [avg_mul, show (n : ℝ) * s ^ 2 / 8 - b = -b + n * s ^ 2 / 8 by ring, ee_add]; gcongr

/-- **One-sided Hoeffding tails for adaptive event counts.** Let $N$ count successes in $n$
steps and fix $p_i\in[0,1]$. If the step-$i$ success probability is at most $p_i$ on every history
of positive probability, then $\Pr(N\ge\sum_i p_i+\varepsilon)\le e^{-2\varepsilon^2/n}$ for
$\varepsilon\ge0$. If it is at least $p_i$, then $\Pr(N\le\sum_i p_i-\varepsilon)$ has the
same upper bound. At horizon zero the bound is read as one.

Source: Bartlett and Reeves, *Concentration Inequalities: Hoeffding and McDiarmid*,
[§2, Lemma 2.1, p. 2, and §3, proof on p. 4](https://people.eecs.berkeley.edu/~bartlett/courses/281b-sp08/13.pdf#page=2),
for the bounded-range exponential estimate and iteration over histories; the event-count
form with one-sided bounds on conditional probabilities is derived here. -/
public theorem tail_bounds (K : (i : Fin n) → (Fin i → α) → PMF α)
    (E : (i : Fin n) → (Fin i → α) → Set α) (p : Fin n → Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let P := historyLaw K n le_rfl
    let N := successCount E n le_rfl
    let m := ∑ i, (p i : ℝ)
    let Q := fun (i : Fin n) (h : Fin i → α) ↦ ((K i h).toOuterMeasure (E i h)).toReal
    ((∀ (i : Fin n) h, historyLaw K i i.isLt.le h ≠ 0 → Q i h ≤ p i) →
      P.toOuterMeasure {h | m + ε ≤ N h} ≤ ENNReal.ofReal (exp (-2 * ε ^ 2 / n))) ∧
    ((∀ (i : Fin n) h, historyLaw K i i.isLt.le h ≠ 0 → (p i : ℝ) ≤ Q i h) →
      P.toOuterMeasure {h | (N h : ℝ) ≤ m - ε} ≤ ENNReal.ofReal (exp (-2 * ε ^ 2 / n))) := by
  intro P N m Q
  by_cases hn : n = 0
  · have hus (A : Set (Fin n → α)) : P.toOuterMeasure A ≤ 1 :=
      (P.toOuterMeasure.mono (subset_univ A)).trans_eq
        ((P.toOuterMeasure_apply_eq_one_iff _).2 (subset_univ _))
    constructor <;> intro _ <;> simpa [hn] using hus _
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let s := 4 * ε / (n : ℝ)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have heq : (n : ℝ) * s ^ 2 / 8 - s * ε = -2 * ε ^ 2 / n := by dsimp [s]; field_simp; ring
  constructor
  · intro h
    apply (chernoff K E (fun i ↦ p i) s (s * ε)
      (fun i h' hz ↦ mul_le_mul_of_nonneg_left (h i h' hz) hs) _ ?_).trans_eq
      (congrArg ee heq)
    intro u hu
    exact mul_le_mul_of_nonneg_left (by linarith [show m + ε ≤ (N u : ℝ) from hu]) hs
  · intro h
    have heq' : (n : ℝ) * (-s) ^ 2 / 8 - s * ε = -2 * ε ^ 2 / n := by rw [neg_sq]; exact heq
    apply (chernoff K E (fun i ↦ p i) (-s) (s * ε)
      (fun i h' hz ↦ mul_le_mul_of_nonpos_left (h i h' hz) (neg_nonpos.2 hs)) _ ?_).trans_eq
      (congrArg ee heq')
    intro u hu
    rw [neg_mul, ← mul_neg]
    apply mul_le_mul_of_nonneg_left _ hs
    linarith [show (N u : ℝ) ≤ m - ε from hu]

end ProbabilityTheory.AdaptiveCount
