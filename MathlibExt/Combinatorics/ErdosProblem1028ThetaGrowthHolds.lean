/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

import MathlibExt.Probability.LearningTheory.Rademacher
import MathlibExt.Probability.KhintchineInequality
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Erdős Problem 1028: theta growth

For ±1 colourings of unordered pairs, the subset imbalance, its minimum achievable
bound `H`, and the proof that `H` has
order `n ^ (3 / 2)`. Massart's finite-class lemma bounds the average of the largest
subset imbalance, yielding a colouring for the upper bound. Khintchine's inequality
produces large signed row sums across two disjoint intervals. Each rectangle sum is
bounded by three subset imbalances, giving the matching lower bound.

Source: Erdos Problems #1028 (T. F. Bloom), accessed 2026-11-26,
https://www.erdosproblems.com/1028; formal-conjectures ErdosProblems/1028.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1028.lean.
-/

@[expose] public section

open Filter
open scoped Asymptotics

namespace MathlibExt.Combinatorics.ErdosProblem1028Wanted

/-- The imbalance of a finite set `X` under a colouring `f`. -/
def imbalance (f : ℕ → ℕ → ℤ) (X : Finset ℕ) : ℤ :=
  |∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y), f x y|

/-- `H n` is the minimum, over all colourings `f` of pairs from
`{1, …, n}` with values in `{-1, 1}`, of the largest imbalance of a subset
`X ⊆ {1, …, n}`. -/
noncomputable def H (n : ℕ) : ℕ :=
  sInf {m | ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
    ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (m : ℤ)}

/-- **Order of growth of the minimal largest imbalance of a two-colouring, as a statement.**
For $n \ge 1$, let $H(n)$ be the minimum, over all colourings $f$ of the pairs $x < y$ of
$\{1,\dots,n\}$ with values $f(x,y) \in \{-1, 1\}$, of the largest imbalance
$\bigl|\sum_{x,y \in X,\ x<y} f(x,y)\bigr|$ of a subset $X \subseteq \{1,\dots,n\}$.
The statement is that $H(n) = \Theta(n^{3/2})$ as $n \to \infty$: there are constants $C$ and $C'$
with $H(n) \le C\,n^{3/2}$ and $n^{3/2} \le C'\,H(n)$ for all sufficiently large $n$.

This page records the statement as a proposition. Its resolution: [Theta Growth
holds](theta-growth-holds.md). -/
def thetaGrowth : Prop :=
  (fun n => (H n : ℝ)) =Θ[atTop]
    fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)

private lemma imbalance_le_card_sq (f : ℕ → ℕ → ℤ)
    (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (X : Finset ℕ) :
    imbalance f X ≤ (X.card : ℤ) ^ 2 := by
  unfold imbalance
  calc
    _ ≤ ∑ x ∈ X, |∑ y ∈ X.filter (fun y => x < y), f x y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ X, (X.card : ℤ) := by
      apply Finset.sum_le_sum
      intro x hx
      calc
        _ ≤ ∑ y ∈ X.filter (fun y => x < y), |f x y| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ((X.filter (fun y => x < y)).card : ℤ) := by
          have h (y : ℕ) : |f x y| = 1 := by
            rcases hf x y with h | h <;> simp [h]
          simp only [h, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (X.card : ℤ) := by exact_mod_cast Finset.card_filter_le X _
    _ = (X.card : ℤ) ^ 2 := by simp [pow_two]

private lemma H_attained (n : ℕ) :
    ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
      ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (H n : ℤ) := by
  have hne : {m : ℕ | ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
      ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (m : ℤ)}.Nonempty := by
    refine ⟨n ^ 2, (fun _ _ => 1), (fun _ _ => Or.inl rfl), ?_⟩
    intro X hX
    have hcard : X.card ≤ n := by
      simpa using Finset.card_le_card hX
    have h := imbalance_le_card_sq (fun _ _ => 1) (fun _ _ => Or.inl rfl) X
    have hc : (X.card : ℤ) ≤ n := by exact_mod_cast hcard
    push_cast
    nlinarith [sq_nonneg ((n : ℤ) - X.card)]
  exact Nat.sInf_mem hne

private lemma exists_signing (m : ℕ) (S : Finset (Fin m → ℝ)) (hS : S.Nonempty) :
    ∃ σ : Fin m → Bool, ∀ v ∈ S,
      (∑ i, (if σ i then (1 : ℝ) else -1) * v i) ≤
        Real.sqrt (2 * Real.log S.card) *
          S.sup' hS (fun v => Real.sqrt (∑ i, v i ^ 2)) := by
  classical
  let B := Real.sqrt (2 * Real.log S.card) *
    S.sup' hS (fun v => Real.sqrt (∑ i, v i ^ 2))
  have h := massart_finite_class hS
  have hpos : (0 : ℝ) < 2 ^ m := by positivity
  have hsum : (∑ σ : Fin m → Bool,
      S.sup' hS (fun v => ∑ i, (if σ i then (1 : ℝ) else -1) * v i)) ≤
      ∑ _σ : Fin m → Bool, B := by
    simpa [B, Fintype.card_fun, mul_comm] using (div_le_iff₀ hpos).mp h
  obtain ⟨σ, _, hσ⟩ := Finset.exists_le_of_sum_le
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin m → Bool)).Nonempty) hsum
  refine ⟨σ, fun v hv => (Finset.le_sup' (fun v =>
    ∑ i, (if σ i then (1 : ℝ) else -1) * v i) hv).trans hσ⟩

private lemma exists_signing_finite (α : Type) [Fintype α]
    (S : Finset (α → ℝ)) (hS : S.Nonempty) :
    ∃ σ : α → Bool, ∀ v ∈ S,
      (∑ i, (if σ i then (1 : ℝ) else -1) * v i) ≤
        Real.sqrt (2 * Real.log S.card) *
          S.sup' hS (fun v => Real.sqrt (∑ i, v i ^ 2)) := by
  classical
  let e := Fintype.equivFin α
  let T := S.image (fun v i => v (e.symm i))
  have hT : T.Nonempty := hS.image _
  obtain ⟨σ, hσ⟩ := exists_signing (Fintype.card α) T hT
  refine ⟨fun i => σ (e i), fun v hv => ?_⟩
  have h := hσ (fun i => v (e.symm i)) (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
  have hcard : T.card = S.card := Finset.card_image_of_injective _ (by
    intro v w h
    funext i
    simpa using congrFun h (e i))
  have he (v : α → ℝ) : (∑ i : Fin (Fintype.card α), v (e.symm i) ^ 2) =
      ∑ i : α, v i ^ 2 := e.symm.sum_comp (fun i => v i ^ 2)
  have hs : T.sup' hT (fun v => Real.sqrt (∑ i, v i ^ 2)) =
      S.sup' hS (fun v => Real.sqrt (∑ i, v i ^ 2)) := by
    rw [Finset.sup'_image]
    simp only [Function.comp_def, he]
  rw [hcard, hs] at h
  convert h using 1
  simpa only [e.symm_apply_apply] using
    e.sum_comp (fun i => (if σ i then (1 : ℝ) else -1) * v (e.symm i))

private lemma finite_coloring (n : ℕ) :
    ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
      ∀ X ⊆ Finset.Icc 1 n,
        (imbalance f X : ℝ) ≤
          Real.sqrt (2 * Real.log ((2 : ℕ) ^ (n + 1))) * n := by
  classical
  let V := ↥(Finset.Icc 1 n)
  let v (p : Finset ℕ × Bool) (e : V × V) : ℝ :=
    if (e.1 : ℕ) ∈ p.1 ∧ (e.2 : ℕ) ∈ p.1 ∧ (e.1 : ℕ) < e.2 then
      (if p.2 then 1 else -1) else 0
  let P := (Finset.Icc 1 n).powerset ×ˢ (Finset.univ : Finset Bool)
  let S := P.image v
  have hP : P.Nonempty := ⟨(∅, true), by simp [P]⟩
  have hS : S.Nonempty := hP.image _
  have hcard : S.card ≤ 2 ^ (n + 1) := by
    simpa [S, P, pow_succ] using Finset.card_image_le (f := v) (s := P)
  have hnorm : S.sup' hS (fun v => Real.sqrt (∑ i, v i ^ 2)) ≤ (n : ℝ) := by
    apply Finset.sup'_le
    intro w hw
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hw
    apply (Real.sqrt_le_iff).2
    refine ⟨Nat.cast_nonneg _, ?_⟩
    calc
      ∑ i, v p i ^ 2 ≤ ∑ _i : V × V, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro e _
        simp only [v]
        split_ifs <;> norm_num
      _ = (n : ℝ) ^ 2 := by simp [V, pow_two]
  have hlog : Real.sqrt (2 * Real.log S.card) ≤
      Real.sqrt (2 * Real.log ((2 : ℕ) ^ (n + 1))) := by
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.log_le_log (by exact_mod_cast hS.card_pos) (by exact_mod_cast hcard)
  have hnn : 0 ≤ S.sup' hS (fun w => Real.sqrt (∑ i, w i ^ 2)) := by
    obtain ⟨w, hw⟩ := hS
    exact (Real.sqrt_nonneg (∑ i, w i ^ 2)).trans
      (Finset.le_sup' (fun w => Real.sqrt (∑ i, w i ^ 2)) hw)
  obtain ⟨σ, hσ⟩ := exists_signing_finite (V × V) S hS
  let f (x y : ℕ) : ℤ := if hx : x ∈ Finset.Icc 1 n then
    if hy : y ∈ Finset.Icc 1 n then
      if σ (⟨x, hx⟩, ⟨y, hy⟩) then 1 else -1
    else 1 else 1
  have hf (x y : ℕ) : f x y = 1 ∨ f x y = -1 := by
    simp only [f]
    split_ifs <;> simp
  refine ⟨f, hf, fun X hX => ?_⟩
  have hbound (b : Bool) : (∑ i : V × V,
      (if σ i then (1 : ℝ) else -1) * v (X, b) i) ≤
      Real.sqrt (2 * Real.log ((2 : ℕ) ^ (n + 1))) * n := by
    apply (hσ _ (Finset.mem_image.mpr ⟨(X, b), by simp [P, hX], rfl⟩)).trans
    exact mul_le_mul hlog hnorm hnn (Real.sqrt_nonneg _)
  have heq (b : Bool) : (∑ i : V × V,
      (if σ i then (1 : ℝ) else -1) * v (X, b) i) =
      (if b then 1 else -1) * (∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y),
        (f x y : ℝ)) := by
    simp only [Fintype.sum_prod_type]
    have hval (x y : V) : ((f x y : ℤ) : ℝ) =
        (if σ (x, y) then (1 : ℝ) else -1) := by
      simp only [f, x.property, y.property, dite_true]
      split_ifs <;> norm_num
    simp_rw [← hval]
    simp only [v]
    have hsum (g : ℕ → ℝ) : (∑ x : V, g x) = ∑ x ∈ Finset.Icc 1 n, g x :=
      (Finset.sum_subtype (Finset.Icc 1 n) (fun _ => Iff.rfl) g).symm
    have hgrid (g : ℕ → ℕ → ℝ) : (∑ x : V, ∑ y : V, g x y) =
        ∑ x ∈ Finset.Icc 1 n, ∑ y ∈ Finset.Icc 1 n, g x y := by
      calc
        _ = ∑ x : V, ∑ y ∈ Finset.Icc 1 n, g x y := by
          apply Finset.sum_congr rfl
          intro x _
          exact hsum (g x)
        _ = _ := hsum (fun x => ∑ y ∈ Finset.Icc 1 n, g x y)
    rw [hgrid (fun x y => (f x y : ℝ) *
      (if x ∈ X ∧ y ∈ X ∧ x < y then (if b then 1 else -1) else 0))]
    calc
      _ = ∑ x ∈ X, ∑ y ∈ Finset.Icc 1 n, (f x y : ℝ) *
          (if x ∈ X ∧ y ∈ X ∧ x < y then (if b then 1 else -1) else 0) := by
        symm
        apply Finset.sum_subset hX
        intro x hx hnot
        simp [hnot]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        calc
          _ = ∑ y ∈ X.filter (fun y => x < y), (f x y : ℝ) *
              (if x ∈ X ∧ y ∈ X ∧ x < y then (if b then 1 else -1) else 0) := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _ |>.trans hX)
            intro y hy hnot
            simp only [Finset.mem_filter, not_and] at hnot
            by_cases hyX : y ∈ X
            · have hxy := hnot hyX
              simp [hxy]
            · simp [hyX]
          _ = _ := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y hy
            have hy' := Finset.mem_filter.mp hy
            simp [hx, hy'.1, hy'.2, mul_comm]
  have hplus := hbound true
  have hminus := hbound false
  rw [heq] at hplus hminus
  have h : |∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y), (f x y : ℝ)| ≤
      Real.sqrt (2 * Real.log ((2 : ℕ) ^ (n + 1))) * n :=
    abs_le.mpr ⟨by simpa only [Bool.false_eq_true, ite_false, neg_one_mul, neg_neg] using
      (neg_le_neg hminus), by simpa using hplus⟩
  simpa [imbalance, Int.cast_abs, Int.cast_sum] using h

private lemma upper_growth : (fun n => (H n : ℝ)) =O[atTop]
    (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 3
  filter_upwards [eventually_ge_atTop 1] with n hn
  let B := Real.sqrt (2 * Real.log ((2 : ℕ) ^ (n + 1))) * n
  obtain ⟨f, hf, hbound⟩ := finite_coloring n
  have hH : H n ≤ ⌈B⌉₊ := by
    apply Nat.sInf_le
    refine ⟨f, hf, fun X hX => ?_⟩
    have h : (imbalance f X : ℝ) ≤ (⌈B⌉₊ : ℝ) := (hbound X hX).trans (Nat.le_ceil B)
    exact_mod_cast h
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hlog : Real.log 2 ≤ 1 := by
    convert Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) using 1; norm_num
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : Real.sqrt (2 * Real.log ((2 : ℕ) ^ (n + 1))) ≤ 2 * Real.sqrt n := by
    simp only [Nat.cast_ofNat, Real.log_pow, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ Real.sqrt (4 * (n : ℝ)) := by
        apply Real.sqrt_le_sqrt
        nlinarith
      _ = _ := by rw [Real.sqrt_mul (by norm_num)]; norm_num
  have hB : B ≤ 2 * (n : ℝ) ^ (3 / 2 : ℝ) := by
    dsimp [B]
    norm_num only [Nat.cast_ofNat] at hsqrt
    rw [hpow]
    nlinarith [mul_le_mul_of_nonneg_right hsqrt (Nat.cast_nonneg n)]
  have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
    exact Real.one_le_rpow hn' (by norm_num)
  have hceil : (⌈B⌉₊ : ℝ) < B + 1 :=
    Nat.ceil_lt_add_one (by dsimp [B]; positivity)
  have hreal : (H n : ℝ) ≤ 3 * (n : ℝ) ^ (3 / 2 : ℝ) := by
    have hcast : (H n : ℝ) ≤ ⌈B⌉₊ := by exact_mod_cast hH
    nlinarith
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (H n)),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (3 / 2 : ℝ))] using hreal

open MeasureTheory ProbabilityTheory in
open scoped ENNReal NNReal in
private lemma sign_matrix_lower : ∃ c : ℝ, 0 < c ∧
    ∀ (k : ℕ) (a : Fin k → Fin k → ℝ), (∀ i j, |a i j| = 1) →
      ∃ σ : Fin k → Bool,
        c * k * Real.sqrt k ≤ ∑ i, |∑ j, a i j * (if σ j then (1 : ℝ) else -1)| := by
  let : MeasurableSpace Bool := ⊤
  let μ : Measure Bool := (2 : ℝ≥0)⁻¹ • Measure.dirac true +
    (2 : ℝ≥0)⁻¹ • Measure.dirac false
  let : IsProbabilityMeasure μ := ⟨by
    simp [μ, ENNReal.inv_two_add_inv_two]⟩
  let g (b : Bool) : ℝ := if b then 1 else -1
  have hg : Measurable g := measurable_from_top
  have hmean : ∫ b, g b ∂μ = 0 := by
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
    simp [g]
  obtain ⟨c, C, hc, _, h⟩ := MetaMathlibExt.khintchine_inequality 1 (by norm_num)
  refine ⟨c, hc, fun k a ha => ?_⟩
  let P := Measure.pi (fun _ : Fin k => μ)
  let ε (i : Fin k) (ω : Fin k → Bool) : ℝ := g (ω i)
  have hmeas (i : Fin k) : Measurable (ε i) := hg.comp (measurable_pi_apply i)
  have hpm (i : Fin k) : ∫ ω, ε i ω ∂P = 0 := by
    change (∫ ω : Fin k → Bool, g (ω i) ∂Measure.pi (fun _ : Fin k => μ)) = 0
    rw [integral_comp_eval (μ := fun _ : Fin k => μ) (i := i) hg.aestronglyMeasurable]
    exact hmean
  have hi : iIndepFun ε P := iIndepFun_pi (fun _ => hg.aemeasurable)
  have he (i : Fin k) : c * Real.sqrt k ≤ ∫ ω, |∑ j, a i j * ε j ω| ∂P := by
    have hv := (h k (a i) (Fin k → Bool) P ε hmeas
      (fun j => Filter.Eventually.of_forall (fun ω => by
        simp only [ε, g]; split_ifs <;> simp)) hpm hi).1
    have hs : (∑ j, a i j ^ 2) = (k : ℝ) := by
      have hj (j : Fin k) : a i j ^ 2 = 1 := by nlinarith [sq_abs (a i j), ha i j]
      simp [hj]
    simpa [hs] using hv
  have hsum : c * k * Real.sqrt k ≤ ∫ ω, ∑ i, |∑ j, a i j * ε j ω| ∂P := by
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    have hb := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => he i)
    simpa [mul_assoc, mul_comm, mul_left_comm] using hb
  obtain ⟨σ, hσ⟩ := exists_integral_le (μ := P)
    (f := fun ω => ∑ i, |∑ j, a i j * ε j ω|) Integrable.of_finite
  exact ⟨σ, by simpa [ε, g] using hsum.trans hσ⟩

private lemma raw_sum_union (f : ℕ → ℕ → ℤ) (A B : Finset ℕ)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, x < y) :
    (∑ x ∈ A ∪ B, ∑ y ∈ (A ∪ B).filter (fun y => x < y), f x y) =
      (∑ x ∈ A, ∑ y ∈ A.filter (fun y => x < y), f x y) +
        (∑ x ∈ B, ∑ y ∈ B.filter (fun y => x < y), f x y) +
        (∑ x ∈ A, ∑ y ∈ B, f x y) := by
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun x hx hy =>
    (lt_irrefl x) (hAB x hx x hy)
  have hcross : (∑ x ∈ A, ∑ y ∈ B, if x < y then f x y else 0) =
      ∑ x ∈ A, ∑ y ∈ B, f x y := by
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    simp [hAB x hx y hy]
  have hback : (∑ x ∈ B, ∑ y ∈ A, if x < y then f x y else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    simp [not_lt_of_ge (hAB y hy x hx).le]
  simp only [Finset.sum_filter, Finset.sum_union hd, Finset.sum_add_distrib]
  rw [hcross, hback]
  ring

private lemma rectangle_bound (f : ℕ → ℕ → ℤ) (m : ℕ)
    (I A B : Finset ℕ) (hA : A ⊆ I) (hB : B ⊆ I)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, x < y)
    (hbound : ∀ X ⊆ I, imbalance f X ≤ (m : ℤ)) :
    |∑ x ∈ A, ∑ y ∈ B, f x y| ≤ 3 * (m : ℤ) := by
  have hsum := raw_sum_union f A B hAB
  have hu := hbound (A ∪ B) (Finset.union_subset hA hB)
  have ha := hbound A hA
  have hb := hbound B hB
  unfold imbalance at hu ha hb
  rw [eq_sub_of_add_eq' hsum.symm]
  calc
    _ ≤ |∑ x ∈ A ∪ B, ∑ y ∈ (A ∪ B).filter (fun y => x < y), f x y| +
        |(∑ x ∈ A, ∑ y ∈ A.filter (fun y => x < y), f x y) +
          (∑ x ∈ B, ∑ y ∈ B.filter (fun y => x < y), f x y)| := abs_sub _ _
    _ ≤ (m : ℤ) + ((m : ℤ) + m) :=
      add_le_add hu ((abs_add_le _ _).trans (add_le_add ha hb))
    _ = _ := by ring

private lemma signed_rectangle_bound (f : ℕ → ℕ → ℤ) (m : ℕ)
    (I A B : Finset ℕ) (hA : A ⊆ I) (hB : B ⊆ I)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, x < y)
    (hbound : ∀ X ⊆ I, imbalance f X ≤ (m : ℤ)) (σ : ℕ → Bool) :
    (∑ x ∈ A, |∑ y ∈ B, (f x y : ℝ) * (if σ y then (1 : ℝ) else -1)|) ≤
      12 * (m : ℝ) := by
  classical
  let r (x : ℕ) : ℝ := ∑ y ∈ B, (f x y : ℝ) * (if σ y then (1 : ℝ) else -1)
  have hrect (U V : Finset ℕ) (hU : U ⊆ A) (hV : V ⊆ B) :
      |∑ x ∈ U, ∑ y ∈ V, (f x y : ℝ)| ≤ 3 * (m : ℝ) := by
    exact_mod_cast rectangle_bound f m I U V (hU.trans hA) (hV.trans hB)
      (fun x hx y hy => hAB x (hU hx) y (hV hy)) hbound
  have hsign (U : Finset ℕ) (hU : U ⊆ A) : |∑ x ∈ U, r x| ≤ 6 * (m : ℝ) := by
    have heq : (∑ x ∈ U, r x) =
        (∑ x ∈ U, ∑ y ∈ B.filter (fun y => σ y), (f x y : ℝ)) -
          (∑ x ∈ U, ∑ y ∈ B.filter (fun y => ¬σ y), (f x y : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      simp only [r, Finset.sum_filter, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro y hy
      cases σ y <;> simp
    rw [heq]
    have hp := hrect U (B.filter (fun y => σ y)) hU (Finset.filter_subset _ _)
    have hn := hrect U (B.filter (fun y => ¬σ y)) hU (Finset.filter_subset _ _)
    exact (abs_sub _ _).trans (by linarith)
  have heq : (∑ x ∈ A, |r x|) =
      (∑ x ∈ A.filter (fun x => 0 ≤ r x), r x) -
        (∑ x ∈ A.filter (fun x => ¬0 ≤ r x), r x) := by
    simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h : 0 ≤ r x
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (lt_of_not_ge h)]
  change (∑ x ∈ A, |r x|) ≤ _
  rw [heq]
  have hp := hsign (A.filter (fun x => 0 ≤ r x)) (Finset.filter_subset _ _)
  have hn := hsign (A.filter (fun x => ¬0 ≤ r x)) (Finset.filter_subset _ _)
  linarith [le_abs_self (∑ x ∈ A.filter (fun x => 0 ≤ r x), r x),
    neg_le_abs (∑ x ∈ A.filter (fun x => ¬0 ≤ r x), r x)]

private lemma lower_growth : (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) =O[atTop]
    (fun n => (H n : ℝ)) := by
  obtain ⟨c, hc, hlarge⟩ := sign_matrix_lower
  apply Asymptotics.IsBigO.of_bound (72 / c)
  filter_upwards [eventually_ge_atTop 2] with n hn
  classical
  let k := n / 2
  obtain ⟨f, hf, hbound⟩ := H_attained n
  let a (i j : Fin k) : ℝ := f (i.val + 1) (j.val + k + 1)
  have ha (i j : Fin k) : |a i j| = 1 := by
    rcases hf (i.val + 1) (j.val + k + 1) with h | h <;> simp [a, h]
  obtain ⟨σ, hσ⟩ := hlarge k a ha
  let σNat (y : ℕ) : Bool := if h : y - (k + 1) < k then σ ⟨y - (k + 1), h⟩ else false
  let A := Finset.univ.image (fun i : Fin k => i.val + 1)
  let B := Finset.univ.image (fun j : Fin k => j.val + k + 1)
  have hA : A ⊆ Finset.Icc 1 n := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have hi := i.isLt
    dsimp [k] at hi
    simp only [Finset.mem_Icc]
    omega
  have hB : B ⊆ Finset.Icc 1 n := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hj := j.isLt
    dsimp [k] at hj ⊢
    simp only [Finset.mem_Icc]
    omega
  have hAB : ∀ x ∈ A, ∀ y ∈ B, x < y := by
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hi := i.isLt
    omega
  have hσNat (j : Fin k) : σNat (j.val + k + 1) = σ j := by
    have hsub : j.val + k + 1 - (k + 1) = j.val := by omega
    simp only [σNat, hsub, j.isLt, dite_true]
  have hinjA : Function.Injective (fun i : Fin k => i.val + 1) := by
    intro i j h
    exact Fin.ext (Nat.add_right_cancel h)
  have hinjB : Function.Injective (fun j : Fin k => j.val + k + 1) := by
    intro i j h
    exact Fin.ext (Nat.add_right_cancel (Nat.add_right_cancel h))
  have heq : (∑ x ∈ A, |∑ y ∈ B, (f x y : ℝ) * (if σNat y then (1 : ℝ) else -1)|) =
      ∑ i : Fin k, |∑ j : Fin k, a i j * (if σ j then (1 : ℝ) else -1)| := by
    rw [Finset.sum_image (fun i _ j _ h => hinjA h)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_image (fun i _ j _ h => hinjB h)]
    simp only [hσNat, a]
  have hsmall := signed_rectangle_bound f (H n) (Finset.Icc 1 n) A B hA hB hAB hbound σNat
  rw [heq] at hsmall
  have hrow : c * (k : ℝ) * Real.sqrt k ≤ 12 * (H n : ℝ) := hσ.trans hsmall
  have hnk : (n : ℝ) ≤ 3 * (k : ℝ) := by
    have hnat : n ≤ 3 * k := by dsimp [k]; omega
    exact_mod_cast hnat
  have hsqrt : Real.sqrt n ≤ 2 * Real.sqrt k := by
    calc
      _ ≤ Real.sqrt (4 * (k : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num)]; norm_num
  have hpow : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (show (0 : ℝ) < n by exact_mod_cast (show 0 < n by omega)),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hgrowth : (n : ℝ) ^ (3 / 2 : ℝ) ≤ 6 * (k : ℝ) * Real.sqrt k := by
    rw [hpow]
    have hm := mul_le_mul hnk hsqrt (Real.sqrt_nonneg _) (by positivity)
    nlinarith
  have hlower : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (72 / c) * (H n : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    have hm := mul_le_mul_of_nonneg_left hgrowth hc.le
    nlinarith
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (H n)),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (3 / 2 : ℝ))] using hlower

/--
For $n \ge 1$, a colouring of the pairs of $\{1,\dots,n\}$ is a function $f$ giving each pair
$x < y$ a value $f(x,y) \in \{-1, 1\}$; the imbalance of a set $X \subseteq \{1,\dots,n\}$ under $f$
is $\bigl|\sum_{x,y \in X,\ x<y} f(x,y)\bigr|$. Let $H(n)$ be the minimum, over all colourings $f$,
of the largest imbalance of a subset $X \subseteq \{1,\dots,n\}$. Then $H(n)$ grows like $n^{3/2}$:
there are constants $c, C > 0$ with $c\,n^{3/2} \le H(n) \le C\,n^{3/2}$ for all sufficiently large
$n$. The upper bound is due to Erdős, and the lower bound to Erdős and Spencer.

Source: P. Erdős and J. Spencer, Imbalances in k-colorations, Networks 1 (1971/72), no. 4, 379–385,
doi:10.1002/net.3230010407, Section 1 and its Theorem (the case k = 2); for the upper bound,
P. Erdős, Ramsey és Van der Waerden tételével kapcsolatos kombinatorikai kérdésekről (On
combinatorial problems concerning a theorem of Ramsey and van der Waerden), Mat. Lapok 14 (1963),
29–37, Theorem II; T. F. Bloom, Erdős Problems, Problem #1028, https://www.erdosproblems.com/1028;
formal-conjectures ErdosProblems/1028.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1028.lean.
-/
public theorem thetaGrowth_holds : thetaGrowth := by
  exact upper_growth.antisymm lower_growth

end MathlibExt.Combinatorics.ErdosProblem1028Wanted
