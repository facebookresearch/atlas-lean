/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The simultaneous low individual degree test and perfect completeness

This module defines the simultaneous low individual degree test: questions
(`LowIndividualDegreeTestWanted.Question`), answers
(`LowIndividualDegreeTestWanted.Answer`), the sampler
(`LowIndividualDegreeTestWanted.view`) over seeds
(`LowIndividualDegreeTestWanted.Seed`), and the verifier
(`LowIndividualDegreeTestWanted.accepts`) with its line-versus-point check
(`LowIndividualDegreeTestWanted.lineAgreement`). Lines are parametrised by
`LowIndividualDegreeTestWanted.linePoint`, with canonical base points
(`LowIndividualDegreeTestWanted.lineBase`) and parameters
(`LowIndividualDegreeTestWanted.lineParameter`) computed from axis-parallel
(`LowIndividualDegreeTestWanted.axisDirection`) and diagonal
(`LowIndividualDegreeTestWanted.diagonalDirection`) directions. Polynomial
restrictions to lines are `LowIndividualDegreeTestWanted.lineRestriction`, and
question kinds are `LowIndividualDegreeTestWanted.Question.kind`. For a finite type
`α` and an event `E` on it, `LowIndividualDegreeTestWanted.uniformProbability α E` is
the probability of `E` under the uniform distribution on `α`: the number of elements of
`α` satisfying `E` divided by the number of elements of `α` (`0` when `α` is empty).

## Main results

* `LowIndividualDegreeTestWanted.simultaneous_low_individual_degree_test_wanted`:
  let `F` be a finite field with `q = 2 ^ t` elements for an odd `t`, let
  `m, d, k ≥ 1` with `m ∣ q`, and let `χ : F → Fin m` split `F` into `m` classes
  of `q / m` elements each. The sampler maps a uniform seed `((a, b), u, s, v)` to
  the question pair `(view χ a u s v, view χ b u s v)`; each pair of question kinds
  has probability `1 / 9`, and each value of `(u, χ s, v)` has probability
  `1 / (m * q ^ (2 * m))`. The verifier is `LowIndividualDegreeTestWanted.accepts`;
  answers are `k` field values on a point, `k` univariate polynomials of degree at
  most `d` on an axis line and `k` of degree at most `m * d` on a diagonal line.
  Every tuple of `k` polynomials in `m` variables of individual degree at most `d`
  has a question-local response function (values on points, restrictions on lines)
  that wins with probability exactly one.

Sources: Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, "MIP* = RE",
arXiv:2001.04383v4, Section 7.1.1, Definitions 7.1–7.6 and Figure 3;
the canonical complement is defined in Section 3.2, Definitions 3.7–3.11.
-/

@[expose] public section

namespace LowIndividualDegreeTestWanted

def axisDirection {F : Type*} [Field F] {m : ℕ} (i : Fin m) : Fin m → F :=
  fun j => if j = i then 1 else 0

def diagonalDirection {F : Type*} [Field F] {m : ℕ}
    (i : Fin m) (v : Fin m → F) : Fin m → F :=
  fun j => if j < i then 0 else v j

def linePoint {F : Type*} [Field F] {m : ℕ}
    (u v : Fin m → F) (r : F) : Fin m → F :=
  fun j => u j + r * v j

/-- For vectors $u,v\in F^m$ over a field $F$, let $h$ be the first index for which $v_h\ne0$.
The line parameter is $u_h/v_h$ if such an index exists, and $0$ if $v=0$. -/
noncomputable def lineParameter {F : Type*} [Field F] {m : ℕ}
    (u v : Fin m → F) : F := by
  classical
  let pivots := Finset.univ.filter fun j => v j ≠ 0
  exact if h : pivots.Nonempty then u (pivots.min' h) / v (pivots.min' h) else 0

noncomputable def lineBase {F : Type*} [Field F] {m : ℕ}
    (u v : Fin m → F) : Fin m → F :=
  fun j => u j - lineParameter u v * v j

noncomputable def lineRestriction {F : Type*} [Field F] {m : ℕ}
    (g : MvPolynomial (Fin m) F) (u v : Fin m → F) : Polynomial F :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun j => Polynomial.C (u j) + Polynomial.C (v j) * Polynomial.X) g

inductive Question (F : Type*) (m : ℕ) where
  | point (u : Fin m → F)
  | axis (u : Fin m → F) (s : F)
  | diagonal (u : Fin m → F) (s : F) (v : Fin m → F)

def Question.kind {F : Type*} {m : ℕ} : Question F m → Fin 3
  | .point _ => 0
  | .axis _ _ => 1
  | .diagonal _ _ _ => 2

def Answer {F : Type*} [Field F] {m : ℕ} (d k : ℕ) : Question F m → Type _
  | .point _ => Fin k → F
  | .axis _ _ => Fin k → {p : Polynomial F // p.natDegree ≤ d}
  | .diagonal _ _ _ => Fin k → {p : Polynomial F // p.natDegree ≤ m * d}

abbrev Seed (F : Type*) (m : ℕ) :=
  (Fin 3 × Fin 3) × (Fin m → F) × F × (Fin m → F)

noncomputable def view {F : Type*} [Field F] {m : ℕ} (χ : F → Fin m)
    (a : Fin 3) (u : Fin m → F) (s : F) (v : Fin m → F) : Question F m :=
  if a = 0 then .point u
  else if a = 1 then .axis (lineBase u (axisDirection (χ s))) s
  else .diagonal (lineBase u (diagonalDirection (χ s) v)) s (diagonalDirection (χ s) v)

/-- For an event $E$ in a finite seed space $\Omega$, this is $|E|/|\Omega|$ as a real number when
$\Omega$ is nonempty, and $0$ when $\Omega$ is empty. -/
noncomputable def uniformProbability (α : Type*) [Fintype α] (event : α → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter event).card : ℝ) / (Fintype.card α : ℝ)

noncomputable def lineAgreement {F : Type*} [Field F] {m k : ℕ}
    (u v p : Fin m → F) (f : Fin k → Polynomial F) (a : Fin k → F) : Prop :=
  (∃ r : F, p = linePoint u v r) →
    ∀ j : Fin k, (f j).eval (lineParameter (fun i => p i - u i) v) = a j

noncomputable def accepts {F : Type*} [Field F] {m : ℕ} (χ : F → Fin m) (d k : ℕ) :
    (x y : Question F m) → Answer d k x → Answer d k y → Prop
  | .point _, .point _, a, b => a = b
  | .axis _ _, .axis _ _, a, b => a = b
  | .diagonal _ _ _, .diagonal _ _ _, a, b => a = b
  | .axis u s, .point p, a, b =>
      lineAgreement u (axisDirection (χ s)) p (fun j => (a j).val) b
  | .point p, .axis u s, a, b =>
      lineAgreement u (axisDirection (χ s)) p (fun j => (b j).val) a
  | .diagonal u s v, .point p, a, b =>
      lineAgreement u (diagonalDirection (χ s) v) p (fun j => (a j).val) b
  | .point p, .diagonal u s v, a, b =>
      lineAgreement u (diagonalDirection (χ s) v) p (fun j => (b j).val) a
  | .axis _ _, .diagonal _ _ _, _, _ => True
  | .diagonal _ _ _, .axis _ _, _, _ => True

private theorem view_kind {F : Type*} [Field F] {m : ℕ} (χ : F → Fin m)
    (a : Fin 3) (u : Fin m → F) (s : F) (v : Fin m → F) :
    (view χ a u s v).kind = a := by
  have hall : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases hall a with rfl | rfl | rfl
  · simp [view, Question.kind]
  · simp [view, Question.kind, show (1 : Fin 3) ≠ 0 by decide]
  · simp [view, Question.kind, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide]

private theorem view_zero {F : Type*} [Field F] {m : ℕ} (χ : F → Fin m)
    (u : Fin m → F) (s : F) (v : Fin m → F) :
    view χ 0 u s v = .point u := by
  simp [view]

private theorem view_one {F : Type*} [Field F] {m : ℕ} (χ : F → Fin m)
    (u : Fin m → F) (s : F) (v : Fin m → F) :
    view χ 1 u s v = .axis (lineBase u (axisDirection (χ s))) s := by
  simp [view, show (1 : Fin 3) ≠ 0 by decide]

private theorem view_two {F : Type*} [Field F] {m : ℕ} (χ : F → Fin m)
    (u : Fin m → F) (s : F) (v : Fin m → F) :
    view χ 2 u s v =
      .diagonal (lineBase u (diagonalDirection (χ s) v)) s
        (diagonalDirection (χ s) v) := by
  simp [view, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

open scoped Classical in
private theorem lineParameter_zero_of_empty {F : Type*} [Field F] {m : ℕ}
    (w v : Fin m → F)
    (h : ¬ (Finset.univ.filter fun j => v j ≠ 0).Nonempty) :
    lineParameter w v = 0 := by
  unfold lineParameter
  simp [h]

open scoped Classical in
private theorem lineParameter_eq_of_nonempty {F : Type*} [Field F] {m : ℕ}
    (w v : Fin m → F)
    (h : (Finset.univ.filter fun j => v j ≠ 0).Nonempty) :
    lineParameter w v = w ((Finset.univ.filter fun j => v j ≠ 0).min' h) /
      v ((Finset.univ.filter fun j => v j ≠ 0).min' h) := by
  unfold lineParameter
  simp [h]

open scoped Classical in
private theorem linePoint_lineParameter {F : Type*} [Field F] {m : ℕ}
    (u v p : Fin m → F) (hr : ∃ r : F, p = linePoint u v r) :
    linePoint u v (lineParameter (fun i => p i - u i) v) = p := by
  obtain ⟨r, rfl⟩ := hr
  by_cases h : (Finset.univ.filter fun j => v j ≠ 0).Nonempty
  · rw [lineParameter_eq_of_nonempty _ _ h]
    have hw : linePoint u v r ((Finset.univ.filter fun j => v j ≠ 0).min' h) -
          u ((Finset.univ.filter fun j => v j ≠ 0).min' h) =
        r * v ((Finset.univ.filter fun j => v j ≠ 0).min' h) := by
      simp only [linePoint]
      ring
    rw [hw]
    have hne : v ((Finset.univ.filter fun j => v j ≠ 0).min' h) ≠ 0 :=
      (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    rw [mul_div_cancel_right₀ _ hne]
  · rw [lineParameter_zero_of_empty _ _ h]
    have hall : ∀ j, v j = 0 := fun j => not_not.mp fun hj =>
      h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    funext j
    simp [linePoint, hall j]

private theorem lineRestriction_eval {F : Type*} [Field F] {m : ℕ}
    (g : MvPolynomial (Fin m) F) (u v : Fin m → F) (r : F) :
    (lineRestriction g u v).eval r = MvPolynomial.eval (linePoint u v r) g := by
  have hcomp : (Polynomial.evalRingHom r).comp Polynomial.C = RingHom.id F := by
    ext a
    simp
  have hfun : (fun j => Polynomial.evalRingHom r
      (Polynomial.C (u j) + Polynomial.C (v j) * Polynomial.X)) =
      (fun j => u j + r * v j) := by
    funext j
    simp
    ring
  have h := MvPolynomial.map_eval₂Hom (f := Polynomial.C)
    (g := fun j => Polynomial.C (u j) + Polynomial.C (v j) * Polynomial.X)
    (φ := Polynomial.evalRingHom r) g
  unfold lineRestriction linePoint
  rw [show (MvPolynomial.eval₂Hom Polynomial.C _ g).eval r =
      Polynomial.evalRingHom r (MvPolynomial.eval₂Hom Polynomial.C _ g) from rfl]
  rw [h, hcomp, hfun]
  rfl

private theorem agreement_eval {F : Type*} [Field F] {m : ℕ}
    (g : MvPolynomial (Fin m) F) (u v p : Fin m → F)
    (hr : ∃ r : F, p = linePoint u v r) :
    (lineRestriction g u v).eval (lineParameter (fun i => p i - u i) v) =
      MvPolynomial.eval p g := by
  have hpt := linePoint_lineParameter u v p hr
  rw [lineRestriction_eval, hpt]

private theorem natDegree_linear_factor {F : Type*} [Field F] (a b : F) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
  rw [add_comm]
  exact Polynomial.natDegree_linear_le

private theorem natDegree_lineRestriction_le_of_forall {F : Type*} [Field F]
    {m : ℕ} (g : MvPolynomial (Fin m) F) (u v : Fin m → F) (B : Fin m → ℕ)
    (hB : ∀ j, (Polynomial.C (u j) + Polynomial.C (v j) * Polynomial.X).natDegree ≤ B j)
    (D : ℕ) (hD : ∀ s ∈ g.support, ∑ i ∈ s.support, s i * B i ≤ D) :
    (lineRestriction g u v).natDegree ≤ D := by
  unfold lineRestriction
  rw [MvPolynomial.as_sum g, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [MvPolynomial.eval₂Hom_monomial]
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, Nat.zero_add]
  rw [show s.prod (fun i k => (Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X) ^ k) =
      ∏ i ∈ s.support, (Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X) ^ (s i) from rfl]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le) ?_
  refine le_trans (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hB i)) ?_
  exact hD s hs

private theorem natDegree_axisRestriction_le {F : Type*} [Field F] {m d : ℕ}
    (g : MvPolynomial (Fin m) F) (u : Fin m → F) (idx : Fin m)
    (hdegree : ∀ i : Fin m, g.degreeOf i ≤ d) :
    (lineRestriction g u (axisDirection idx)).natDegree ≤ d := by
  refine natDegree_lineRestriction_le_of_forall g u _ (fun i => if i = idx then 1 else 0) ?_ d ?_
  · intro j
    by_cases hj : j = idx
    · simp only [hj, ite_true]
      exact natDegree_linear_factor _ _
    · have hvj : ((axisDirection idx : Fin m → F)) j = 0 := by simp [axisDirection, hj]
      simp only [hvj, map_zero, zero_mul, add_zero, Polynomial.natDegree_C]
      simp [hj]
  · intro s hs
    have hterm : ∀ i ∈ s.support, s i * (if i = idx then 1 else 0) =
        (if i = idx then s i else 0) := by
      intro i _
      split_ifs with hi
      · rw [Nat.mul_one]
      · rw [Nat.mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem
    · exact (MvPolynomial.degreeOf_le_iff.mp (hdegree idx)) s hs
    · exact Nat.zero_le d

private theorem natDegree_diagRestriction_le {F : Type*} [Field F] {m d : ℕ}
    (g : MvPolynomial (Fin m) F) (u v : Fin m → F)
    (hdegree : ∀ i : Fin m, g.degreeOf i ≤ d) :
    (lineRestriction g u v).natDegree ≤ m * d := by
  refine natDegree_lineRestriction_le_of_forall g u v (fun _ => 1) (fun j => ?_) (m * d) ?_
  · exact natDegree_linear_factor _ _
  · intro s hs
    simp only [Nat.mul_one]
    have hle : ∀ i ∈ s.support, s i ≤ d := fun i _ =>
      (MvPolynomial.degreeOf_le_iff.mp (hdegree i)) s hs
    have hsum := Finset.sum_le_card_nsmul s.support (fun i => s i) d hle
    rw [nsmul_eq_mul] at hsum
    refine le_trans hsum ?_
    have hcard : s.support.card ≤ m := by
      have h := Finset.card_le_univ s.support
      rwa [Fintype.card_fin] at h
    exact Nat.mul_le_mul_right d hcard

private noncomputable def strategy {F : Type*} [Field F] {m d k : ℕ} (χ : F → Fin m)
    (g : Fin k → MvPolynomial (Fin m) F)
    (hdegree : ∀ (j : Fin k) (i : Fin m), (g j).degreeOf i ≤ d) :
    (x : Question F m) → Answer d k x
  | .point u => fun j => MvPolynomial.eval u (g j)
  | .axis u s => fun j => ⟨lineRestriction (g j) u (axisDirection (χ s)),
      natDegree_axisRestriction_le (g j) u (χ s) (hdegree j)⟩
  | .diagonal u s v => fun j =>
      ⟨lineRestriction (g j) u (diagonalDirection (χ s) v),
        natDegree_diagRestriction_le (g j) u _ (hdegree j)⟩

open scoped Classical in
private theorem uniformProbability_eq_filter_card (α : Type*) [Fintype α]
    (event : α → Prop) :
    uniformProbability α event =
      ((Finset.univ.filter event).card : ℝ) / (Fintype.card α : ℝ) := by
  unfold uniformProbability
  congr 1

open scoped Classical in
private theorem uniformProbability_eq_one {α : Type*} [Fintype α]
    {event : α → Prop} (h : ∀ x, event x) (hne : Fintype.card α ≠ 0) :
    uniformProbability α event = 1 := by
  have hfilter : Finset.univ.filter event = Finset.univ :=
    Finset.filter_true_of_mem (fun x _ => h x)
  rw [uniformProbability_eq_filter_card, hfilter, Finset.card_univ]
  exact div_self (Nat.cast_ne_zero.mpr hne)

open scoped Classical in
private theorem uniformProbability_selector {F : Type*} [Field F] [Fintype F]
    (m : ℕ) (q t : ℕ) (hq : q = 2 ^ t) (hcard : Fintype.card F = q)
    (a b : Fin 3) :
    uniformProbability (Seed F m) (fun s => (s.1.1, s.1.2) = (a, b)) = (9 : ℝ)⁻¹ := by
  classical
  have hiff : ∀ s : Seed F m, (((s.1.1, s.1.2) = (a, b)) ↔ (s.1 = (a, b))) :=
    fun s => Iff.rfl
  rw [uniformProbability_eq_filter_card]
  simp only [hiff]
  have hcard1 : (Finset.univ.filter (fun p : Fin 3 × Fin 3 => p = (a, b))).card = 1 := by
    have h : Finset.univ.filter (fun p : Fin 3 × Fin 3 => p = (a, b)) = {(a, b)} := by
      ext x
      simp
    rw [h, Finset.card_singleton]
  have hprod : (Finset.univ.filter (fun s : Seed F m => s.1 = (a, b))) =
      (Finset.univ.filter (fun p : Fin 3 × Fin 3 => p = (a, b))) ×ˢ Finset.univ := by
    ext x
    simp [Finset.mem_filter, Finset.mem_product]
  have hfilter : (Finset.univ.filter (fun s : Seed F m => s.1 = (a, b))).card =
      Fintype.card ((Fin m → F) × F × (Fin m → F)) := by
    rw [hprod, Finset.card_product, hcard1, Finset.card_univ, one_mul]
  rw [hfilter]
  have hqpos : 0 < q := by rw [hq]; positivity
  have hFpos : 0 < Fintype.card F := by rw [hcard]; exact hqpos
  have hFne : Nonempty F := Fintype.card_pos_iff.mp hFpos
  have h1 : 0 < Fintype.card (Fin m → F) :=
    Fintype.card_pos_iff.mpr ⟨fun _ => Classical.choice hFne⟩
  have hBpos : 0 < Fintype.card ((Fin m → F) × F × (Fin m → F)) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_pos h1 (Nat.mul_pos hFpos h1)
  have hA : Fintype.card (Fin 3 × Fin 3) = 9 := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have htotal : Fintype.card (Seed F m) =
      9 * Fintype.card ((Fin m → F) × F × (Fin m → F)) := by
    change Fintype.card ((Fin 3 × Fin 3) × (Fin m → F) × F × (Fin m → F)) = _
    rw [Fintype.card_prod, hA]
  rw [htotal, Nat.cast_mul]
  have hBne : (Fintype.card ((Fin m → F) × F × (Fin m → F)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt hBpos)
  have h9 : ((9 : ℕ) : ℝ) = 9 := by norm_num
  rw [h9]
  field_simp

open scoped Classical in
private theorem uniformProbability_index {F : Type*} [Field F] [Fintype F]
    (m : ℕ) (q t : ℕ) (hq : q = 2 ^ t) (hcard : Fintype.card F = q)
    (hm : 1 ≤ m) (hdiv : m ∣ q) (χ : F → Fin m)
    (hχ : ∀ i : Fin m, (Finset.univ.filter fun s => χ s = i).card = q / m)
    (u : Fin m → F) (i : Fin m) (v : Fin m → F) :
    uniformProbability (Seed F m)
        (fun s => s.2.1 = u ∧ χ s.2.2.1 = i ∧ s.2.2.2 = v) =
      ((m * q ^ (2 * m) : ℕ) : ℝ)⁻¹ := by
  classical
  unfold uniformProbability
  rw [Finset.filter_congr_decidable _
    (fun s : Seed F m => s.2.1 = u ∧ χ s.2.2.1 = i ∧ s.2.2.2 = v) _]
  have hu : (Finset.univ.filter (fun w : Fin m → F => w = u)).card = 1 := by
    have h : Finset.univ.filter (fun w : Fin m → F => w = u) = {u} := by ext x; simp
    rw [h, Finset.card_singleton]
  have hv : (Finset.univ.filter (fun w : Fin m → F => w = v)).card = 1 := by
    have h : Finset.univ.filter (fun w : Fin m → F => w = v) = {v} := by ext x; simp
    rw [h, Finset.card_singleton]
  have hprod : (Finset.univ.filter
        (fun s : Seed F m => s.2.1 = u ∧ χ s.2.2.1 = i ∧ s.2.2.2 = v)) =
      Finset.univ ×ˢ ((Finset.univ.filter (fun w : Fin m → F => w = u)) ×ˢ
        ((Finset.univ.filter (fun c : F => χ c = i)) ×ˢ
          (Finset.univ.filter (fun w : Fin m → F => w = v)))) := by
    ext x
    simp [Finset.mem_filter, Finset.mem_product]
  have hA0 : Fintype.card (Fin 3 × Fin 3) = 9 := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hfilter : (Finset.univ.filter
        (fun s : Seed F m => s.2.1 = u ∧ χ s.2.2.1 = i ∧ s.2.2.2 = v)).card =
      9 * (q / m) := by
    rw [hprod, Finset.card_product, Finset.card_product, Finset.card_product,
      Finset.card_univ, hu, hχ i, hv, hA0, one_mul, mul_one]
  rw [hfilter]
  have hqpos : 0 < q := by rw [hq]; positivity
  have hQ : Fintype.card (Fin m → F) = q ^ m := by
    rw [Fintype.card_pi]
    simp [hcard]
  have htotal : Fintype.card (Seed F m) = 9 * (q ^ m * (q * q ^ m)) := by
    change Fintype.card ((Fin 3 × Fin 3) × (Fin m → F) × F × (Fin m → F)) = _
    rw [Fintype.card_prod, hA0, Fintype.card_prod, Fintype.card_prod, hcard, hQ]
  rw [htotal]
  have hle : m ≤ q := Nat.le_of_dvd hqpos hdiv
  have hepos : 0 < q / m := Nat.div_pos hle hm
  have hnat : (9 * (q / m)) * (m * q ^ (2 * m)) = 9 * (q ^ m * (q * q ^ m)) := by
    have hpow : q ^ (2 * m) = (q ^ m) ^ 2 := by rw [mul_comm 2 m, pow_mul]
    rw [hpow]
    set E := q / m
    have he' : m * E = q := Nat.mul_div_cancel' hdiv
    rw [← he']
    ring
  have hreal : ((9 * (q / m) : ℕ) : ℝ) * ((m * q ^ (2 * m) : ℕ) : ℝ) =
      ((9 * (q ^ m * (q * q ^ m)) : ℕ) : ℝ) := by exact_mod_cast hnat
  have hTGne : ((m * q ^ (2 * m) : ℕ) : ℝ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    exact ne_of_gt (Nat.mul_pos (Nat.lt_of_lt_of_le (by decide) hm)
      (pow_pos hqpos _))
  have hFCne : ((9 * (q / m) : ℕ) : ℝ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    exact ne_of_gt (Nat.mul_pos (by decide) hepos)
  rw [← hreal]
  field_simp

private theorem wins_of_selectors {F : Type*} [Field F] {m d k : ℕ}
    (χ : F → Fin m) (g : Fin k → MvPolynomial (Fin m) F)
    (hdegree : ∀ (j : Fin k) (i : Fin m), (g j).degreeOf i ≤ d)
    (a b : Fin 3) (U : Fin m → F) (S : F) (V : Fin m → F) :
    accepts χ d k (view χ a U S V) (view χ b U S V)
      (strategy χ g hdegree (view χ a U S V))
      (strategy χ g hdegree (view χ b U S V)) := by
  have hall : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
  rcases hall a with rfl | rfl | rfl <;> rcases hall b with rfl | rfl | rfl
  · rw [view_zero]
    rfl
  · rw [view_zero, view_one]
    intro hmem j
    exact agreement_eval (g j) _ _ _ hmem
  · rw [view_zero, view_two]
    intro hmem j
    exact agreement_eval (g j) _ _ _ hmem
  · rw [view_one, view_zero]
    intro hmem j
    exact agreement_eval (g j) _ _ _ hmem
  · rw [view_one]
    rfl
  · rw [view_one, view_two]
    trivial
  · rw [view_two, view_zero]
    intro hmem j
    exact agreement_eval (g j) _ _ _ hmem
  · rw [view_two, view_one]
    trivial
  · rw [view_two]
    rfl

-- The conclusions hold without using `ht`, `hd` or `hk`, and the nested `hdegree`
-- binder is used only through the private strategy answers.
set_option linter.unusedVariables false in
/-- The simultaneous low individual degree test, including perfect completeness.
The uniform seed uses shared point, field-element, and direction registers for both players.
Both line questions carry the field element `s`; the coordinate index is `χ s` for a fixed
partition `χ` of the field into `m` classes of equal size. Lines are encoded using the canonical
projection along their direction, with the first nonzero coordinate as pivot; zero directions are
retained. The index mass is stated for the seed projected to `(u, χ s, v)`.
Answers are formal univariate polynomials, bounded separately for axis and diagonal lines.
For every fixed tuple of formal multivariate polynomials bounded in each variable,
one question-local response function supplies their values and restrictions to both players
and has winning probability exactly one under the specified sampler and verifier.

Source: Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, "MIP* = RE",
arXiv:2001.04383v4, Section 7.1.1, Definitions 7.1–7.6 and Figure 3;
the canonical complement is defined in Section 3.2, Definitions 3.7–3.11. -/
public theorem simultaneous_low_individual_degree_test_wanted
    (F : Type*) [Field F] [Fintype F] (q t m d k : ℕ)
    (hq : q = 2 ^ t) (ht : Odd t) (hcard : Fintype.card F = q)
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hk : 1 ≤ k) (hdiv : m ∣ q) (χ : F → Fin m)
    (hχ : ∀ i : Fin m, (Finset.univ.filter fun s => χ s = i).card = q / m) :
    ∃ (Q : Seed F m → Question F m × Question F m)
      (V : (x y : Question F m) → Answer d k x → Answer d k y → Prop),
      (∀ s : Seed F m,
        Q s = (view χ s.1.1 s.2.1 s.2.2.1 s.2.2.2,
          view χ s.1.2 s.2.1 s.2.2.1 s.2.2.2)) ∧
      (∀ a b : Fin 3,
        uniformProbability (Seed F m)
          (fun s => ((Q s).1.kind, (Q s).2.kind) = (a, b)) = (9 : ℝ)⁻¹) ∧
      (∀ (u : Fin m → F) (i : Fin m) (v : Fin m → F),
        uniformProbability (Seed F m)
          (fun s => s.2.1 = u ∧ χ s.2.2.1 = i ∧ s.2.2.2 = v) =
          ((m * q ^ (2 * m) : ℕ) : ℝ)⁻¹) ∧
      (∀ (x y : Question F m) (a : Answer d k x) (b : Answer d k y),
        V x y a b ↔ accepts χ d k x y a b) ∧
      (∀ (g : Fin k → MvPolynomial (Fin m) F)
        (hdegree : ∀ (j : Fin k) (i : Fin m), (g j).degreeOf i ≤ d),
        ∃ S : (x : Question F m) → Answer d k x,
          (∀ u : Fin m → F, S (.point u) = fun j => MvPolynomial.eval u (g j)) ∧
          (∀ (u : Fin m → F) (s : F) (j : Fin k),
            (S (.axis u s) j).val = lineRestriction (g j) u (axisDirection (χ s))) ∧
          (∀ (u : Fin m → F) (s : F) (v : Fin m → F) (j : Fin k),
            (S (.diagonal u s v) j).val =
              lineRestriction (g j) u (diagonalDirection (χ s) v)) ∧
          uniformProbability (Seed F m)
            (fun s => V (Q s).1 (Q s).2 (S (Q s).1) (S (Q s).2)) = 1) := by
  classical
  refine ⟨fun s => (view χ s.1.1 s.2.1 s.2.2.1 s.2.2.2,
    view χ s.1.2 s.2.1 s.2.2.1 s.2.2.2), accepts χ d k, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    rfl
  · intro a b
    change uniformProbability (Seed F m)
        (fun s => ((view χ s.1.1 s.2.1 s.2.2.1 s.2.2.2).kind,
          (view χ s.1.2 s.2.1 s.2.2.1 s.2.2.2).kind) = (a, b)) = (9 : ℝ)⁻¹
    have hiff : ∀ s : Seed F m,
        ((((view χ s.1.1 s.2.1 s.2.2.1 s.2.2.2).kind,
          (view χ s.1.2 s.2.1 s.2.2.1 s.2.2.2).kind) = (a, b)) ↔
          ((s.1.1, s.1.2) = (a, b))) := by
      intro s
      rw [view_kind, view_kind]
    simp only [hiff]
    exact uniformProbability_selector m q t hq hcard a b
  · intro u i v
    exact uniformProbability_index m q t hq hcard hm hdiv χ hχ u i v
  · intro x y a b
    rfl
  · intro g hdegree
    refine ⟨strategy χ g hdegree, (fun u => rfl), (fun u s j => rfl),
      (fun u s v j => rfl), ?_⟩
    apply uniformProbability_eq_one
    · intro s
      exact wins_of_selectors χ g hdegree s.1.1 s.1.2 s.2.1 s.2.2.1 s.2.2.2
    · have hqpos : 0 < q := by rw [hq]; positivity
      have hFpos : 0 < Fintype.card F := by rw [hcard]; exact hqpos
      have hFne : Nonempty F := Fintype.card_pos_iff.mp hFpos
      have hseed : Nonempty (Seed F m) :=
        ⟨((0, 0), (fun _ => Classical.choice hFne),
          Classical.choice hFne, (fun _ => Classical.choice hFne))⟩
      exact ne_of_gt (Fintype.card_pos_iff.mpr hseed)

end LowIndividualDegreeTestWanted
