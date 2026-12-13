/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Krasikov's discrete Laguerre inequality for mesh at least one

The proof here expands $p(x)/(p(x+1)-p(x))$ in partial fractions for gaps strictly above one.
A dilation of all roots followed by a limit gives the case of gaps equal to one.
-/

public noncomputable section
namespace Polynomial
open Finset
namespace DiscreteLaguerre
private def poly {d : ℕ} (a : Fin d → ℝ) : ℝ[X] := ∏ j, (X - C (a j))
private lemma mon {d : ℕ} (a : Fin d → ℝ) : (poly a).Monic :=
  monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (a j)
private lemma deg {d : ℕ} (a : Fin d → ℝ) : (poly a).natDegree = d := by simp [poly]
private lemma ev {d : ℕ} (a : Fin d → ℝ) (x : ℝ) : (poly a).eval x = ∏ j, (x - a j) := by
  simp [poly, eval_prod]
private lemma root {d : ℕ} (a : Fin d → ℝ) (j : Fin d) : (poly a).eval (a j) = 0 := by
  rw [ev]; exact prod_eq_zero (mem_univ j) (sub_self _)
private def diff (p : ℝ[X]) := taylor 1 p - p
private lemma dev (p : ℝ[X]) (x : ℝ) : (diff p).eval x = p.eval (x + 1) - p.eval x := by
  rw [diff, eval_sub, taylor_eval]

private lemma diff_degree {n : ℕ} (a : Fin (n + 1) → ℝ) :
    (diff (poly a)).natDegree = n ∧ (diff (poly a)).leadingCoeff = (n + 1 : ℕ) := by
  let b (i : Fin (n + 1)) := a i - 1
  have eq : taylor 1 (poly a) = poly b := by
    apply Polynomial.funext; intro x; rw [taylor_eval, ev, ev]; apply prod_congr rfl
    intro i _; dsimp [b]; ring
  have nx (v : Fin (n + 1) → ℝ) : (poly v).coeff n = -∑ j, v j := by
    have h := Monic.nextCoeff_prod univ (fun j ↦ X - C (v j)) (fun j _ ↦ monic_X_sub_C (v j))
    change (poly v).nextCoeff = _ at h
    rw [nextCoeff_of_natDegree_pos (by rw [deg]; omega), deg] at h; simpa using h
  have top : (diff (poly a)).coeff n = (n + 1 : ℕ) := by
    rw [diff, eq, coeff_sub, nx, nx]; simp [b, sum_sub_distrib]
  have dd : (diff (poly a)).natDegree ≤ n := by
    rw [diff, eq]; exact Nat.le_of_lt_succ (IsMonicOfDegree.natDegree_sub_lt (by omega : n + 1 ≠ 0)
      ⟨deg b, mon b⟩ ⟨deg a, mon a⟩)
  have d := natDegree_eq_of_le_of_coeff_ne_zero dd (by rw [top]; positivity)
  exact ⟨d, by rwa [leadingCoeff, d]⟩

-- Two evaluations strictly inside the same old gap have the same nonzero sign.
private lemma same_gap {n : ℕ} (a : Fin (n + 1) → ℝ) (mono : StrictMono a) (i : Fin n)
    {x y : ℝ} (hx : x ∈ Set.Ioo (a i.castSucc) (a i.succ))
    (hy : y ∈ Set.Ioo (a i.castSucc) (a i.succ)) : 0 < (poly a).eval x * (poly a).eval y := by
  rw [ev, ev, ← prod_mul_distrib]; apply prod_pos; intro j _
  by_cases h : j ≤ i.castSucc
  · exact mul_pos (sub_pos.mpr ((mono.monotone h).trans_lt hx.1))
      (sub_pos.mpr ((mono.monotone h).trans_lt hy.1))
  · have le : i.succ ≤ j := lt_of_not_ge h
    exact mul_pos_of_neg_of_neg (sub_neg.mpr (hx.2.trans_le (mono.monotone le)))
      (sub_neg.mpr (hy.2.trans_le (mono.monotone le)))

private lemma locate {n : ℕ} (a : Fin (n + 1) → ℝ) (mono : StrictMono a)
    (sep : ∀ i : Fin n, a i.castSucc + 1 < a i.succ) :
    ∃ b : Fin n → ℝ, (∀ i, a i.castSucc < b i ∧ b i + 1 < a i.succ) ∧
      diff (poly a) = C ((n + 1 : ℕ) : ℝ) * poly b := by
  let g := diff (poly a); have ⟨gd, gl⟩ := diff_degree a
  have loc (i : Fin n) : ∃ t ∈ Set.Ioo (a i.castSucc) (a i.succ - 1), g.eval t = 0 := by
    let l := a i.castSucc; let r := a i.succ
    have gap : l + 1 < r := sep i
    have prod := same_gap a mono i (x := l + 1) (y := r - 1)
      (show l < l + 1 ∧ l + 1 < r from ⟨by linarith, gap⟩)
      (show l < r - 1 ∧ r - 1 < r from ⟨by linarith, by linarith⟩)
    have ga : g.eval l = (poly a).eval (l + 1) := by rw [dev, root, sub_zero]
    have gb : g.eval (r - 1) = -(poly a).eval (r - 1) := by rw [dev, sub_add_cancel, root, zero_sub]
    have neg : g.eval l * g.eval (r - 1) < 0 := by rw [ga, gb, mul_neg]; linarith
    have ord : l ≤ r - 1 := by linarith
    rcases mul_neg_iff.mp neg with h | h
    · exact intermediate_value_Ioo' ord g.continuousOn ⟨h.2, h.1⟩
    · exact intermediate_value_Ioo ord g.continuousOn ⟨h.1, h.2⟩
  choose b bounds zero using loc
  have bm : StrictMono b := by
    intro i j ij; have le : i.succ ≤ j.castSucc := ij
    exact ((bounds i).2.trans_le (by linarith [mono.monotone le])).trans (bounds j).1
  have eq : g = C ((n + 1 : ℕ) : ℝ) * poly b := by
    let q := C ((n + 1 : ℕ) : ℝ) * poly b
    have pn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have qn : q ≠ 0 := mul_ne_zero (C_ne_zero.mpr pn) (mon b).ne_zero
    have gn : g ≠ 0 := fun h ↦ pn (by simpa [g, h] using gl.symm)
    have dg : g.degree = n := by rw [degree_eq_natDegree gn, gd]
    have dq : q.degree = n := by rw [degree_eq_natDegree qn, natDegree_C_mul pn, deg]
    apply eq_of_degree_le_of_eval_index_eq univ bm.injective.injOn
    · simp [dg]
    · exact dg.trans dq.symm
    · change g.leadingCoeff = q.leadingCoeff; rw [gl]
      simp only [q, leadingCoeff_mul, leadingCoeff_C, (mon b).leadingCoeff, mul_one]
    · intro i _; rw [zero i, eval_mul, root, mul_zero]
  exact ⟨b, fun i ↦ ⟨(bounds i).1, by linarith [(bounds i).2]⟩, eq⟩

private def omitFactor {n : ℕ} (b : Fin n → ℝ) (i : Fin n) (t : ℝ) := ∏ j ∈ univ.erase i, (t - b j)
private lemma extract {n : ℕ} (b : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    (poly b).eval t = (t - b i) * omitFactor b i t := by
  rw [ev]; exact (mul_prod_erase _ _ (mem_univ i)).symm

-- The residue numerator and the product omitting the pole have opposite signs.
private lemma signs {n : ℕ} (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) (mono : StrictMono a)
    (br : ∀ i, a i.castSucc < b i ∧ b i + 1 < a i.succ)
    (eq : diff (poly a) = C ((n + 1 : ℕ) : ℝ) * poly b) (i : Fin n) {x y : ℝ}
    (hx : x ∈ Set.Ioo (a i.castSucc) (a i.succ)) (lo : a i.castSucc - 1 ≤ y) (hi : y ≤ a i.succ) :
    (poly a).eval x * omitFactor b i y < 0 := by
  let l := a i.castSucc
  have m := same_gap a mono i hx (y := l + 1) (show l < l + 1 ∧ l + 1 < a i.succ from
    ⟨by linarith, by linarith [(br i).1, (br i).2]⟩)
  have base : (poly a).eval (l + 1) = (n + 1 : ℕ) * ((l - b i) * omitFactor b i l) := by
    have h := congrArg (eval l) eq
    rw [dev, root, sub_zero, eval_mul, eval_C, extract b i] at h; exact h
  have hsame : 0 < omitFactor b i l * omitFactor b i y := by
    rw [omitFactor, omitFactor, ← prod_mul_distrib]; apply prod_pos; intro j hj
    have ne := (mem_erase.mp hj).1
    rcases lt_or_gt_of_ne ne with lt | gt
    · have ord : j.succ ≤ i.castSucc := lt
      have t := (br j).2.trans_le (mono.monotone ord)
      exact mul_pos (by dsimp [l]; linarith) (by linarith)
    · have ord : i.succ ≤ j.castSucc := gt
      have t := (mono.monotone ord).trans_lt (br j).1
      exact mul_pos_of_neg_of_neg (by dsimp [l]; linarith [(br i).1, (br i).2]) (by linarith)
  have neg : l - b i < 0 := sub_neg.mpr (br i).1
  rw [base] at m
  have neg₁ : (poly a).eval x * omitFactor b i l < 0 := by
    by_contra! non; have bad := mul_nonpos_of_nonneg_of_nonpos non (mul_nonpos_of_nonneg_of_nonpos
      (show (0 : ℝ) ≤ (n + 1 : ℕ) by positivity) neg.le); nlinarith
  rcases mul_pos_iff.mp hsame with h | h <;> rcases mul_neg_iff.mp neg₁ with h' | h' <;> first
    | exact mul_neg_of_pos_of_neg h'.1 h.2 | exact mul_neg_of_neg_of_pos h'.1 h.2 | linarith

-- Divide by the monic nodal polynomial and interpolate the remainder at its simple roots.
private lemma fraction_expansion {n : ℕ} (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) (bm : StrictMono b) :
    ∃ c : ℝ, ∀ t : ℝ, (∀ i, t ≠ b i) → (poly a).eval t / (poly b).eval t =
      t + c + ∑ i, ((poly a).eval (b i) / omitFactor b i (b i)) / (t - b i) := by
  classical
  let F := poly a; let H := poly b; let R := F %ₘ H; let Q := F /ₘ H
  have dq : Q.natDegree = 1 := by rw [natDegree_divByMonic F (mon b), deg, deg]; omega
  have dm : H.degree ≤ F.degree := by rw [degree_eq_natDegree (mon b).ne_zero,
    degree_eq_natDegree (mon a).ne_zero, deg, deg]; exact_mod_cast Nat.le_succ n
  have lc : Q.leadingCoeff = 1 :=
    (leadingCoeff_divByMonic_of_monic (mon b) dm).trans (mon a).leadingCoeff
  have qform : Q = X + C (Q.coeff 0) := by
    have h := eq_X_add_C_of_natDegree_le_one dq.le
    have e : Q.coeff 1 = 1 := by rw [← lc, ← coeff_natDegree, dq]
    rwa [e, C_1, one_mul] at h
  have dr : R.degree < (univ : Finset (Fin n)).card := by
    simpa only [card_univ, Fintype.card_fin, ← deg b, ← degree_eq_natDegree (mon b).ne_zero] using
      degree_modByMonic_lt F (mon b)
  have rem := Lagrange.eq_interpolate (f := R) bm.injective.injOn dr
  rw [Lagrange.interpolate_eq_sum] at rem
  have decomposition : R + H * Q = F := modByMonic_add_div ..
  have same (i : Fin n) : R.eval (b i) = F.eval (b i) := by
    have h := congrArg (eval (b i)) decomposition
    simpa only [eval_add, eval_mul, H, root, zero_mul, add_zero] using h
  refine ⟨Q.coeff 0, fun t nz ↦ ?_⟩
  have hne : H.eval t ≠ 0 := by
    rw [ev]; exact prod_ne_zero_iff.mpr (fun i _ ↦ sub_ne_zero.mpr (nz i))
  have val := congrArg (eval t) decomposition
  rw [eval_add, eval_mul, qform, eval_add, eval_X, eval_C] at val
  have reval := congrArg (eval t) rem
  simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X, same] at reval
  change R.eval t = ∑ i, (F.eval (b i) / omitFactor b i (b i)) * omitFactor b i t at reval
  rw [← val, add_div, mul_div_cancel_left₀ _ hne, add_comm, reval, div_eq_mul_inv, sum_mul]; congr 1
  apply sum_congr rfl; intro i _; rw [extract b i]; field_simp [sub_ne_zero.mpr (nz i),
    show omitFactor b i t ≠ 0 from fun z ↦ hne (by rw [extract b i, z, mul_zero])]; rfl

private lemma strict_mesh {n : ℕ} (a : Fin (n + 1) → ℝ) (mono : StrictMono a)
    (sep : ∀ i : Fin n, a i.castSucc + 1 < a i.succ) (x : ℝ) :
    4 * ((n + 1 : ℕ) : ℝ) * (poly a).eval x *
      ((poly a).eval (x + 1) - 2 * (poly a).eval x + (poly a).eval (x - 1)) ≤
      (((n + 1 : ℕ) : ℝ) - 1) * ((poly a).eval (x + 1) - (poly a).eval (x - 1)) ^ 2 := by
  classical
  obtain ⟨b, br, eq⟩ := locate a mono sep
  have bm : StrictMono b := by
    intro i j lt; have ord : i.succ ≤ j.castSucc := lt
    linarith [(br i).2, mono.monotone ord, (br j).1]
  let F := poly a; let H := poly b; let d : ℝ := n + 1
  have dp : 0 < d := by dsimp [d]; positivity
  have step (t : ℝ) : F.eval (t + 1) - F.eval t = d * H.eval t := by
    have e := congrArg (eval t) eq; simpa only [dev, eval_mul, eval_C, Nat.cast_succ] using e
  let P := F.eval x; let A := H.eval x; let B := H.eval (x - 1)
  have left : F.eval (x - 1) = P - d * B := by
    have e := step (x - 1); rw [sub_add_cancel] at e; dsimp [P, B]; linarith
  have right : F.eval (x + 1) = P + d * A := by dsimp [P, A]; linarith [step x]
  have key : 4 * P * (A - B) ≤ (d - 1) * (A + B) ^ 2 := by
    -- A pole in the closed step interval makes the right-hand second-difference term nonpositive.
    by_cases hit : ∃ i, b i ∈ Set.Icc (x - 1) x
    · obtain ⟨i, le, ge⟩ := hit
      have hx : x ∈ Set.Ioo (a i.castSucc) (a i.succ) :=
        ⟨(br i).1.trans_le ge, by linarith [(br i).2]⟩
      have hi := signs a b mono br eq i hx (y := x) (by linarith [hx.1]) hx.2.le
      have lo := signs a b mono br eq i hx (y := x - 1) (by linarith [hx.1]) (by linarith [hx.2])
      have eA : A = (x - b i) * omitFactor b i x := extract b i x
      have eB : B = (x - 1 - b i) * omitFactor b i (x - 1) := extract b i (x - 1)
      change P * _ < 0 at hi lo
      have neg := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ge) hi.le
      have pos := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr le) lo.le
      have pa : P * A ≤ 0 := by rw [eA]; nlinarith only [neg]
      have pb : 0 ≤ P * B := by rw [eB]; nlinarith only [pos]
      exact (show 4 * P * (A - B) ≤ 0 by linarith only [pa, pb]).trans
        (mul_nonneg (by dsimp [d]; simp) (sq_nonneg _))
    · have denom (i) : 0 < (x - b i) * (x - 1 - b i) := by
        have outside : ¬ (x - 1 ≤ b i ∧ b i ≤ x) := fun h ↦ hit ⟨i, h⟩
        by_cases h : b i < x - 1
        · exact mul_pos (by linarith) (by linarith)
        · have h' : x < b i := lt_of_not_ge (fun le ↦ outside ⟨le_of_not_gt h, le⟩)
          exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      let γ (i : Fin n) := F.eval (b i) / omitFactor b i (b i)
      have res (i) : γ i < 0 := by
        have hi := signs a b mono br eq i (x := b i) (y := b i)
          ⟨(br i).1, by linarith [(br i).2]⟩ (by linarith [(br i).1]) (by linarith [(br i).2])
        exact div_neg_iff.mpr (mul_neg_iff.mp hi)
      have terms (i : Fin n) : γ i / (x - 1 - b i) ≤ γ i / (x - b i) := by
        have nz := ne_of_gt (denom i)
        have h : γ i / (x - b i) - γ i / (x - 1 - b i) = -γ i / ((x - b i) * (x - 1 - b i)) := by
          field_simp [left_ne_zero_of_mul nz, right_ne_zero_of_mul nz]; ring
        exact sub_nonneg.mp (h ▸ div_nonneg (neg_nonneg.mpr (res i).le) (denom i).le)
      obtain ⟨c, frac⟩ := fraction_expansion a b bm
      have hx := frac x (fun i h ↦ (left_ne_zero_of_mul (denom i).ne') (sub_eq_zero.mpr h))
      have hy := frac (x - 1) (fun i h ↦ (right_ne_zero_of_mul (denom i).ne') (sub_eq_zero.mpr h))
      change P / A = x + c+∑ i, γ i / (x - b i) at hx
      change F.eval (x - 1) / B = x - 1 + c+∑ i, γ i / (x - 1 - b i) at hy
      have h : 1 ≤ P / A - F.eval (x - 1) / B := by
        linarith [sum_le_sum (s := univ) fun i _ ↦ terms i]
      have ab : 0 < A * B := by
        dsimp [A, B, H]; rw [ev, ev, ← prod_mul_distrib]; exact prod_pos fun i _ ↦ denom i
      have diff : P / A - F.eval (x - 1) / B = (P * B - F.eval (x - 1) * A) / (A * B) := by
        field_simp [left_ne_zero_of_mul ab.ne', right_ne_zero_of_mul ab.ne']
      rw [diff, le_div_iff₀ ab, one_mul, left] at h
      nlinarith only [h, mul_nonneg (show 0 ≤ d - 1 by dsimp [d]; simp) (sq_nonneg (A - B))]
  change 4 * ((n + 1 : ℕ) : ℝ) * P * (F.eval (x + 1) - 2 * P + F.eval (x - 1)) ≤
    (((n + 1 : ℕ) : ℝ) - 1) * (F.eval (x + 1) - F.eval (x - 1)) ^ 2
  rw [left, right, Nat.cast_succ]
  change 4 * d * P * (P + d * A - 2 * P + (P - d * B)) ≤
    (d - 1) * (P + d * A - (P - d * B)) ^ 2
  nlinarith only [mul_le_mul_of_nonneg_left key (sq_nonneg d)]

private lemma weak_mesh {n : ℕ} (a : Fin (n + 1) → ℝ) (mono : StrictMono a)
    (sep : ∀ i : Fin n, a i.castSucc + 1 ≤ a i.succ) (x : ℝ) :
    4 * ((n + 1 : ℕ) : ℝ) * (poly a).eval x *
      ((poly a).eval (x + 1) - 2 * (poly a).eval x + (poly a).eval (x - 1)) ≤
      (((n + 1 : ℕ) : ℝ) - 1) * ((poly a).eval (x + 1) - (poly a).eval (x - 1)) ^ 2 := by
  let v (t y : ℝ) := ∏ i, (y - t * a i)
  have cont (y : ℝ) : Continuous (fun t ↦ v t y) := by dsimp [v]; fun_prop
  let d : ℝ := n + 1
  have closed : IsClosed {t | 4 * d * v t x * (v t (x + 1) - 2 * v t x + v t (x - 1)) ≤
      (d - 1) * (v t (x + 1) - v t (x - 1)) ^ 2} := by
    apply isClosed_le <;> fun_prop (disch := exact cont _)
  have on : Set.Ioi (1 : ℝ) ⊆ {t | 4 * d * v t x * (v t (x + 1) - 2 * v t x + v t (x - 1)) ≤
      (d - 1) * (v t (x + 1) - v t (x - 1)) ^ 2} := by
    intro t ht; change 1 < t at ht
    have ord : StrictMono (fun i ↦ t * a i) := fun i j ij ↦
       mul_lt_mul_of_pos_left (mono ij) (by linarith)
    have s (i : Fin n) : t * a i.castSucc + 1 < t * a i.succ := by
      have e := mul_le_mul_of_nonneg_left (sep i) (show 0 ≤ t by linarith); linarith
    have h := strict_mesh _ ord s x
    simpa only [Set.mem_ofPred_eq, d, v, ev, Nat.cast_succ] using h
  have atOne := closed.closure_subset_iff.mpr on (show (1 : ℝ) ∈ closure (Set.Ioi 1) by simp)
  simpa [ev, v, d] using atOne
end DiscreteLaguerre

open DiscreteLaguerre in
/-- **Krasikov's discrete Laguerre inequality.** If $p$ has degree $n\ge2$ and its roots are
real, simple and at least one unit apart, then for every real $x$,
$4np(x)(p(x+1)-2p(x)+p(x-1))\le(n-1)(p(x+1)-p(x-1))^2$.

Source: G. Csordas and M. Chasse, *Discrete analogues of the Laguerre inequalities and a conjecture
of I. Krasikov*, [arXiv:1005.5186v2](https://arxiv.org/pdf/1005.5186v2), §1, Conjecture 1.4,
(1), p. 2 (attributed to I. Krasikov [8]), and §2, Theorem 2.17, (11), pp. 7–8. -/
theorem krasikov_discrete_laguerre (p : ℝ[X]) (hd : 2 ≤ p.natDegree) (sp : p.Splits)
    (nd : p.roots.Nodup) (sep : ∀ a ∈ p.roots, ∀ b ∈ p.roots, a < b → 1 ≤ b - a) (x : ℝ) :
    4 * (p.natDegree : ℝ) * p.eval x * (p.eval (x + 1) - 2 * p.eval x + p.eval (x - 1)) ≤
      ((p.natDegree : ℝ) - 1) * (p.eval (x + 1) - p.eval (x - 1)) ^ 2 := by
  classical
  let n := p.natDegree - 1
  have dn : p.natDegree = n + 1 := by dsimp [n]; omega
  have card : p.roots.toFinset.card = n + 1 := by
    rw [Multiset.toFinset_card_of_nodup nd, ← sp.natDegree_eq_card_roots, dn]
  let a := p.roots.toFinset.orderEmbOfFin card
  have old (i) : a i ∈ p.roots := Multiset.mem_toFinset.mp (orderEmbOfFin_mem _ _ _)
  have fact : p = C p.leadingCoeff * poly a := by
    have h := congrArg Finset.val (map_orderEmbOfFin_univ _ card)
    rw [map_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr nd] at h
    conv_lhs => rw [sp.eq_prod_roots]
    rw [← h, Multiset.map_map]; rfl
  have s (i : Fin n) : a i.castSucc + 1 ≤ a i.succ := by
    have e := sep _ (old i.castSucc) _ (old i.succ) (a.strictMono Fin.castSucc_lt_succ); linarith
  have h := weak_mesh a a.strictMono s x
  have val (y : ℝ) : p.eval y = p.leadingCoeff * (poly a).eval y := by nth_rw 1 [fact]; simp
  simp only [val, dn]; nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg p.leadingCoeff)]

end Polynomial
