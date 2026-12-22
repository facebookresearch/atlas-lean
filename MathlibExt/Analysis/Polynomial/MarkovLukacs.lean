/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Markov–Lukács single-square representations on the unit interval centered at zero -/

public noncomputable section
namespace Polynomial
open Set Real
namespace MarkovLukacs
private abbrev U : ℝ[X] := 1 + X
private abbrev V : ℝ[X] := 1 - X
private abbrev W : ℝ[X] := U * V

-- A shift of one distinguishes the zero second square in the even constant case.
private def Fits (p : ℝ[X]) (i n : ℕ) := p = 0 ∨ p.natDegree + i ≤ n
private lemma fits_zero {p : ℝ[X]} {n : ℕ} : Fits p 0 n ↔ p.natDegree ≤ n := by
  constructor
  · rintro (rfl | h)
    · simp
    · simpa using h
  · exact fun h ↦ Or.inr (by omega)
private lemma fits_add {a b : ℝ[X]} {i n : ℕ} (ha : Fits a i n) (hb : Fits b i n) :
    Fits (a + b) i n := by
  rcases ha with rfl | ha; · simpa using hb
  rcases hb with rfl | hb; · rw [add_zero]; exact Or.inr ha
  right; have := natDegree_add_le a b; omega
private lemma fits_sub {a b : ℝ[X]} {i n : ℕ} (ha : Fits a i n) (hb : Fits b i n) :
    Fits (a - b) i n := by
  rw [sub_eq_add_neg]; apply fits_add ha; simpa [Fits] using hb
private lemma fits_mul {a b : ℝ[X]} {i j m n : ℕ} (ha : Fits a i m) (hb : Fits b j n) :
    Fits (a * b) (i + j) (m + n) := by
  rcases ha with rfl | ha; · exact Or.inl (zero_mul _)
  rcases hb with rfl | hb; · exact Or.inl (mul_zero _)
  right; have := natDegree_mul_le (p := a) (q := b); omega
private lemma weight {a b : ℝ[X]} {i j n : ℕ} (h : Fits b (i + j) n) (deg : a.natDegree ≤ j) :
    Fits (a * b) i n := by
  rcases h with rfl | h; · exact Or.inl (mul_zero _)
  right; have := natDegree_mul_le (p := a) (q := b); omega
private lemma du : U.natDegree ≤ 1 := (natDegree_add_le ..).trans (by simp)
private lemma dv : V.natDegree ≤ 1 := (natDegree_sub_le ..).trans (by simp)
private lemma dw : W.natDegree ≤ 2 := natDegree_mul_le.trans (Nat.add_le_add du dv)

private def E (n : ℕ) (p : ℝ[X]) :=
  ∃ a b : ℝ[X], Fits a 0 n ∧ Fits b 1 n ∧ p = a ^ 2 + W * b ^ 2
private def O (n : ℕ) (p : ℝ[X]) :=
  ∃ a b : ℝ[X], Fits a 0 n ∧ Fits b 0 n ∧ p = U * a ^ 2 + V * b ^ 2
private def Rep (d : ℕ) := if d % 2 = 0 then E (d / 2) else O (d / 2)
private lemma even_rep (n : ℕ) : Rep (2 * n) = E n := by simp [Rep]
private lemma odd_rep (n : ℕ) : Rep (2 * n + 1) = O n := by
  rw [Rep, ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]

private lemma even_even {m n : ℕ} {p q : ℝ[X]} (hp : E m p) (hq : E n q) : E (m + n) (p * q) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hp; obtain ⟨c, d, hc, hd, rfl⟩ := hq
  refine ⟨a * c + W * (b * d), a * d - b * c,
    fits_add (fits_mul ha hc) (weight (i := 0) (j := 2) (fits_mul (i := 1) (j := 1) hb hd) dw),
    fits_sub (fits_mul ha hd) (fits_mul hb hc), ?_⟩; ring
private lemma even_odd {m n : ℕ} {p q : ℝ[X]} (hp : E m p) (hq : O n q) : O (m + n) (p * q) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hp; obtain ⟨c, d, hc, hd, rfl⟩ := hq
  refine ⟨a * c + V * (b * d), a * d - U * (b * c),
    fits_add (fits_mul ha hc) (weight (i := 0) (j := 1) (fits_mul (i := 1) (j := 0) hb hd) dv),
    fits_sub (fits_mul ha hd) (weight (i := 0) (j := 1) (fits_mul (i := 1) (j := 0) hb hc) du), ?_⟩
  dsimp [W]; ring
private lemma odd_odd {m n : ℕ} {p q : ℝ[X]} (hp : O m p) (hq : O n q) : E (m + n + 1) (p * q) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hp; obtain ⟨c, d, hc, hd, rfl⟩ := hq
  have up {f : ℝ[X]} (h : Fits f 0 (m + n)) : Fits f 1 (m + n + 1) := h.imp id (fun x ↦ by omega)
  refine ⟨U * (a * c) + V * (b * d), a * d - b * c, fits_add (weight (up (fits_mul ha hc)) du)
    (weight (up (fits_mul hb hd)) dv), up (fits_sub (fits_mul ha hd) (fits_mul hb hc)), ?_⟩
  dsimp [W]; ring
private lemma prod_rep {m n : ℕ} {p q : ℝ[X]} (hp : Rep m p) (hq : Rep n q) :
    Rep (m + n) (p * q) := by
  obtain ⟨i, rfl | rfl⟩ : ∃ i, m = 2 * i ∨ m = 2 * i + 1 := ⟨m / 2, by omega⟩
  all_goals obtain ⟨j, rfl | rfl⟩ : ∃ j, n = 2 * j ∨ n = 2 * j + 1 := ⟨n / 2, by omega⟩
  · rw [show 2 * i + 2 * j = 2 * (i + j) by omega, even_rep]
    exact even_even (even_rep i ▸ hp) (even_rep j ▸ hq)
  · rw [show 2 * i + (2 * j + 1) = 2 * (i + j) + 1 by omega, odd_rep]
    exact even_odd (even_rep i ▸ hp) (odd_rep j ▸ hq)
  · rw [show 2 * i + 1 + 2 * j = 2 * (j + i) + 1 by omega, odd_rep, mul_comm p q]
    exact even_odd (even_rep j ▸ hq) (odd_rep i ▸ hp)
  · rw [show 2 * i + 1 + (2 * j + 1) = 2 * (i + j + 1) by omega, even_rep]
    exact odd_odd (odd_rep i ▸ hp) (odd_rep j ▸ hq)

private def Positive (p : ℝ[X]) := ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ p.eval x

private lemma linear (a b : ℝ) (lo : 0 ≤ b - a) (hi : 0 ≤ b + a) : O 0 (C a * X + C b) := by
  let A := √((b + a) / 2); let B := √((b - a) / 2)
  refine ⟨C A, C B, fits_zero.mpr (by simp), fits_zero.mpr (by simp), ?_⟩
  apply Polynomial.funext; intro x
  simp only [U, V, eval_C, eval_add, eval_mul, eval_pow, eval_one, eval_sub, eval_X]; dsimp [A, B]
  rw [sq_sqrt (by linarith), sq_sqrt (by linarith)]; ring

private lemma quadratic (h b : ℝ) : E 1 ((X - C h) ^ 2 + C (b ^ 2)) := by
  let l := √((1 + h) ^ 2 + b ^ 2); let r := √((1 - h) ^ 2 + b ^ 2)
  let s := (l + r) / 2; let t := (r - l) / 2
  have el : l ^ 2 = (1 + h) ^ 2 + b ^ 2 := sq_sqrt (by positivity)
  have er : r ^ 2 = (1 - h) ^ 2 + b ^ 2 := sq_sqrt (by positivity)
  have l0 : 0 ≤ l := sqrt_nonneg _; have r0 : 0 ≤ r := sqrt_nonneg _
  have sl : 1 ≤ s := by
    have hl : 1 + h ≤ l := by nlinarith [sq_nonneg b]
    have hr : 1 - h ≤ r := by nlinarith [sq_nonneg b]
    dsimp [s]; linarith
  have e1 : 2 * s * t = -2 * h := by dsimp [s, t]; nlinarith
  have e2 : s ^ 2 + t ^ 2 = 1 + h ^ 2 + b ^ 2 := by dsimp [s, t]; nlinarith
  refine ⟨C s * X + C t, C (√(s ^ 2 - 1)), ?_, Or.inr (by simp), ?_⟩
  · apply fits_zero.mpr; rw [natDegree_add_C]; exact (natDegree_C_mul_le ..).trans natDegree_X_le
  apply Polynomial.funext; intro x
  simp only [W, U, V, eval_sub, eval_X, eval_one, eval_mul, eval_add, eval_pow, eval_C]
  rw [sq_sqrt (by nlinarith)]
  nlinarith [congrArg (fun y : ℝ ↦ y * x) e1]

-- It suffices to divide at interior points other than the root; continuity restores all endpoints.
private lemma divide_pos {p f q : ℝ[X]} (h : Positive p) (eq : p = f * q) (r : ℝ)
    (pos : ∀ t ∈ Ioo (-1 : ℝ) 1, t ≠ r → 0 < f.eval t) : Positive q := by
  have closed : IsClosed {x | 0 ≤ q.eval x} := isClosed_le continuous_const q.continuous
  have cut : Ioo (-1 : ℝ) 1 ∩ {r}ᶜ ⊆ {x | 0 ≤ q.eval x} := by
    intro x hx; have a := h x ⟨hx.1.1.le, hx.1.2.le⟩; rw [eq, eval_mul] at a
    exact (mul_nonneg_iff_of_pos_left (pos x hx.1 hx.2)).mp a
  have inner := (dense_compl_singleton r).open_subset_closure_inter
    (isOpen_Ioo : IsOpen (Ioo (-1 : ℝ) 1))
  intro x hx; apply closed.closure_subset_iff.mpr (inner.trans (closed.closure_subset_iff.mpr cut))
  rwa [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]

private lemma peel (p : ℝ[X]) (hd : 0 < p.natDegree) (pos : Positive p) :
    ∃ f q : ℝ[X], p = f * q ∧ 0 < f.natDegree ∧ Rep f.natDegree f ∧ Positive q := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p
    (show p.degree ≠ 0 from (natDegree_pos_iff_degree_pos.mp hd).ne')
  by_cases real : z.im = 0
  · let r := z.re
    have ez : (r : ℂ) = z := Complex.ext rfl (by simp [real])
    have root : p.eval r = 0 := by
      apply isRoot_of_aeval_algebraMap_eq_zero (S := ℂ)
      change aeval (r : ℂ) p = 0; rwa [ez]
    obtain ⟨q, eq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot r from root)
    by_cases left : r ≤ -1
    · have cert := linear 1 (-r) (by linarith) (by linarith)
      refine ⟨X - C r, q, eq, by simp, ?_, divide_pos pos eq r ?_⟩
      · rw [natDegree_X_sub_C]; change O 0 _; simpa [sub_eq_add_neg] using cert
      · intro t ht _; simp; linarith [ht.1]
    by_cases right : 1 ≤ r
    · have e : p = (C r - X) * (-q) := by rw [eq]; ring
      have cert := linear (-1) r (by linarith) (by linarith)
      have degree : (C r - X : ℝ[X]).natDegree = 1 := by
        rw [← neg_sub X (C r), natDegree_neg, natDegree_X_sub_C]
      refine ⟨C r - X, -q, e, by omega, ?_, divide_pos pos e r ?_⟩
      · rw [degree]; change O 0 _; simpa [sub_eq_add_neg, add_comm] using cert
      · intro t ht _; simp; linarith [ht.2]
    have min : IsLocalMin (fun t ↦ p.eval t) r :=
      Filter.Eventually.mono (Ioo_mem_nhds (lt_of_not_ge left) (lt_of_not_ge right))
        (fun t ht ↦ by simpa [root] using pos t ⟨ht.1.le, ht.2.le⟩)
    have der := min.hasDerivAt_eq_zero (p.hasDerivAt r)
    rw [eq, derivative_mul] at der
    have qr : q.IsRoot r := by simpa [IsRoot] using der
    obtain ⟨g, eg⟩ := dvd_iff_isRoot.mpr qr
    have e : p = (X - C r) ^ 2 * g := by rw [eq, eg]; ring
    refine ⟨_, g, e, by simp, ?_, divide_pos pos e r ?_⟩
    · have h : E 1 ((X - C r) ^ 2) := ⟨X - C r, 0, fits_zero.mpr (by simp), Or.inl rfl, by simp⟩
      simpa [Rep] using h
    · intro t _ ht; simpa using sq_pos_of_ne_zero (sub_ne_zero.mpr ht)
  · let h := z.re; let b := z.im; let f : ℝ[X] := (X - C h) ^ 2 + C (b ^ 2)
    have e : X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) = f := by
      apply Polynomial.funext; intro t; simp [f, h, b, Complex.sq_norm, Complex.normSq_apply]; ring
    obtain ⟨q, eq⟩ := e ▸ p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz real
    have degree : f.natDegree = 2 := by
      dsimp only [f]; rw [natDegree_add_C, natDegree_pow, natDegree_X_sub_C]
    refine ⟨f, q, eq, by omega, ?_, divide_pos pos eq 0 ?_⟩
    · rw [degree]; exact quadratic h b
    · intro t _ _; simp [f]; nlinarith [sq_nonneg (t - h), sq_pos_of_ne_zero real]

private lemma cert (d : ℕ) (p : ℝ[X]) (hd : p.natDegree ≤ d) (pos : Positive p) : Rep d p := by
  by_cases zero : p.natDegree = 0
  · have e := eq_C_of_natDegree_eq_zero zero
    let c := p.coeff 0
    have nn : 0 ≤ c := by
      simpa [c, coeff_zero_eq_eval_zero] using pos 0 (by constructor <;> norm_num)
    obtain ⟨n, rfl|rfl⟩ : ∃ n, d = 2 * n ∨ d = 2 * n + 1 := ⟨d / 2, by omega⟩
    · rw [even_rep, e]; refine ⟨C (√c), 0, fits_zero.mpr (by simp), Or.inl rfl, ?_⟩
      simp [← C_pow, sq_sqrt nn, c]
    · rw [odd_rep, e]
      refine ⟨C (√(c / 2)), C (√(c / 2)), fits_zero.mpr (by simp), fits_zero.mpr (by simp), ?_⟩
      apply Polynomial.funext; intro x
      simp only [U, V, eval_C, eval_add, eval_mul, eval_pow, eval_one, eval_sub, eval_X,
        sq_sqrt (by linarith : 0 ≤ c / 2)]; dsimp [c]; ring
  obtain ⟨f, q, e, fp, fr, qp⟩ := peel p (Nat.pos_of_ne_zero zero) pos
  have ne : f * q ≠ 0 := e ▸ ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero zero)
  have deg := natDegree_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne)
  rw [e, deg] at hd
  have qr := cert (d - f.natDegree) q (by omega) qp
  have eq := prod_rep fr qr; rwa [Nat.add_sub_of_le (by omega : f.natDegree ≤ d), ← e] at eq
termination_by d

end MarkovLukacs
open MarkovLukacs in
/-- **Markov–Lukács representation with an even degree bound.** A real polynomial $p$ of degree
at most $2n$ is nonnegative on $[-1,1]$ if and only if $p=A^2+(1-X^2)B^2$, where $A$ has
degree at most $n$ and $B$ is zero or has degree less than $n$. In particular $B=0$ for $n=0$.

Source: K. Schmüdgen, *Ten Lectures on the Moment Problem*,
[arXiv:2008.12698v1](https://arxiv.org/pdf/2008.12698v1), §1.2, Proposition 1.11, p. 14
(Markov–Lukács), specialized to $[-1,1]$, with the interval weight as in Proposition 1.10(iii),
p. 13, and Theorem 3.1(ii), p. 24. -/
theorem markov_lukacs_even (p : ℝ[X]) (n : ℕ) (hd : p.natDegree ≤ 2 * n) :
    (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ p.eval x) ↔ ∃ A B : ℝ[X],
      A.natDegree ≤ n ∧ (B = 0 ∨ B.natDegree < n) ∧ p = A ^ 2 + (1 - X ^ 2) * B ^ 2 := by
  constructor
  · intro h; have rep := cert _ p hd h; rw [even_rep] at rep
    obtain ⟨a, b, ha, hb, e⟩ := rep
    exact ⟨a, b, fits_zero.mp ha, hb.imp id (fun h ↦ by omega), by rw [e]; dsimp [W, U, V]; ring⟩
  · rintro ⟨a, b, _, _, rfl⟩ x hx
    simp only [eval_add, eval_pow, eval_mul, eval_sub, eval_one, eval_X]
    have w : 0 ≤ (1 + x) * (1 - x) :=
      mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))

open MarkovLukacs in
/-- **Markov–Lukács representation with an odd degree bound.** A real polynomial $p$ of degree
at most $2n+1$ is nonnegative on $[-1,1]$ if and only if $p=(1+X)A^2+(1-X)B^2$ for real
polynomials $A,B$ both of degree at most $n$.

Source: K. Schmüdgen, *Ten Lectures on the Moment Problem*,
[arXiv:2008.12698v1](https://arxiv.org/pdf/2008.12698v1), §1.2, Proposition 1.11, p. 14
(Markov–Lukács), specialized to $[-1,1]$, with the weights $1+x$ and $1-x$ as in
Theorem 3.2(ii), p. 24. -/
theorem markov_lukacs_odd (p : ℝ[X]) (n : ℕ) (hd : p.natDegree ≤ 2 * n + 1) :
    (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ p.eval x) ↔ ∃ A B : ℝ[X],
      A.natDegree ≤ n ∧ B.natDegree ≤ n ∧ p = (1 + X) * A ^ 2 + (1 - X) * B ^ 2 := by
  constructor
  · intro h; have rep := cert _ p hd h; rw [odd_rep] at rep
    obtain ⟨a, b, ha, hb, e⟩ := rep; exact ⟨a, b, fits_zero.mp ha, fits_zero.mp hb, e⟩
  · rintro ⟨a, b, _, _, rfl⟩ x hx
    simp only [eval_add, eval_pow, eval_mul, eval_sub, eval_one, eval_X]
    exact add_nonneg (mul_nonneg (by linarith [hx.1]) (sq_nonneg _))
      (mul_nonneg (by linarith [hx.2]) (sq_nonneg _))

end Polynomial
