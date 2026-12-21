/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Set

private lemma compareTails {X : Type*} [Fintype X] (p q : X → ℝ)
    (pn : (∑ x, p x) = 1) (qn : (∑ x, q x) = 1) (r : X → ℝ) (rp : ∀ x, 0 < r x)
    (tails : ∀ t : ℝ, 0 ≤ t → (∑ x, if t < r x then p x else 0) ≤
      ∑ x, if t < r x then q x else 0) (f : ℝ → ℝ) (inc : MonotoneOn f (Ioi 0)) :
    (∑ x, p x * f (r x)) ≤ ∑ x, q x * f (r x) := by
  classical
  have claim (S : Finset ℝ) (positive : ∀ z ∈ S, 0 < z) (r : X → ℝ) (mem : ∀ x, r x ∈ S)
      (ord : ∀ t : ℝ, 0 ≤ t → (∑ x, if t < r x then p x else 0) ≤
        ∑ x, if t < r x then q x else 0) : (∑ x, p x*f (r x)) ≤ ∑ x,q x*f (r x) := by
    induction S using Finset.induction_on_max generalizing r with
    | empty =>
      have ex x : p x=0 := (Finset.notMem_empty _ (mem x)).elim
      simp [ex] at pn
    | insert a S largest ih =>
      rcases S.eq_empty_or_nonempty with rfl|hs
      · have eq x : r x=a := by simpa using mem x
        simp_rw [eq,← sum_mul,pn,qn]; rfl
      let m := S.max' hs
      have hm : m ∈ S := S.max'_mem hs
      have small z (hz : z ∈ S) : z≤m := S.le_max' z hz
      have ma := largest m hm
      let g := fun x => min (r x) m
      have cases' x : r x=a ∨ r x ∈ S := mem_insert.mp (mem x)
      have gm x : g x ∈ S := by
        rcases cases' x with e|e
        · simpa [g,e,min_eq_right ma.le] using hm
        · simpa [g,min_eq_left (small _ e)] using e
      have gom t (ht : 0≤t) : (∑ x, if t<g x then p x else 0) ≤
          ∑ x, if t<g x then q x else 0 := by
        by_cases lt : t<m
        · simpa only [g,lt_min_iff,lt,and_true] using ord t ht
        · simp [g,lt_min_iff,lt]
      have h := ih (fun z hz => positive z (mem_insert_of_mem hz)) g gm gom
      have z x : f (r x)= f (g x)+(if m<r x then f a-f m else 0) := by
        rcases cases' x with e|e
        · simp [g,e,min_eq_right ma.le,ma]
        · simp [g,min_eq_left (small _ e),not_lt_of_ge (small _ e)]
      have posm := positive _ (mem_insert_of_mem hm)
      have grow := inc posm (positive _ (mem_insert_self _ _)) ma.le
      have corr (u : X → ℝ) : (∑ x,u x*(if m<r x then f a-f m else 0)) =
          (∑ x,if m<r x then u x else 0)*(f a-f m) := by
        rw [sum_mul]; apply sum_congr rfl; intro x _; split <;> simp_all
      simp_rw [z,mul_add,sum_add_distrib,corr]
      exact add_le_add h (mul_le_mul_of_nonneg_right (ord m posm.le) (sub_nonneg.mpr grow))
  exact claim (univ.image r) (by rintro z hz; obtain ⟨x,_,rfl⟩ := mem_image.mp hz; exact rp x)
    r (fun x => mem_image_of_mem r (mem_univ x)) tails

/-- **A least-favorable likelihood ratio minimizes every convex divergence.**
Let $p_0,p_1$ be positive reference laws and $q_0,q_1$ positive competing laws on the same
finite alphabet. Write $r=p_1/p_0$. For every nonnegative threshold, the upper tail of $r$
under $q_0$ is at most that under $p_0$, and the upper tail under $p_1$ is at most that
under $q_1$. Then every real convex generator
$f$ on the positive half-line with $f(1)=0$ satisfies
$0\le D_f(p_1\Vert p_0)\le D_f(q_1\Vert q_0)$, where $D_f(v\Vert u)=\sum_i u_i f(v_i/u_i)$.
The generator need not be differentiable. The same reference pair therefore works for all
such generators and every competitor obeying the two order conditions.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.31, (III.14), p. 338, asks for simultaneous
minimization of f-divergences under tail dominance of the reference likelihood ratio. The
finite positive-law comparison for all convex generators, using strict upper tails and
one-sided supporting slopes, is proved here. The nonnegativity
$0\le D_f(p_1\Vert p_0)$ is Theorem 7.5(a), p. 120, of the same book (not read; unverified).
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem robust_likelihood_divergences {X : Type*} [Fintype X] (p₀ p₁ q₀ q₁ : X → ℝ)
    (pos : ∀ i, 0 < p₀ i ∧ 0 < p₁ i ∧ 0 < q₀ i ∧ 0 < q₁ i)
    (norm : (∑ i, p₀ i) = 1 ∧ (∑ i, p₁ i) = 1 ∧ (∑ i, q₀ i) = 1 ∧ (∑ i, q₁ i) = 1) :
    let r := fun i => p₁ i / p₀ i
    let tail := fun (p : X → ℝ) t => ∑ i, if t < r i then p i else 0
    (∀ t : ℝ, 0 ≤ t → tail q₀ t ≤ tail p₀ t) →
      (∀ t : ℝ, 0 ≤ t → tail p₁ t ≤ tail q₁ t) →
      ∀ f : ℝ → ℝ, ConvexOn ℝ (Ioi 0) f → f 1 = 0 →
        0 ≤ (∑ i, p₀ i * f (r i)) ∧
          (∑ i, p₀ i * f (r i)) ≤ ∑ i, q₀ i * f (q₁ i / q₀ i) := by
  intro r tail h₀ h₁ f cv f1
  let d := fun x : ℝ => derivWithin f (Ioi x) x
  have supporting x y (hx : 0<x) (hy : 0<y) : f x+d x*(y-x) ≤ f y := by
    have xi : x ∈ interior (Ioi (0:ℝ)) := by rwa [isOpen_Ioi.interior_eq]
    rcases lt_trichotomy x y with h|h|h
    · have e := cv.rightDeriv_le_slope_of_mem_interior xi hy h
      rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at e; dsimp only [d]; linarith
    · subst y; simp
    · have e := (cv.slope_le_leftDeriv_of_mem_interior hy xi h).trans
        (cv.leftDeriv_le_rightDeriv_of_mem_interior xi)
      rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at e; dsimp only [d]; linarith
  have mono : MonotoneOn d (Ioi 0) := by
    intro x hx y hy le; rcases le.eq_or_lt with rfl|lt
    · rfl
    · have h := supporting x y hx hy; have h' := supporting y x hy hx
      by_contra! n; nlinarith [mul_pos (sub_pos.mpr n) (sub_pos.mpr lt)]
  let b := fun x => x*d x-f x
  have monob : MonotoneOn b (Ioi 0) := by
    intro x hx y hy h; dsimp only [b]; nlinarith [supporting y x hy hx,
      mul_nonneg (le_of_lt hx) (sub_nonneg.mpr (mono hx hy h))]
  have rp i : 0<r i := div_pos (pos i).2.1 (pos i).1
  have z i : p₀ i*r i=p₁ i := by dsimp [r]; field_simp [(pos i).1.ne']
  have mean : (∑ i,p₀ i*r i)=1 := by simp_rw [z,norm.2.1]
  have j := cv.map_sum_le (t := univ) (w := p₀) (p := r) (fun i _ => (pos i).1.le) norm.1
    (fun i _ => rp i)
  refine ⟨by simpa only [smul_eq_mul,mean,f1] using j,?_⟩
  have orig i : p₀ i*f (r i)=p₁ i*d (r i)-p₀ i*b (r i) := by dsimp [b]; rw [← z i]; ring
  have alt i : q₁ i*d (r i)-q₀ i*b (r i) ≤ q₀ i*f (q₁ i/q₀ i) := by
    have hh := mul_le_mul_of_nonneg_left (supporting (r i) (q₁ i/q₀ i) (rp i)
      (div_pos (pos i).2.2.2 (pos i).2.2.1)) (pos i).2.2.1.le
    have rep : q₀ i*(f (r i)+d (r i)*(q₁ i/q₀ i-r i)) = q₁ i*d (r i)-q₀ i*b (r i) := by
      dsimp only [b]; field_simp [(pos i).2.2.1.ne']; ring
    rwa [rep] at hh
  have e := sum_le_sum (s := univ) fun i _ => alt i
  simp_rw [orig,sum_sub_distrib]; rw [sum_sub_distrib] at e
  have first := compareTails p₁ q₁ norm.2.1 norm.2.2.2 r rp h₁ d mono
  have second := compareTails q₀ p₀ norm.2.2.1 norm.1 r rp h₀ b monob
  linarith

end InformationTheory
