/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import MathlibExt.Combinatorics.WeightedProjectiveSimplexEhrhart
import all MathlibExt.Combinatorics.WeightedProjectiveSimplexReflexive
import MathlibExt.Combinatorics.Sequences.SymmetricUnimodalProducts
import MathlibExt.Combinatorics.WeightedProjectiveSimplexIDPWeightedSimplexHStarFormula
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Positivity.Finset

/-!
# Affine free sums of weighted simplices at the negative weight vertex

For weights $q = (q_1, \dots, q_n)$ and $p = (p_1, \dots, p_m)$, let $v_0 = -\sum_j p_j e_j$ be
the negative weight vertex of $\Delta_{(1,p)}$. The affine free sum
$\Delta_{(1,q)} \ast_{v_0} \Delta_{(1,p)} \subseteq \mathbb{R}^n \times \mathbb{R}^m$ is the convex
hull of $(\Delta_{(1,q)} \times \{0\}) \cup (\{0\} \times (\Delta_{(1,p)} - v_0))$, the simplex
with vertices $(e_i, 0)$, $(-q, 0)$ and $(0, e_j + p)$. This file defines affine free sums, the
negative weight vertex and $h^*$-unimodality, and proves that the affine free sum of two
reflexive, IDP and $h^*$-unimodal weighted simplices at the negative weight vertex is reflexive,
IDP and $h^*$-unimodal.

Write $N_q = 1 + \sum_i q_i$ and $N_p = 1 + \sum_j p_j$. A point $(a, b)$ lies in the $t$-th
dilate of the free sum exactly when $N_p b_j \ge p_j \sum_k b_k$ for every $j$,
$N_p (t - \sum_l a_l) \ge \sum_k b_k$, and
$N_p N_q a_i + q_i (N_p (t - \sum_l a_l) - \sum_k b_k) \ge 0$ for every $i$; up to positive
factors, these are its barycentric coordinates. A reflexive weighted simplex has positive weights,
each dividing one plus their sum, so every $q_i$ divides $N_q$ and every $p_j$ divides $N_p$.
Then:

* the free sum is reflexive with centre $(0, p)$: at a lattice point the three kinds of
  functionals above are multiples of $p_j$, of $1$ and of $q_i$, so they are positive exactly
  when those of $(a, b - p)$ at height $t - 1$ are nonnegative;
* it is IDP: for $k = \lceil \sum_j b_j / N_p \rceil$, a lattice point $(a, b)$ of the $t$-th
  dilate splits into the lattice point $a$ of $(t - k)\Delta_{(1,q)}$ and the lattice point
  $b - k p$ of $k \Delta_{(1,p)}$, which the IDP of the two simplices decomposes; this step uses
  the reflexivity of $\Delta_{(1,q)}$ only;
* the shear $(a, b) \mapsto (a, b + (\sum_i a_i - t) p)$ maps the lattice points of the $t$-th
  dilate of the free sum bijectively onto those of $t \Delta_{(1,r)}$ for $r = (q, N_q p)$, and,
  as every $q_i$ divides $N_q$, the explicit $h^*$-formula of $r$ is the product of those of $q$
  and $p$. Both factors are symmetric, so the product of the two unimodal $h^*$-polynomials is
  unimodal, by Stanley's lemma on products of symmetric unimodal polynomials.

The cited proof gets reflexivity from Hibi's symmetry criterion and the product formula for the
$h^*$-polynomial of a free sum. Here reflexivity is read off the facets, and the product formula
is derived for these simplices from the shear and the explicit $h^*$-formula.

## Main results

* `MetaMathlibExt.affineFreeSum_reflexive_idp_hStarUnimodal`: the affine free sum at the negative
  weight vertex of two reflexive, IDP, $h^*$-unimodal weighted simplices is reflexive, IDP and
  $h^*$-unimodal.

## References

* [B. Braun, R. Davis, D. Hanely, M. Lane and L. Solus, *The Integer Decomposition Property and
  Weighted Projective Space Simplices* (Theorem 2, p. 5)][braun2024integer]
* [B. Braun and R. Davis, *Ehrhart series, unimodality, and integrally closed reflexive
  polytopes* (Proposition 2.5 and Theorem 2.6, p. 3; Corollary 2.7, p. 4)][braun2014ehrhart],
  for the proof
-/

namespace MetaMathlibExt

@[expose] public section

/-- **$h^*$-unimodal polytopes.** Let $P \subseteq \mathbb{R}^n$, with coordinates indexed by a
finite set of size $n$, and let $L_P(t)$ be the number of lattice points of the dilate
$tP = \{t y : y \in P\}$ (taken to be $0$ if there are infinitely many). Then $P$ is
$h^*$-unimodal when there is a unimodal polynomial $h \in \mathbb{Z}[z]$ with
$$\Big(\sum_{t \ge 0} L_P(t)\, z^t\Big) (1 - z)^{n+1} = h(z)$$
as formal power series, that is, an $h^*$-polynomial of $P$ that is unimodal.

The identity determines $h$, so this says that the $h^*$-polynomial of $P$ exists and is unimodal;
it is not built from the explicit formula for weighted simplices.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 2. -/
public def IsHStarUnimodal {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) : Prop :=
  ∃ h : Polynomial ℤ, IsHStarPolynomial P h ∧ IsUnimodal h

/-- **Affine free sum.** For sets $P \subseteq \mathbb{R}^n$ and $Q \subseteq \mathbb{R}^m$ and a
point $v \in \mathbb{R}^m$, the affine free sum $P *_v Q \subseteq \mathbb{R}^n \times \mathbb{R}^m$
is the convex hull of $(P \times \{0\}) \cup (\{0\} \times (Q - v))$, where
$Q - v = \{y - v : y \in Q\}$.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 2. -/
public def affineFreeSum {n m : ℕ} (P : Set (Fin n → ℝ)) (Q : Set (Fin m → ℝ))
    (v : Fin m → ℝ) : Set (Sum (Fin n) (Fin m) → ℝ) :=
  convexHull ℝ
    (Set.image (fun p => Sum.elim p (fun _ => 0)) P ∪
      Set.image (fun q => Sum.elim (fun _ => 0) (q - v)) Q)

/-- **Negative weight vertex.** For natural-number weights $q = (q_1, \dots, q_n)$, the negative
weight vertex is the point $v_0 = -\sum_{i=1}^n q_i e_i$ of $\mathbb{R}^n$, whose $i$th coordinate
is $-q_i$; here $e_1, \dots, e_n$ is the standard basis of $\mathbb{R}^n$.

The weighted projective simplex with weights $q$ is the convex hull of $e_1, \dots, e_n$ and $v_0$.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 2. -/
public def negativeWeightVertex {n : ℕ} (q : Fin n → ℕ) : Fin n → ℝ :=
  fun i => -(q i : ℝ)

end

/-! ### Dilates -/

/-- A nonnegative combination of points of a convex set `C` with total weight `t` lies in the
dilate `tC`. -/
private theorem sum_smul_mem_polytopeDilate {ι κ : Type*} [Fintype κ] {C : Set (ι → ℝ)}
    (hC : Convex ℝ C) {y₀ : ι → ℝ} (hy₀ : y₀ ∈ C) (v : κ → ι → ℝ) (hv : ∀ o, v o ∈ C)
    (w : κ → ℝ) (hw : ∀ o, 0 ≤ w o) {t : ℕ} (hsum : ∑ o, w o = t) :
    ∑ o, w o • v o ∈ polytopeDilate t C := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have h0 : ∀ o, w o = 0 := fun o =>
      (Finset.sum_eq_zero_iff_of_nonneg fun o _ => hw o).1 (by simpa using hsum) o
        (Finset.mem_univ o)
    refine ⟨y₀, hy₀, ?_⟩
    funext i
    simp [h0]
  · have htR : (0 : ℝ) < t := by exact_mod_cast ht
    refine ⟨∑ o, (w o / t) • v o,
      hC.sum_mem (fun o _ => div_nonneg (hw o) htR.le) ?_ fun o _ => hv o, ?_⟩
    · rw [← Finset.sum_div, hsum, div_self htR.ne']
    · funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      field_simp

/-! ### Facets of the dilates of the free sum

For `x = (a, b)` write `N_p = 1 + ∑ p_j` and `N_q = 1 + ∑ q_i`. Up to positive factors, the
barycentric coordinates of `x` in `t (Δ_(1,q) *_{v₀} Δ_(1,p))`, with respect to the vertices
`(0, e_j + p)`, `(-q, 0)` and `(e_i, 0)`, are `fsG`, `fsH` and `fsK` below. -/

/-- The functional `N_p b_j - p_j ∑ b`. -/
private def fsG {n m : ℕ} {R : Type*} [CommRing R] (p : Fin m → ℕ)
    (x : Fin n ⊕ Fin m → R) (j : Fin m) : R :=
  (1 + ∑ k, (p k : R)) * x (Sum.inr j) - p j * ∑ k, x (Sum.inr k)

/-- The functional `N_p (t - ∑ a) - ∑ b`. -/
private def fsH {n m : ℕ} {R : Type*} [CommRing R] (p : Fin m → ℕ) (t : R)
    (x : Fin n ⊕ Fin m → R) : R :=
  (1 + ∑ k, (p k : R)) * (t - ∑ i, x (Sum.inl i)) - ∑ k, x (Sum.inr k)

/-- The functional `N_p N_q a_i + q_i (N_p (t - ∑ a) - ∑ b)`. -/
private def fsK {n m : ℕ} {R : Type*} [CommRing R] (q : Fin n → ℕ) (p : Fin m → ℕ) (t : R)
    (x : Fin n ⊕ Fin m → R) (i : Fin n) : R :=
  (1 + ∑ k, (p k : R)) * (1 + ∑ k, (q k : R)) * x (Sum.inl i) + q i * fsH p t x

/-- The point `(0, p)`, the centre of the free sum. -/
private def fsCenter {n m : ℕ} {R : Type*} [CommRing R] (p : Fin m → ℕ) :
    Fin n ⊕ Fin m → R :=
  Sum.elim (fun _ => 0) fun j => (p j : R)

private theorem fsG_add {n m : ℕ} {R : Type*} [CommRing R] (p : Fin m → ℕ) (a b : R)
    (y z : Fin n ⊕ Fin m → R) (j : Fin m) :
    fsG p (a • y + b • z) j = a * fsG p y j + b * fsG p z j := by
  simp only [fsG, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

private theorem fsH_add {n m : ℕ} {R : Type*} [CommRing R] (p : Fin m → ℕ) (a b s u : R)
    (y z : Fin n ⊕ Fin m → R) :
    fsH p (a * s + b * u) (a • y + b • z) = a * fsH p s y + b * fsH p u z := by
  simp only [fsH, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

private theorem fsK_add {n m : ℕ} {R : Type*} [CommRing R] (q : Fin n → ℕ) (p : Fin m → ℕ)
    (a b s u : R) (y z : Fin n ⊕ Fin m → R) (i : Fin n) :
    fsK q p (a * s + b * u) (a • y + b • z) i = a * fsK q p s y i + b * fsK q p u z i := by
  simp only [fsK, fsH_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem fsG_center {n m : ℕ} {R : Type*} [CommRing R] (p : Fin m → ℕ) (j : Fin m) :
    fsG p (fsCenter (n := n) (R := R) p) j = p j := by
  simp only [fsG, fsCenter, Sum.elim_inr]
  ring

private theorem fsH_center {n m : ℕ} {R : Type*} [CommRing R] (p : Fin m → ℕ) :
    fsH p 1 (fsCenter (n := n) (R := R) p) = 1 := by
  simp only [fsH, fsCenter, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero]
  ring

private theorem fsK_center {n m : ℕ} {R : Type*} [CommRing R] (q : Fin n → ℕ)
    (p : Fin m → ℕ) (i : Fin n) : fsK q p 1 (fsCenter (R := R) p) i = q i := by
  rw [fsK, fsH_center]
  simp only [fsCenter, Sum.elim_inl]
  ring

private theorem sum_fsG {n m : ℕ} {R : Type*} [CommRing R] (p : Fin m → ℕ)
    (x : Fin n ⊕ Fin m → R) : ∑ j, fsG p x j = ∑ k, x (Sum.inr k) := by
  simp only [fsG, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private theorem sum_fsK {n m : ℕ} {R : Type*} [CommRing R] (q : Fin n → ℕ) (p : Fin m → ℕ)
    (t : R) (x : Fin n ⊕ Fin m → R) :
    ∑ i, fsK q p t x i = (1 + ∑ k, (p k : R)) * (1 + ∑ k, (q k : R)) * ∑ i, x (Sum.inl i) +
      (∑ k, (q k : R)) * fsH p t x := by
  simp only [fsK, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem fsG_cast {n m : ℕ} (p : Fin m → ℕ) (x : Fin n ⊕ Fin m → ℤ) (j : Fin m) :
    fsG p (fun o => (x o : ℝ)) j = ((fsG p x j : ℤ) : ℝ) := by
  simp only [fsG]
  push_cast
  ring

private theorem fsH_cast {n m : ℕ} (p : Fin m → ℕ) (t : ℕ) (x : Fin n ⊕ Fin m → ℤ) :
    fsH p (t : ℝ) (fun o => (x o : ℝ)) = ((fsH p (t : ℤ) x : ℤ) : ℝ) := by
  simp only [fsH]
  push_cast
  ring

private theorem fsK_cast {n m : ℕ} (q : Fin n → ℕ) (p : Fin m → ℕ) (t : ℕ)
    (x : Fin n ⊕ Fin m → ℤ) (i : Fin n) :
    fsK q p (t : ℝ) (fun o => (x o : ℝ)) i = ((fsK q p (t : ℤ) x i : ℤ) : ℝ) := by
  simp only [fsK, fsH_cast]
  push_cast
  ring

/-- Points of the free sum satisfy its facet inequalities at height one. -/
private theorem fs_ineq_of_mem {n m : ℕ} (q : Fin n → ℕ) (p : Fin m → ℕ)
    {y : Fin n ⊕ Fin m → ℝ}
    (hy : y ∈ affineFreeSum (weightedSimplex q) (weightedSimplex p) (negativeWeightVertex p)) :
    (∀ j, 0 ≤ fsG p y j) ∧ 0 ≤ fsH p 1 y ∧ ∀ i, 0 ≤ fsK q p 1 y i := by
  have hNp : (0 : ℝ) ≤ 1 + ∑ k, (p k : ℝ) := by positivity
  refine convexHull_min (t := {y | (∀ j, 0 ≤ fsG p y j) ∧ 0 ≤ fsH p 1 y ∧
      ∀ i, 0 ≤ fsK q p 1 y i}) ?_ ?_ hy
  · rintro _ (⟨x, hx, rfl⟩ | ⟨z, hz, rfl⟩)
    · dsimp only
      obtain ⟨h1, h2⟩ := (mem_weightedSimplex_iff q x).1 hx
      have hh : fsH p 1 (Sum.elim x fun _ => (0 : ℝ)) =
          (1 + ∑ k, (p k : ℝ)) * (1 - ∑ l, x l) := by
        simp [fsH]
      refine ⟨fun j => by simp [fsG], ?_, fun i => ?_⟩
      · rw [hh]
        exact mul_nonneg hNp (by linarith)
      · rw [fsK, hh, Sum.elim_inl]
        have := mul_nonneg hNp (h2 i)
        linarith [show (1 + ∑ k, (p k : ℝ)) * (1 + ∑ k, (q k : ℝ)) * x i +
          q i * ((1 + ∑ k, (p k : ℝ)) * (1 - ∑ l, x l)) = (1 + ∑ k, (p k : ℝ)) *
            ((1 + ∑ k, (q k : ℝ)) * x i + q i * (1 - ∑ k, x k)) by ring]
    · dsimp only
      obtain ⟨h1, h2⟩ := (mem_weightedSimplex_iff p z).1 hz
      have hS : ∑ k, (Sum.elim (fun _ : Fin n => (0 : ℝ)) (z - negativeWeightVertex p))
          (Sum.inr k) = ∑ k, z k + ∑ k, (p k : ℝ) := by
        simp [negativeWeightVertex, Finset.sum_add_distrib]
      have hh : fsH p 1 (Sum.elim (fun _ : Fin n => (0 : ℝ)) (z - negativeWeightVertex p)) =
          1 - ∑ k, z k := by
        rw [fsH, hS]
        simp only [Sum.elim_inl, Finset.sum_const_zero]
        ring
      refine ⟨fun j => ?_, by rw [hh]; linarith, fun i => ?_⟩
      · rw [fsG, hS]
        simp only [Sum.elim_inr, Pi.sub_apply, negativeWeightVertex]
        linarith [h2 j, show (1 + ∑ k, (p k : ℝ)) * (z j - -(p j : ℝ)) -
          p j * (∑ k, z k + ∑ k, (p k : ℝ)) =
          (1 + ∑ k, (p k : ℝ)) * z j + p j * (1 - ∑ k, z k) by ring]
      · rw [fsK, hh]
        simp only [Sum.elim_inl, mul_zero, zero_add]
        exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  · intro y hy z hz a b ha hb hab
    have h1 : (1 : ℝ) = a * 1 + b * 1 := by rw [mul_one, mul_one, hab]
    refine ⟨fun j => ?_, ?_, fun i => ?_⟩
    · rw [fsG_add]
      exact add_nonneg (mul_nonneg ha (hy.1 j)) (mul_nonneg hb (hz.1 j))
    · have := fsH_add p a b 1 1 y z
      rw [← h1] at this
      rw [this]
      exact add_nonneg (mul_nonneg ha hy.2.1) (mul_nonneg hb hz.2.1)
    · have := fsK_add q p a b 1 1 y z i
      rw [← h1] at this
      rw [this]
      exact add_nonneg (mul_nonneg ha (hy.2.2 i)) (mul_nonneg hb (hz.2.2 i))

/-- The vertices `(-q, 0)`, `(e_i, 0)` and `(0, e_j + p)` of the free sum. -/
private def fsVertex {n m : ℕ} (q : Fin n → ℕ) (p : Fin m → ℕ) :
    Option (Fin n ⊕ Fin m) → Fin n ⊕ Fin m → ℝ
  | none => Sum.elim (fun i => -(q i : ℝ)) fun _ => 0
  | some (Sum.inl i) => Sum.elim (Pi.single i 1) fun _ => 0
  | some (Sum.inr j) => Sum.elim (fun _ => 0) fun k => (Pi.single j 1 : Fin m → ℝ) k + p k

/-- The barycentric weights of a point of the `t`-th dilate of the free sum. -/
private noncomputable def fsWeight {n m : ℕ} (q : Fin n → ℕ) (p : Fin m → ℕ) (t : ℝ)
    (x : Fin n ⊕ Fin m → ℝ) : Option (Fin n ⊕ Fin m) → ℝ
  | none => fsH p t x / ((1 + ∑ k, (p k : ℝ)) * (1 + ∑ k, (q k : ℝ)))
  | some (Sum.inl i) => fsK q p t x i / ((1 + ∑ k, (p k : ℝ)) * (1 + ∑ k, (q k : ℝ)))
  | some (Sum.inr j) => fsG p x j / (1 + ∑ k, (p k : ℝ))

/-- A point lies in the `t`-th dilate of the free sum exactly when the functionals `fsG`, `fsH`
and `fsK` are nonnegative. -/
private theorem mem_polytopeDilate_fs_iff {n m : ℕ} (q : Fin n → ℕ) (p : Fin m → ℕ) (t : ℕ)
    (x : Fin n ⊕ Fin m → ℝ) :
    x ∈ polytopeDilate t
        (affineFreeSum (weightedSimplex q) (weightedSimplex p) (negativeWeightVertex p)) ↔
      (∀ j, 0 ≤ fsG p x j) ∧ 0 ≤ fsH p (t : ℝ) x ∧ ∀ i, 0 ≤ fsK q p (t : ℝ) x i := by
  have hNp : (0 : ℝ) < 1 + ∑ k, (p k : ℝ) := by positivity
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hg, hh, hk⟩ := fs_ineq_of_mem q p hy
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have e2 : fsH p (t : ℝ) (fun o => (t : ℝ) * y o) = t * fsH p 1 y := by
      simp only [fsH, ← Finset.mul_sum]
      ring
    refine ⟨fun j => ?_, ?_, fun i => ?_⟩
    · have e1 : fsG p (fun o => (t : ℝ) * y o) j = t * fsG p y j := by
        simp only [fsG, ← Finset.mul_sum]
        ring
      rw [e1]
      exact mul_nonneg ht (hg j)
    · rw [e2]
      exact mul_nonneg ht hh
    · have e3 : fsK q p (t : ℝ) (fun o => (t : ℝ) * y o) i = t * fsK q p 1 y i := by
        simp only [fsK, e2]
        ring
      rw [e3]
      exact mul_nonneg ht (hk i)
  · rintro ⟨hg, hh, hk⟩
    have hv : ∀ o, fsVertex q p o ∈
        affineFreeSum (weightedSimplex q) (weightedSimplex p) (negativeWeightVertex p) := by
      intro o
      apply subset_convexHull
      rcases o with _ | (i | j)
      · exact Or.inl ⟨fun i => -(q i : ℝ), subset_convexHull ℝ _ (Or.inr rfl), rfl⟩
      · exact Or.inl ⟨Pi.single i 1, subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩), rfl⟩
      · refine Or.inr ⟨Pi.single j 1, subset_convexHull ℝ _ (Or.inl ⟨j, rfl⟩), ?_⟩
        funext o
        rcases o with i | k <;> simp [fsVertex, negativeWeightVertex]
    have hw : ∀ o, 0 ≤ fsWeight q p t x o := by
      rintro (_ | (i | j))
      · exact div_nonneg hh (by positivity)
      · exact div_nonneg (hk i) (by positivity)
      · exact div_nonneg (hg j) hNp.le
    have hsum : ∑ o, fsWeight q p t x o = t := by
      rw [Fintype.sum_option, Fintype.sum_sum_type]
      simp only [fsWeight]
      rw [← Finset.sum_div, ← Finset.sum_div, sum_fsK, sum_fsG]
      field_simp
      simp only [fsH]
      ring
    have hcomb : ∑ o, fsWeight q p t x o • fsVertex q p o = x := by
      funext o
      rw [Finset.sum_apply, Fintype.sum_option, Fintype.sum_sum_type]
      rcases o with i | j
      · simp only [Pi.smul_apply, smul_eq_mul, fsVertex, fsWeight, Sum.elim_inl,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true, Finset.sum_const_zero, add_zero]
        field_simp
        simp only [fsK]
        ring
      · simp only [Pi.smul_apply, smul_eq_mul, fsVertex, fsWeight, Sum.elim_inr,
          mul_zero, Finset.sum_const_zero, zero_add, mul_add, Finset.sum_add_distrib,
          Pi.single_apply, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [← Finset.sum_mul, ← Finset.sum_div, sum_fsG]
        field_simp
        simp only [fsG]
        ring
    rw [← hcomb]
    exact sum_smul_mem_polytopeDilate (convex_convexHull ℝ _) (hv none) _ hv _ hw hsum

/-- Integer form of `mem_polytopeDilate_fs_iff`. -/
private theorem isLatticePoint_fs_iff {n m : ℕ} (q : Fin n → ℕ) (p : Fin m → ℕ) (t : ℕ)
    (x : Fin n ⊕ Fin m → ℤ) :
    IsLatticePoint (polytopeDilate t
        (affineFreeSum (weightedSimplex q) (weightedSimplex p) (negativeWeightVertex p))) x ↔
      (∀ j, 0 ≤ fsG p x j) ∧ 0 ≤ fsH p (t : ℤ) x ∧ ∀ i, 0 ≤ fsK q p (t : ℤ) x i := by
  rw [IsLatticePoint, mem_polytopeDilate_fs_iff]
  simp only [fsG_cast, fsH_cast, fsK_cast, Int.cast_nonneg_iff]

open Filter Topology in
/-- From an interior point one can move a little in any direction without leaving the set. -/
private theorem exists_pos_add_smul_mem {ι : Type*} {S : Set (ι → ℝ)}
    {x : ι → ℝ} (hx : x ∈ interior S) (v : ι → ℝ) : ∃ δ : ℝ, 0 < δ ∧ x + δ • v ∈ S := by
  have hcont : Continuous fun δ : ℝ => x + δ • v := by fun_prop
  have h : ∀ᶠ δ in 𝓝 (0 : ℝ), x + δ • v ∈ S := by
    have := hcont.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this (mem_interior_iff_mem_nhds.1 hx)
  obtain ⟨δ, hδS, hδpos⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi 0 ∈ 𝓝[>] (0 : ℝ))).exists
  exact ⟨δ, hδpos, hδS⟩

/-- For positive weights and `t ≥ 1`, a point lies in the interior of the `t`-th dilate of the
free sum exactly when the functionals `fsG`, `fsH` and `fsK` are positive. -/
private theorem mem_interior_fs_iff {n m : ℕ} (q : Fin n → ℕ) (p : Fin m → ℕ)
    (hq : ∀ i, 1 ≤ q i) (hp : ∀ j, 1 ≤ p j) {t : ℕ} (ht : 1 ≤ t) (x : Fin n ⊕ Fin m → ℝ) :
    x ∈ interior (polytopeDilate t
        (affineFreeSum (weightedSimplex q) (weightedSimplex p) (negativeWeightVertex p))) ↔
      (∀ j, 0 < fsG p x j) ∧ 0 < fsH p (t : ℝ) x ∧ ∀ i, 0 < fsK q p (t : ℝ) x i := by
  constructor
  · -- An interior point can be pushed a little further from the centre `t (0, p)`.
    intro hx
    obtain ⟨δ, hδ, hmem⟩ := exists_pos_add_smul_mem hx (x - (t : ℝ) • fsCenter p)
    have e : x + δ • (x - (t : ℝ) • fsCenter p) = (1 + δ) • x + (-(δ * t)) • fsCenter p := by
      funext o
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have et : (1 + δ) * (t : ℝ) + -(δ * t) * 1 = t := by ring
    rw [e, mem_polytopeDilate_fs_iff] at hmem
    obtain ⟨hg, hh, hk⟩ := hmem
    have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hδt : 0 < δ * t := by positivity
    refine ⟨fun j => ?_, ?_, fun i => ?_⟩
    · have h := hg j
      rw [fsG_add, fsG_center] at h
      have hpj : (1 : ℝ) ≤ p j := by exact_mod_cast hp j
      have : 0 < (1 + δ) * fsG p x j := by nlinarith
      exact pos_of_mul_pos_right this (by linarith)
    · have h := fsH_add p (1 + δ) (-(δ * t)) (t : ℝ) 1 x (fsCenter p)
      rw [et, fsH_center] at h
      rw [h] at hh
      have : 0 < (1 + δ) * fsH p (t : ℝ) x := by nlinarith
      exact pos_of_mul_pos_right this (by linarith)
    · have h := fsK_add q p (1 + δ) (-(δ * t)) (t : ℝ) 1 x (fsCenter p) i
      rw [et, fsK_center] at h
      have hk' := hk i
      rw [h] at hk'
      have hqi : (1 : ℝ) ≤ q i := by exact_mod_cast hq i
      have : 0 < (1 + δ) * fsK q p (t : ℝ) x i := by nlinarith
      exact pos_of_mul_pos_right this (by linarith)
  · intro hx
    have hopen : IsOpen {y : Fin n ⊕ Fin m → ℝ | (∀ j, 0 < fsG p y j) ∧
        0 < fsH p (t : ℝ) y ∧ ∀ i, 0 < fsK q p (t : ℝ) y i} := by
      simp only [Set.ofPred_and, Set.ofPred_forall]
      refine IsOpen.inter (isOpen_iInter_of_finite fun j => ?_)
        (IsOpen.inter ?_ (isOpen_iInter_of_finite fun i => ?_))
      · exact isOpen_lt continuous_const (by unfold fsG; fun_prop)
      · exact isOpen_lt continuous_const (by unfold fsH; fun_prop)
      · exact isOpen_lt continuous_const (by unfold fsK fsH; fun_prop)
    refine interior_maximal ?_ hopen hx
    rintro y ⟨hg, hh, hk⟩
    exact (mem_polytopeDilate_fs_iff q p t y).2
      ⟨fun j => (hg j).le, hh.le, fun i => (hk i).le⟩

/-- Integer form of `mem_interior_fs_iff`. -/
private theorem isLatticePoint_interior_fs_iff {n m : ℕ} (q : Fin n → ℕ) (p : Fin m → ℕ)
    (hq : ∀ i, 1 ≤ q i) (hp : ∀ j, 1 ≤ p j) {t : ℕ} (ht : 1 ≤ t) (x : Fin n ⊕ Fin m → ℤ) :
    IsLatticePoint (interior (polytopeDilate t
        (affineFreeSum (weightedSimplex q) (weightedSimplex p) (negativeWeightVertex p)))) x ↔
      (∀ j, 0 < fsG p x j) ∧ 0 < fsH p (t : ℤ) x ∧ ∀ i, 0 < fsK q p (t : ℤ) x i := by
  rw [IsLatticePoint, mem_interior_fs_iff q p hq hp ht]
  simp only [fsG_cast, fsH_cast, fsK_cast, Int.cast_pos]

/-! ### Reflexivity -/

/-- If every `q_i` divides `N_q` and every `p_j` divides `N_p`, the free sum is reflexive with
centre `(0, p)`: for a lattice point, the positive functionals at height `t` are multiples of
`p_j`, `1` and `q_i`, and subtracting these gives the functionals of `x - (0, p)` at height
`t - 1`. -/
private theorem isReflexive_fs {n m : ℕ} (q : Fin n → ℕ) (p : Fin m → ℕ)
    (hq : ∀ i, 1 ≤ q i) (hp : ∀ j, 1 ≤ p j)
    (hqd : ∀ i, q i ∣ 1 + ∑ k, q k) (hpd : ∀ j, p j ∣ 1 + ∑ k, p k) :
    IsReflexive
      (affineFreeSum (weightedSimplex q) (weightedSimplex p) (negativeWeightVertex p)) := by
  refine ⟨fsCenter p, ?_, fun t ht x => ?_⟩
  · rw [← polytopeDilate_one
      (affineFreeSum (weightedSimplex q) (weightedSimplex p) (negativeWeightVertex p)),
      isLatticePoint_interior_fs_iff q p hq hp le_rfl]
    refine ⟨fun j => ?_, ?_, fun i => ?_⟩
    · rw [fsG_center]
      exact_mod_cast hp j
    · rw [Nat.cast_one, fsH_center]
      exact one_pos
    · rw [Nat.cast_one, fsK_center]
      exact_mod_cast hq i
  · rw [isLatticePoint_interior_fs_iff q p hq hp ht]
    have ht' : (((t - 1 : ℕ) : ℤ)) = 1 * (t : ℤ) + (-1) * 1 := by
      rw [Nat.cast_sub ht]
      ring
    constructor
    · rintro ⟨hg, hh, hk⟩
      have e : (fun o => x o - fsCenter p o) = (1 : ℤ) • x + (-1 : ℤ) • fsCenter p := by
        funext o
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      refine ⟨fun o => x o - fsCenter p o,
        (isLatticePoint_fs_iff q p (t - 1) _).2 ⟨fun j => ?_, ?_, fun i => ?_⟩, ?_⟩
      · rw [e, fsG_add, fsG_center]
        have hdvd : (p j : ℤ) ∣ fsG p x j := by
          have h : (p j : ℤ) ∣ 1 + ∑ k, (p k : ℤ) := by exact_mod_cast hpd j
          exact dvd_sub (h.mul_right _) (dvd_mul_right _ _)
        have := Int.le_of_dvd (hg j) hdvd
        linarith
      · rw [e, ht', fsH_add, fsH_center]
        linarith
      · rw [e, ht', fsK_add, fsK_center]
        have hdvd : (q i : ℤ) ∣ fsK q p t x i := by
          have h : (q i : ℤ) ∣ 1 + ∑ k, (q k : ℤ) := by exact_mod_cast hqd i
          exact dvd_add ((h.mul_left _).mul_right _) (dvd_mul_right _ _)
        have := Int.le_of_dvd (hk i) hdvd
        linarith
      · funext o
        ring
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hg, hh, hk⟩ := (isLatticePoint_fs_iff q p (t - 1) y).1 hy
      have e : (fun o => fsCenter p o + y o) = (1 : ℤ) • fsCenter p + (1 : ℤ) • y := by
        funext o
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have ht'' : (t : ℤ) = 1 * 1 + 1 * ((t - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub ht]
        ring
      refine ⟨fun j => ?_, ?_, fun i => ?_⟩
      · rw [e, fsG_add, fsG_center]
        have : (1 : ℤ) ≤ p j := by exact_mod_cast hp j
        linarith [hg j]
      · rw [e, ht'', fsH_add, fsH_center]
        linarith
      · rw [e, ht'', fsK_add, fsK_center]
        have : (1 : ℤ) ≤ q i := by exact_mod_cast hq i
        linarith [hk i]

/-! ### The integer decomposition property -/

/-- The integer decomposition property, including the trivial dilate `0`. -/
private theorem exists_decomp_of_hasIDP {d : ℕ} (r : Fin d → ℕ)
    (hidp : HasIDP (weightedSimplex r)) (s : ℕ) (a : Fin d → ℤ)
    (ha : IsLatticePoint (polytopeDilate s (weightedSimplex r)) a) :
    ∃ x : Fin s → Fin d → ℤ, (∀ l, IsLatticePoint (weightedSimplex r) (x l)) ∧
      ∀ i, ∑ l, x l i = a i := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine ⟨fun l => l.elim0, fun l => l.elim0, fun i => ?_⟩
    obtain ⟨y, -, hy⟩ := ha
    have := congrFun hy i
    simp only [Nat.cast_zero, zero_mul, Int.cast_eq_zero] at this
    simp [this]
  · exact hidp s hs a ha

/-- If `Δ_(1,q)` is reflexive and both simplices are IDP, so is the free sum. A lattice point
`(a, b)` of the `t`-th dilate splits as `a ∈ (t - k) Δ_(1,q)` and `b - k p ∈ k Δ_(1,p)` with
`k = ⌈∑ b / N_p⌉`. -/
private theorem hasIDP_fs {n m : ℕ} (q : Fin n → ℕ) (p : Fin m → ℕ)
    (hq : ∀ i, 1 ≤ q i) (hqd : ∀ i, q i ∣ 1 + ∑ k, q k)
    (hqIDP : HasIDP (weightedSimplex q)) (hpIDP : HasIDP (weightedSimplex p)) :
    HasIDP (affineFreeSum (weightedSimplex q) (weightedSimplex p) (negativeWeightVertex p)) := by
  intro t ht w hw
  obtain ⟨hg, hh, hK⟩ := (isLatticePoint_fs_iff q p t w).1 hw
  have hNp : (1 : ℤ) ≤ 1 + ∑ l, (p l : ℤ) := by
    have : (0 : ℤ) ≤ ∑ l, (p l : ℤ) := by positivity
    linarith
  have hNq : (1 : ℤ) ≤ 1 + ∑ l, (q l : ℤ) := by
    have : (0 : ℤ) ≤ ∑ l, (q l : ℤ) := by positivity
    linarith
  -- `0 ≤ ∑ b ≤ N_p t`.
  have hS0 : 0 ≤ ∑ l, w (Sum.inr l) := by
    rw [← sum_fsG p w]
    exact Finset.sum_nonneg fun j _ => hg j
  have hSt : ∑ l, w (Sum.inr l) ≤ (1 + ∑ l, (p l : ℤ)) * t := by
    have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hK i
    rw [sum_fsK] at h1
    simp only [fsH] at hh h1
    nlinarith
  -- The height `k = ⌈∑ b / N_p⌉` of `b`.
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, ∑ l, w (Sum.inr l) ≤ (1 + ∑ l, (p l : ℤ)) * k ∧
      (1 + ∑ l, (p l : ℤ)) * k < ∑ l, w (Sum.inr l) + (1 + ∑ l, (p l : ℤ)) := by
    set S := ∑ l, w (Sum.inr l)
    set N := 1 + ∑ l, (p l : ℤ)
    refine ⟨((S + N - 1) / N).toNat, ?_, ?_⟩
    · have h := Int.lt_ediv_add_one_mul_self (S + N - 1) (by linarith : 0 < N)
      rw [Int.toNat_of_nonneg (Int.ediv_nonneg (by linarith) (by linarith))]
      nlinarith
    · have h := Int.ediv_mul_le (S + N - 1) (by linarith : N ≠ 0)
      rw [Int.toNat_of_nonneg (Int.ediv_nonneg (by linarith) (by linarith))]
      nlinarith
  have hkt : k ≤ t := by
    have : (1 + ∑ l, (p l : ℤ)) * k < (1 + ∑ l, (p l : ℤ)) * (t + 1) := by nlinarith
    have := lt_of_mul_lt_mul_left this (by linarith)
    omega
  obtain ⟨s, rfl⟩ : ∃ s, t = s + k := ⟨t - k, by omega⟩
  push_cast at hh hK hSt
  -- The first block lies in `s Δ_(1,q)`.
  have ha : IsLatticePoint (polytopeDilate s (weightedSimplex q)) (fun i => w (Sum.inl i)) := by
    rw [isLatticePoint_polytopeDilate_weightedSimplex_iff]
    have hA : (k : ℤ) ≤ s + k - ∑ l, w (Sum.inl l) := by
      simp only [fsH] at hh
      by_contra hcon
      rw [not_le] at hcon
      have : (1 + ∑ l, (p l : ℤ)) * (s + k - ∑ l, w (Sum.inl l)) ≤
          (1 + ∑ l, (p l : ℤ)) * (k - 1) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    refine ⟨by linarith, fun i => ?_⟩
    obtain ⟨c, hc⟩ := hqd i
    have hc' : (1 + ∑ l, (q l : ℤ)) = q i * c := by exact_mod_cast hc
    have hqi : (0 : ℤ) < q i := by exact_mod_cast hq i
    have h1 := hK i
    simp only [fsK, fsH] at h1
    rw [hc'] at h1 ⊢
    -- Divide the `i`-th inequality by `q_i`, then round up.
    have h2 : 0 ≤ (1 + ∑ l, (p l : ℤ)) * (c * w (Sum.inl i) + (s + k - ∑ l, w (Sum.inl l))) -
        ∑ l, w (Sum.inr l) := by
      have : 0 ≤ (q i : ℤ) * ((1 + ∑ l, (p l : ℤ)) * (c * w (Sum.inl i) +
          (s + k - ∑ l, w (Sum.inl l))) - ∑ l, w (Sum.inr l)) := by
        linarith [show (q i : ℤ) * ((1 + ∑ l, (p l : ℤ)) * (c * w (Sum.inl i) +
          (s + k - ∑ l, w (Sum.inl l))) - ∑ l, w (Sum.inr l)) =
          (1 + ∑ l, (p l : ℤ)) * (q i * c) * w (Sum.inl i) + q i * ((1 + ∑ l, (p l : ℤ)) *
            ((s : ℤ) + k - ∑ l, w (Sum.inl l)) - ∑ l, w (Sum.inr l)) by ring]
      exact nonneg_of_mul_nonneg_right this hqi
    have h3 : (k : ℤ) ≤ c * w (Sum.inl i) + (s + k - ∑ l, w (Sum.inl l)) := by
      by_contra hcon
      rw [not_le] at hcon
      have : (1 + ∑ l, (p l : ℤ)) * (c * w (Sum.inl i) + (s + k - ∑ l, w (Sum.inl l))) ≤
          (1 + ∑ l, (p l : ℤ)) * (k - 1) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    nlinarith
  -- The second block, shifted by `- k p`, lies in `k Δ_(1,p)`.
  have hb : IsLatticePoint (polytopeDilate k (weightedSimplex p))
      (fun j => w (Sum.inr j) - k * p j) := by
    rw [isLatticePoint_polytopeDilate_weightedSimplex_iff]
    have hs : ∑ j, (w (Sum.inr j) - k * p j) = ∑ l, w (Sum.inr l) - k * ∑ l, (p l : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    refine ⟨by rw [hs]; linarith, fun j => ?_⟩
    rw [hs]
    have := hg j
    simp only [fsG] at this
    linarith [show (1 + ∑ l, (p l : ℤ)) * (w (Sum.inr j) - k * p j) +
      p j * (k - (∑ l, w (Sum.inr l) - k * ∑ l, (p l : ℤ))) =
      (1 + ∑ l, (p l : ℤ)) * w (Sum.inr j) - p j * ∑ l, w (Sum.inr l) by ring]
  obtain ⟨xa, hxa, hsa⟩ := exists_decomp_of_hasIDP q hqIDP s _ ha
  obtain ⟨xb, hxb, hsb⟩ := exists_decomp_of_hasIDP p hpIDP k _ hb
  refine ⟨Fin.append (fun l => Sum.elim (xa l) 0) fun l => Sum.elim 0 fun j => xb l j + p j,
    fun l => ?_, fun o => ?_⟩
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · rw [Fin.append_left]
      refine subset_convexHull ℝ _ (Or.inl ⟨_, hxa l, ?_⟩)
      funext o
      rcases o with i | j <;> simp
    · rw [Fin.append_right]
      refine subset_convexHull ℝ _ (Or.inr ⟨_, hxb l, ?_⟩)
      funext o
      rcases o with i | j <;> simp [negativeWeightVertex]
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rcases o with i | j
    · simp [hsa]
    · simp only [Sum.elim_inr, Pi.zero_apply, Finset.sum_const_zero, zero_add,
        Finset.sum_add_distrib, hsb, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring

/-! ### The Ehrhart function of the free sum

The shear `(a, b) ↦ (a, b + (∑ a - t) p)` maps the lattice points of the `t`-th dilate of the
free sum bijectively onto those of the `t`-th dilate of `Δ_(1,r)`, `r = (q, N_q p)`. -/

/-- The weights `(q, N_q p)`. -/
private def fsWeights {n m : ℕ} (q : Fin n → ℕ) (p : Fin m → ℕ) : Fin (n + m) → ℕ :=
  Fin.append q fun j => (1 + ∑ i, q i) * p j

/-- The shear at height `t`, followed by the identification of `Fin n ⊕ Fin m` with
`Fin (n + m)`. -/
private def fsShear {n m : ℕ} (p : Fin m → ℕ) (t : ℤ) (x : Fin n ⊕ Fin m → ℤ) :
    Fin (n + m) → ℤ :=
  Fin.append (fun i => x (Sum.inl i)) fun j => x (Sum.inr j) + (∑ i, x (Sum.inl i) - t) * p j

/-- The inverse of `fsShear`. -/
private def fsUnshear {n m : ℕ} (p : Fin m → ℕ) (t : ℤ) (y : Fin (n + m) → ℤ) :
    Fin n ⊕ Fin m → ℤ :=
  Sum.elim (fun i => y (Fin.castAdd m i)) fun j =>
    y (Fin.natAdd n j) - (∑ i, y (Fin.castAdd m i) - t) * p j

private theorem fsUnshear_fsShear {n m : ℕ} (p : Fin m → ℕ) (t : ℤ)
    (x : Fin n ⊕ Fin m → ℤ) : fsUnshear p t (fsShear p t x) = x := by
  funext o
  rcases o with i | j <;> simp [fsUnshear, fsShear]

private theorem fsShear_fsUnshear {n m : ℕ} (p : Fin m → ℕ) (t : ℤ)
    (y : Fin (n + m) → ℤ) : fsShear p t (fsUnshear p t y) = y := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [fsUnshear, fsShear]

/-- The shear carries the facet inequalities of the free sum to those of `Δ_(1,r)`. -/
private theorem fsShear_iff {n m : ℕ} (q : Fin n → ℕ) (p : Fin m → ℕ) (t : ℕ)
    (x : Fin n ⊕ Fin m → ℤ) :
    ((∀ j, 0 ≤ fsG p x j) ∧ 0 ≤ fsH p (t : ℤ) x ∧ ∀ i, 0 ≤ fsK q p (t : ℤ) x i) ↔
      (∑ k, fsShear p t x k ≤ t ∧ ∀ k, 0 ≤ (1 + ∑ l, (fsWeights q p l : ℤ)) *
        fsShear p t x k + fsWeights q p k * (t - ∑ l, fsShear p t x l)) := by
  have hW : (1 + ∑ l, (fsWeights q p l : ℤ)) =
      (1 + ∑ i, (q i : ℤ)) * (1 + ∑ j, (p j : ℤ)) := by
    simp only [fsWeights, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    push_cast
    rw [← Finset.mul_sum]
    ring
  have hslack : (t : ℤ) - ∑ k, fsShear p t x k = fsH p (t : ℤ) x := by
    simp only [fsShear, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      Finset.sum_add_distrib, ← Finset.mul_sum, fsH]
    ring
  have e1 : ∀ i, (1 + ∑ l, (fsWeights q p l : ℤ)) * fsShear p t x (Fin.castAdd m i) +
      fsWeights q p (Fin.castAdd m i) * (t - ∑ l, fsShear p t x l) = fsK q p (t : ℤ) x i := by
    intro i
    rw [hW, hslack]
    simp only [fsShear, fsWeights, Fin.append_left, fsK]
    ring
  have e2 : ∀ j, (1 + ∑ l, (fsWeights q p l : ℤ)) * fsShear p t x (Fin.natAdd n j) +
      fsWeights q p (Fin.natAdd n j) * (t - ∑ l, fsShear p t x l) =
      (1 + ∑ i, (q i : ℤ)) * fsG p x j := by
    intro j
    rw [hW, hslack]
    simp only [fsShear, fsWeights, Fin.append_right, fsG, fsH]
    push_cast
    ring
  have hNq : (0 : ℤ) < 1 + ∑ i, (q i : ℤ) := by positivity
  rw [Fin.forall_fin_add]
  simp only [e1, e2]
  constructor
  · rintro ⟨hg, hh, hk⟩
    exact ⟨by linarith, hk, fun j => mul_nonneg hNq.le (hg j)⟩
  · rintro ⟨h1, hk, hg⟩
    exact ⟨fun j => nonneg_of_mul_nonneg_right (hg j) hNq, by linarith, hk⟩

/-- The free sum and `Δ_(1,r)`, `r = (q, N_q p)`, have the same Ehrhart function. -/
private theorem ehrhart_fs {n m : ℕ} (q : Fin n → ℕ) (p : Fin m → ℕ) (t : ℕ) :
    ehrhart (affineFreeSum (weightedSimplex q) (weightedSimplex p) (negativeWeightVertex p)) t =
      ehrhart (weightedSimplex (fsWeights q p)) t := by
  unfold ehrhart
  refine Set.ncard_congr (fun x _ => fsShear p t x) (fun x hx => ?_) (fun x y _ _ hxy => ?_)
    (fun y hy => ⟨fsUnshear p t y, ?_, fsShear_fsUnshear p t y⟩)
  · rw [Set.mem_ofPred_eq, isLatticePoint_polytopeDilate_weightedSimplex_iff, ← fsShear_iff]
    exact (isLatticePoint_fs_iff q p t x).1 hx
  · rw [← fsUnshear_fsShear p t x, ← fsUnshear_fsShear p t y]
    exact congrArg (fsUnshear p t) hxy
  · rw [Set.mem_ofPred_eq, isLatticePoint_fs_iff, fsShear_iff, fsShear_fsUnshear,
      ← isLatticePoint_polytopeDilate_weightedSimplex_iff]
    exact hy

/-! ### The `h*`-polynomial of `(q, N_q p)` -/

/-- The `h*`-formula of a tuple, with the weight statistic written as a sum over `Fin d`. -/
private theorem hStarFormula_ofFn {d : ℕ} (r : Fin d → ℕ) :
    hStarFormula (List.ofFn r) = ∑ b ∈ Finset.range (∑ k, r k + 1),
      Polynomial.X ^ (b - ∑ k, r k * b / (1 + ∑ l, r l)) := by
  simp [hStarFormula, weightStatistic, List.sum_ofFn, List.map_ofFn]

/-- The floors in the weight statistic sum to at most `b`. -/
private theorem sum_mul_div_le {d : ℕ} (r : Fin d → ℕ) (b : ℕ) :
    ∑ k, r k * b / (1 + ∑ l, r l) ≤ b := by
  have hN : 0 < 1 + ∑ l, r l := by omega
  apply Nat.le_of_mul_le_mul_right (c := 1 + ∑ l, r l) _ hN
  calc (∑ k, r k * b / (1 + ∑ l, r l)) * (1 + ∑ l, r l) ≤ ∑ k, r k * b := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun k _ => Nat.div_mul_le_self _ _
    _ = (∑ k, r k) * b := by rw [Finset.sum_mul]
    _ ≤ b * (1 + ∑ l, r l) := by nlinarith

/-- Splitting `range (a * c)` into `a` blocks of length `c`. -/
private theorem sum_range_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a c : ℕ) :
    ∑ b ∈ Finset.range (a * c), f b =
      ∑ u ∈ Finset.range a, ∑ v ∈ Finset.range c, f (c * u + v) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_comm c a]

/-- For `b = N_p u + v` with `v < N_p`, the weight statistic of `(q, N_q p)` at `b` is the sum
of those of `q` at `u` and of `p` at `v`. This uses that every `q_i` divides `N_q`. -/
private theorem weightStatistic_fsWeights {n m : ℕ} (q : Fin n → ℕ) (p : Fin m → ℕ)
    (hq : ∀ i, 1 ≤ q i) (hqd : ∀ i, q i ∣ 1 + ∑ k, q k) (u v : ℕ)
    (hv : v < ∑ j, p j + 1) :
    ((∑ j, p j + 1) * u + v) - ∑ k, fsWeights q p k * ((∑ j, p j + 1) * u + v) /
        (1 + ∑ l, fsWeights q p l) =
      (u - ∑ i, q i * u / (1 + ∑ k, q k)) + (v - ∑ j, p j * v / (1 + ∑ k, p k)) := by
  set Nq := 1 + ∑ k, q k with hNq
  set Np := 1 + ∑ k, p k with hNp
  have hNq0 : 0 < Nq := by omega
  have hNp0 : 0 < Np := by omega
  have hP : ∑ j, p j + 1 = Np := by omega
  rw [hP] at hv ⊢
  have hsum : 1 + ∑ l, fsWeights q p l = Nq * Np := by
    simp only [fsWeights, Fin.sum_univ_add, Fin.append_left, Fin.append_right, ← Finset.mul_sum]
    rw [hNq, hNp]
    ring
  have hfq : ∀ i, q i * (Np * u + v) / (Nq * Np) = q i * u / Nq := by
    intro i
    obtain ⟨s, hs⟩ := hqd i
    have hqi : 0 < q i := hq i
    have hdiv : (Np * u + v) / Np = u := by
      rw [show Np * u + v = v + Np * u by ring, Nat.add_mul_div_left _ _ hNp0,
        Nat.div_eq_of_lt hv, zero_add]
    rw [hs, show q i * s * Np = q i * (s * Np) by ring, Nat.mul_div_mul_left _ _ hqi,
      Nat.mul_div_mul_left _ _ hqi, mul_comm s Np, ← Nat.div_div_eq_div_mul, hdiv]
  have hfp : ∀ j, Nq * p j * (Np * u + v) / (Nq * Np) = p j * u + p j * v / Np := by
    intro j
    rw [show Nq * p j * (Np * u + v) = Nq * (p j * v + Np * (p j * u)) by ring,
      Nat.mul_div_mul_left _ _ hNq0, Nat.add_mul_div_left _ _ hNp0]
    ring
  rw [hsum, Fin.sum_univ_add]
  simp only [fsWeights, Fin.append_left, Fin.append_right]
  rw [Finset.sum_congr rfl fun i _ => hfq i, Finset.sum_congr rfl fun j _ => hfp j,
    Finset.sum_add_distrib, ← Finset.sum_mul]
  have h1 := sum_mul_div_le q u
  have h2 := sum_mul_div_le p v
  rw [← hNq] at h1
  rw [← hNp] at h2
  have hb : Np * u = u + (∑ j, p j) * u := by rw [hNp]; ring
  rw [hb]
  omega

/-- The `h*`-formula of `(q, N_q p)` is the product of those of `q` and `p`. -/
private theorem hStarFormula_fsWeights {n m : ℕ} (q : Fin n → ℕ) (p : Fin m → ℕ)
    (hq : ∀ i, 1 ≤ q i) (hqd : ∀ i, q i ∣ 1 + ∑ k, q k) :
    hStarFormula (List.ofFn (fsWeights q p)) =
      hStarFormula (List.ofFn q) * hStarFormula (List.ofFn p) := by
  rw [hStarFormula_ofFn, hStarFormula_ofFn, hStarFormula_ofFn, Finset.sum_mul_sum]
  have hsum : ∑ k, fsWeights q p k + 1 = (∑ i, q i + 1) * (∑ j, p j + 1) := by
    simp only [fsWeights, Fin.sum_univ_add, Fin.append_left, Fin.append_right, ← Finset.mul_sum]
    ring
  rw [hsum, sum_range_mul]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv => ?_
  rw [← pow_add, weightStatistic_fsWeights q p hq hqd u v (Finset.mem_range.1 hv)]

/-- The `h*`-formula of a positive weight tuple is the `h*`-polynomial of its simplex. -/
private theorem isHStarPolynomial_ws {d : ℕ} (r : Fin d → ℕ) (hr : ∀ k, 1 ≤ r k) :
    IsHStarPolynomial (weightedSimplex r) (hStarFormula (List.ofFn r)) := by
  have h := weightedSimplex_hStar_formula (List.ofFn r) fun a ha => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha
    exact hr k
  have key : ∀ (e : ℕ) (s : Fin e → ℕ) (he : e = d), (∀ i, s i = r (Fin.cast he i)) →
      IsHStarPolynomial (weightedSimplex s) (hStarFormula (List.ofFn r)) →
      IsHStarPolynomial (weightedSimplex r) (hStarFormula (List.ofFn r)) := by
    rintro e s rfl hs H
    obtain rfl : s = r := funext fun i => by simpa using hs i
    exact H
  exact key _ (List.ofFn r).get List.length_ofFn (fun i => List.get_ofFn r i) h

/-! ### Symmetry of the `h*`-formula of a reflexive weight tuple -/

/-- If `a ∣ N` and `b < N`, then `⌊a (N - 1 - b) / N⌋ + ⌊a b / N⌋ + 1 = a`. -/
private theorem floor_add_floor {a N b : ℕ} (hdvd : a ∣ N) (hb : b < N) :
    a * (N - 1 - b) / N + a * b / N + 1 = a := by
  obtain ⟨s, rfl⟩ := hdvd
  have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
  have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
  rw [Nat.mul_div_mul_left _ _ ha, Nat.mul_div_mul_left _ _ ha]
  have h1 := Nat.div_add_mod b s
  have h2 := Nat.div_add_mod (a * s - 1 - b) s
  have h3 := Nat.mod_lt b hs
  have h4 := Nat.mod_lt (a * s - 1 - b) hs
  have h5 : a * s - 1 - b + b + 1 = a * s := by omega
  generalize b / s = y at *
  generalize (a * s - 1 - b) / s = z at *
  generalize b % s = r1 at *
  generalize (a * s - 1 - b) % s = r2 at *
  generalize a * s - 1 - b = c at *
  have hlt : z + y < a := by
    apply Nat.lt_of_mul_lt_mul_left (a := s)
    rw [mul_add, mul_comm s a]
    omega
  have hgt : a < z + y + 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := s)
    rw [mul_add, mul_add, mul_comm s a]
    omega
  omega

/-- If every `q_i` divides `1 + ∑ q`, the weight statistic `w(b)` of `q` is at most `n` and
`w(∑ q - b) = n - w(b)` for `b ≤ ∑ q`. -/
private theorem weightStatistic_symm {n : ℕ} (q : Fin n → ℕ)
    (hqd : ∀ i, q i ∣ 1 + ∑ k, q k) {b : ℕ} (hb : b ≤ ∑ k, q k) :
    b - ∑ i, q i * b / (1 + ∑ k, q k) ≤ n ∧
      (∑ k, q k - b) - ∑ i, q i * (∑ k, q k - b) / (1 + ∑ k, q k) =
        n - (b - ∑ i, q i * b / (1 + ∑ k, q k)) := by
  have hsum : ∑ i, q i * (∑ k, q k - b) / (1 + ∑ k, q k) +
      ∑ i, q i * b / (1 + ∑ k, q k) + n = ∑ k, q k := by
    have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
      floor_add_floor (hqd i) (show b < 1 + ∑ k, q k by omega)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at h
    rw [show 1 + ∑ k, q k - 1 - b = ∑ k, q k - b by omega] at h
    exact h
  have h1 := sum_mul_div_le q b
  have h2 := sum_mul_div_le q (∑ k, q k - b)
  omega

/-- Let `f = ∑_{b ≤ M} X^{e b}`, where `e b ≤ n` and `e (M - b) = n - e b` for `b ≤ M`, and
`e 0 = 0`. Then `f` has nonnegative coefficients and degree at most `n`, its coefficients are
symmetric about `n / 2`, and its constant term is at least `1`. -/
private theorem sum_X_pow_symmetric {M n : ℕ} (e : ℕ → ℕ)
    (he : ∀ b ≤ M, e b ≤ n ∧ e (M - b) = n - e b) (he0 : e 0 = 0) (f : Polynomial ℤ)
    (hf : f = ∑ b ∈ Finset.range (M + 1), Polynomial.X ^ e b) :
    (∀ k, 0 ≤ f.coeff k) ∧ f.natDegree ≤ n ∧ (∀ k ≤ n, f.coeff k = f.coeff (n - k)) ∧
      1 ≤ f.coeff 0 := by
  have hc : ∀ k, f.coeff k = ∑ b ∈ Finset.range (M + 1), if k = e b then (1 : ℤ) else 0 := by
    intro k
    rw [hf, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_X_pow]
  refine ⟨fun k => ?_, ?_, fun k hk => ?_, ?_⟩
  · rw [hc]
    exact Finset.sum_nonneg fun b _ => by split_ifs <;> norm_num
  · rw [hf]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun b hb => ?_
    exact (Polynomial.natDegree_X_pow_le _).trans
      (he b (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb))).1
  · rw [hc, hc, ← Finset.sum_range_reflect (fun b => if n - k = e b then (1 : ℤ) else 0)]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbM : b ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
    rw [show M + 1 - 1 - b = M - b by omega, (he b hbM).2]
    have := (he b hbM).1
    by_cases h : k = e b
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  · rw [hc]
    have := Finset.single_le_sum (f := fun b => if 0 = e b then (1 : ℤ) else 0)
      (fun b _ => by split_ifs <;> norm_num) (Finset.mem_range.2 (Nat.succ_pos M))
    simpa [he0] using this

/-- If every `q_i` divides `1 + ∑ q`, the `h*`-formula of `q` has nonnegative coefficients and
degree at most `n`, its coefficients are symmetric about `n / 2`, and its constant term is at
least `1`. -/
private theorem hStarFormula_symmetric {n : ℕ} (q : Fin n → ℕ)
    (hqd : ∀ i, q i ∣ 1 + ∑ k, q k) :
    (∀ k, 0 ≤ (hStarFormula (List.ofFn q)).coeff k) ∧
      (hStarFormula (List.ofFn q)).natDegree ≤ n ∧
      (∀ k ≤ n, (hStarFormula (List.ofFn q)).coeff k =
        (hStarFormula (List.ofFn q)).coeff (n - k)) ∧
      1 ≤ (hStarFormula (List.ofFn q)).coeff 0 :=
  sum_X_pow_symmetric (M := ∑ k, q k) (n := n)
    (fun b => b - ∑ i, q i * b / (1 + ∑ l, q l)) (fun b hb => weightStatistic_symm q hqd hb)
    (by simp) _ (hStarFormula_ofFn q)

/-! ### Products of symmetric unimodal polynomials -/

open MathlibExt.Combinatorics.Sequences in
/-- The coefficients of a unimodal integer polynomial form a unimodal sequence up to its
degree. -/
private theorem isUnimodal_coeff_of_isUnimodal {f : Polynomial ℤ} (hf : IsUnimodal f) :
    Unimodal.IsUnimodal (fun k => (f.coeff k : ℝ)) f.natDegree := by
  obtain ⟨t, ht, hinc, hdec⟩ := hf
  exact ⟨t, ht, fun i hi => Int.cast_le.2 (hinc i (i + 1) (by omega) hi),
    fun i hti hin => Int.cast_le.2 (hdec i (i + 1) hti (by omega) hin)⟩

open MathlibExt.Combinatorics.Sequences in
/-- An integer polynomial of degree `d` whose coefficients form a unimodal sequence up to `d` is
unimodal. -/
private theorem isUnimodal_of_isUnimodal_coeff {f : Polynomial ℤ} {d : ℕ}
    (hd : f.natDegree = d) (hf : Unimodal.IsUnimodal (fun k => (f.coeff k : ℝ)) d) :
    IsUnimodal f := by
  obtain ⟨t, ht, hinc, hdec⟩ := hf
  refine ⟨t, hd ▸ ht, fun i j hij hjt => ?_, fun i j hti hij hjd => ?_⟩
  · induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (by omega)).trans (Int.cast_le.1 (hinc j (by omega)))
  · induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      exact (Int.cast_le.1 (hdec j (by omega) (by omega))).trans (ih (by omega))

open MathlibExt.Combinatorics.Sequences in
/-- A product of two unimodal integer polynomials with nonnegative coefficients, symmetric about
`d / 2` and `e / 2` for bounds `d` and `e` on their degrees, and with nonzero constant terms, is
unimodal: this is `UnimodalProductsWanted.symmetric_unimodal_mul` over `ℝ`. -/
private theorem isUnimodal_mul {f g : Polynomial ℤ} {d e : ℕ} (hfd : f.natDegree ≤ d)
    (hge : g.natDegree ≤ e) (hf0 : ∀ k, 0 ≤ f.coeff k) (hg0 : ∀ k, 0 ≤ g.coeff k)
    (hfs : ∀ k ≤ d, f.coeff k = f.coeff (d - k)) (hgs : ∀ k ≤ e, g.coeff k = g.coeff (e - k))
    (hfc : f.coeff 0 ≠ 0) (hgc : g.coeff 0 ≠ 0) (hfu : IsUnimodal f) (hgu : IsUnimodal g) :
    IsUnimodal (f * g) := by
  -- The degrees are `d` and `e`: the top coefficients equal the constant terms.
  have hdeg : ∀ {h : Polynomial ℤ} {c : ℕ}, h.natDegree ≤ c →
      (∀ k ≤ c, h.coeff k = h.coeff (c - k)) → h.coeff 0 ≠ 0 → h.natDegree = c := by
    intro h c hc hs h0
    refine le_antisymm hc (Polynomial.le_natDegree_of_ne_zero ?_)
    rwa [← Nat.sub_zero c, ← hs 0 (Nat.zero_le c)]
  have hcoeff : ∀ h : Polynomial ℤ,
      (h.map (Int.castRingHom ℝ)).coeff = fun k => (h.coeff k : ℝ) :=
    fun h => funext fun k => by simp [Polynomial.coeff_map]
  obtain ⟨-, -, huni⟩ := UnimodalProductsWanted.symmetric_unimodal_mul
    (P := f.map (Int.castRingHom ℝ)) (Q := g.map (Int.castRingHom ℝ))
    (Polynomial.natDegree_map_le.trans hfd) (Polynomial.natDegree_map_le.trans hge)
    (fun k => by simp only [hcoeff]; exact_mod_cast hf0 k)
    (fun k => by simp only [hcoeff]; exact_mod_cast hg0 k)
    (fun k hk => by simp only [hcoeff]; exact_mod_cast hfs k hk)
    (fun k hk => by simp only [hcoeff]; exact_mod_cast hgs k hk)
    (by rw [hcoeff, ← hdeg hfd hfs hfc]; exact isUnimodal_coeff_of_isUnimodal hfu)
    (by rw [hcoeff, ← hdeg hge hgs hgc]; exact isUnimodal_coeff_of_isUnimodal hgu)
  rw [← Polynomial.map_mul, hcoeff] at huni
  refine isUnimodal_of_isUnimodal_coeff ?_ huni
  rw [Polynomial.natDegree_mul (fun h => hfc (by rw [h, Polynomial.coeff_zero]))
    (fun h => hgc (by rw [h, Polynomial.coeff_zero])), hdeg hfd hfs hfc, hdeg hge hgs hgc]

/-! ### The main theorem -/

/-- **Affine free sums of weighted simplices at the negative weight vertex preserve reflexivity,
IDP and $h^\ast$-unimodality.** Let $q = (q_1, \dots, q_n)$ and $p = (p_1, \dots, p_m)$ be tuples
of natural numbers, let $\Delta_{(1,q)} \subseteq \mathbb{R}^n$ and
$\Delta_{(1,p)} \subseteq \mathbb{R}^m$ be the weighted projective space simplices of $q$ and $p$,
and let $v_0 = -\sum_{i=1}^m p_i e_i$ be the negative weight vertex of $\Delta_{(1,p)}$, where
$e_1, \dots, e_m$ is the standard basis of $\mathbb{R}^m$. Let
$\Delta_{(1,q)} \ast_{v_0} \Delta_{(1,p)} \subseteq \mathbb{R}^n \times \mathbb{R}^m$ be the
affine free sum, the convex hull of
$(\Delta_{(1,q)} \times \{0\}) \cup (\{0\} \times (\Delta_{(1,p)} - v_0))$. If $\Delta_{(1,q)}$
and $\Delta_{(1,p)}$ are both reflexive, both have the integer decomposition property and are
both $h^*$-unimodal, then $\Delta_{(1,q)} \ast_{v_0} \Delta_{(1,p)}$ is reflexive, has the
integer decomposition property and is $h^*$-unimodal.

Lattice points of $\mathbb{R}^n \times \mathbb{R}^m$ are the points of
$\mathbb{Z}^n \times \mathbb{Z}^m$.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 2. -/
public theorem affineFreeSum_reflexive_idp_hStarUnimodal {n m : ℕ}
    (q : Fin n → ℕ) (p : Fin m → ℕ)
    (hqRef : IsReflexive (weightedSimplex q)) (hpRef : IsReflexive (weightedSimplex p))
    (hqIDP : HasIDP (weightedSimplex q)) (hpIDP : HasIDP (weightedSimplex p))
    (hqUni : IsHStarUnimodal (weightedSimplex q))
    (hpUni : IsHStarUnimodal (weightedSimplex p)) :
    IsReflexive (affineFreeSum (weightedSimplex q) (weightedSimplex p)
      (negativeWeightVertex p)) ∧
    HasIDP (affineFreeSum (weightedSimplex q) (weightedSimplex p)
      (negativeWeightVertex p)) ∧
    IsHStarUnimodal (affineFreeSum (weightedSimplex q) (weightedSimplex p)
      (negativeWeightVertex p)) := by
  have hq := one_le_of_isReflexive_weightedSimplex hqRef
  have hp := one_le_of_isReflexive_weightedSimplex hpRef
  have hqd := (reflexive_iff_weight_dvd q hq).1 hqRef
  have hpd := (reflexive_iff_weight_dvd p hp).1 hpRef
  refine ⟨isReflexive_fs q p hq hp hqd hpd, hasIDP_fs q p hq hqd hqIDP hpIDP, ?_⟩
  -- The given `h*`-polynomials are the explicit `h*`-formulas.
  obtain ⟨fq, hfq, hfqU⟩ := hqUni
  obtain ⟨fp, hfp, hfpU⟩ := hpUni
  obtain rfl : fq = hStarFormula (List.ofFn q) :=
    Polynomial.coe_inj.1 (hfq.symm.trans (isHStarPolynomial_ws q hq))
  obtain rfl : fp = hStarFormula (List.ofFn p) :=
    Polynomial.coe_inj.1 (hfp.symm.trans (isHStarPolynomial_ws p hp))
  obtain ⟨hq0, hqdeg, hqs, hqc⟩ := hStarFormula_symmetric q hqd
  obtain ⟨hp0, hpdeg, hps, hpc⟩ := hStarFormula_symmetric p hpd
  refine ⟨_, ?_, isUnimodal_mul hqdeg hpdeg hq0 hp0 hqs hps (by omega) (by omega) hfqU hfpU⟩
  -- The free sum has the Ehrhart function of `Δ_(1,r)`, whose `h*`-formula is the product.
  have hr : ∀ k, 1 ≤ fsWeights q p k := by
    intro k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa [fsWeights] using hq i
    · simp only [fsWeights, Fin.append_right]
      exact Nat.mul_pos (by omega) (hp j)
  have h := isHStarPolynomial_ws (fsWeights q p) hr
  rw [hStarFormula_fsWeights q p hq hqd] at h
  unfold IsHStarPolynomial at h ⊢
  have hfun : (fun t => (ehrhart (affineFreeSum (weightedSimplex q) (weightedSimplex p)
      (negativeWeightVertex p)) t : ℤ)) =
      fun t => (ehrhart (weightedSimplex (fsWeights q p)) t : ℤ) :=
    funext fun t => by rw [ehrhart_fs]
  rw [hfun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  simpa only [Fintype.card_fin] using h

end MetaMathlibExt
