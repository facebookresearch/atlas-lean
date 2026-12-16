/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Extr
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Group
import MathlibExt.Analysis.Convex.LinearProgrammingSlackness

/-!
# Optimality, unboundedness and pivot criteria of the simplex method

For the standard-form linear program of maximizing `c ⬝ᵥ x` subject to `A *ᵥ x = b` and `0 ≤ x`,
a basis is an embedding `B : Fin m ↪ Fin n` of `m` columns whose square submatrix
`A.submatrix id B` is invertible. At a feasible basis, with basic solution `x^B`, dual vector
`y = (A_Bᵀ)⁻¹ c_B` and reduced costs `c - Aᵀ *ᵥ y`:

* nonpositive reduced costs on the nonbasic columns make `x^B` optimal, and `y` optimal for the
  dual program of minimizing `b ⬝ᵥ u` subject to `c ≤ Aᵀ *ᵥ u`, with equal values;
* a nonbasic column with positive reduced cost whose coordinates `d = A_B⁻¹ A_j` in the basis are
  nonpositive gives a feasible ray along which the objective tends to `+∞`;
* a pivot on a nonbasic column with positive reduced cost, the leaving column being chosen by the
  ratio test, gives a feasible basis whose objective value is the old one plus the step `θ ≥ 0`
  times the reduced cost.

The simplex-dictionary notions (basis, basic solution, reduced costs, pivot column, ratio test)
are written out as formulas on Mathlib's matrices.

## Main results

* `simplex_optimality_unboundedness_improvement_criteria`: the three criteria.

## Implementation notes

The objective of a solution `x` of `A *ᵥ x = b` is `b ⬝ᵥ y` plus the dot product of the reduced
costs with `x` (`LPDuality.dualityGap_eq_slackProducts`), and the reduced costs vanish on the
basic columns. The basis after the pivot is `B.setValue i j`. Its matrix is `A_B` times the
identity matrix with column `i` replaced by `d`, whose determinant is `d_i`
(`Matrix.cramer_one`), and its basic solution is the point of the ray at `t = θ`: the only
solution of `A *ᵥ x = b` that vanishes off its columns.

## References

* D. Bertsimas, lecture slides for *Introduction to Mathematical Programming* (MIT
  15.081J/6.251J), MIT OpenCourseWare, Fall 2009,
  https://ocw.mit.edu/courses/6-251j-introduction-to-mathematical-programming-fall-2009/:
  Lectures 3, 4, 5, 6 and 8 (stated for minimization, with a constraint matrix whose rows are
  linearly independent).
-/

public section

namespace MathlibExt.Analysis.Convex.LPSimplex

open Matrix Filter

variable {m n : ℕ}

/-- The dot product with a vector that extends `g` by zero off the image of `B`. -/
private theorem dotProduct_extend_zero (B : Fin m ↪ Fin n) (v : Fin n → ℝ) (g : Fin m → ℝ) :
    v ⬝ᵥ Function.extend B g 0 = (fun r => v (B r)) ⬝ᵥ g := by
  classical
  simp only [dotProduct]
  rw [← Finset.sum_add_sum_compl (Finset.univ.map B), Finset.sum_map,
    Finset.sum_eq_zero (s := (Finset.univ.map B)ᶜ), add_zero]
  · exact Finset.sum_congr rfl fun r _ => by simp [B.injective.extend_apply]
  · intro k hk
    have hk' : ¬∃ r, B r = k := by simpa using hk
    simp [Function.extend_apply' _ _ _ hk']

/-- `A` applied to a vector that extends `g` by zero off the image of `B` is `A_B` applied
to `g`. -/
private theorem mulVec_extend_zero (A : Matrix (Fin m) (Fin n) ℝ) (B : Fin m ↪ Fin n)
    (g : Fin m → ℝ) : A *ᵥ Function.extend B g 0 = A.submatrix id B *ᵥ g := by
  ext row
  exact dotProduct_extend_zero B (fun k => A row k) g

/-- Extending a nonnegative vector by a nonnegative one gives a nonnegative vector. -/
private theorem extend_nonneg (B : Fin m ↪ Fin n) {g : Fin m → ℝ} {e : Fin n → ℝ}
    (hg : 0 ≤ g) (he : 0 ≤ e) : 0 ≤ Function.extend B g e := by
  intro k
  by_cases hk : ∃ r, B r = k
  · obtain ⟨r, rfl⟩ := hk
    simpa [B.injective.extend_apply] using hg r
  · simpa [Function.extend_apply' _ _ _ hk] using he k

/-- Off the image of `B`, extending by `Pi.single j t` adds `Pi.single j t`. -/
private theorem extend_single (B : Fin m ↪ Fin n) (g : Fin m → ℝ) {j : Fin n}
    (hj : ∀ r, B r ≠ j) (t : ℝ) :
    Function.extend B g (Pi.single j t) = Function.extend B g 0 + Pi.single j t := by
  ext k
  by_cases hk : ∃ r, B r = k
  · obtain ⟨r, rfl⟩ := hk
    simp [B.injective.extend_apply, hj r]
  · simp [Function.extend_apply' _ _ _ hk]

/-- Weak duality for the standard-form program and its dual with free variables: if
`A *ᵥ x = b`, `0 ≤ x` and `c ≤ Aᵀ *ᵥ u`, then `c ⬝ᵥ x ≤ b ⬝ᵥ u`. -/
private theorem dotProduct_le_of_feasible {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {c x : Fin n → ℝ} {u : Fin m → ℝ} (hx : A *ᵥ x = b) (hx0 : 0 ≤ x) (hu : c ≤ Aᵀ *ᵥ u) :
    c ⬝ᵥ x ≤ b ⬝ᵥ u := by
  have h := LPDuality.dualityGap_eq_slackProducts A b u c x
  rw [hx, sub_self, dotProduct_zero, zero_add] at h
  have h0 : 0 ≤ x ⬝ᵥ (Aᵀ *ᵥ u - c) := dotProduct_nonneg_of_nonneg hx0 (sub_nonneg.2 hu)
  linarith

/-- **Simplex optimality, unboundedness, and improvement criteria.** Let $A$ be a real
$m\times n$ matrix, let $b\in\mathbb{R}^m$ and $c\in\mathbb{R}^n$, let
$P=\{x\in\mathbb{R}^n : Ax=b,\ x\ge 0\}$ be the feasible set of the program of maximizing
$c^\top x$ over $P$, and let $D=\{u\in\mathbb{R}^m : A^\top u\ge c\}$, with $u$ of any sign, be
the feasible set of its dual program of minimizing $b^\top u$ over $D$; inequalities between
vectors are componentwise. The basis is an injective map $B$ from the positions
$0,\dots,m-1$ to the columns of $A$; its image, a set of $m$ columns, is also written $B$, and
$N$ is the complementary set of nonbasic columns. The $m\times m$ matrix $A_B$, whose column $r$
is column $B(r)$ of $A$, is invertible, and the basis is feasible: $\bar b=A_B^{-1}b\ge 0$.
Vectors in $\mathbb{R}^m$ are indexed by positions, position $r$ standing for the basic column
$B(r)$. Let $x^B\in\mathbb{R}^n$ be the basic solution, with $x^B_{B(r)}=\bar b_r$ for every
position $r$ and $x^B_k=0$ for $k\in N$; let $y=(A_B^\top)^{-1}c_B$, where $c_B=(c_{B(r)})_r$;
let $\bar c=c-A^\top y$, the reduced costs, so that $\bar c_N=c_N-A_N^\top y$; and for a column
$j$ let $d=A_B^{-1}A_j$, where $A_j$ is column $j$ of $A$. Then:

1. If $\bar c_j\le 0$ for all $j\in N$, then $x^B\in P$ and $c^\top x\le c^\top x^B$ for all
   $x\in P$; $y\in D$ and $b^\top y\le b^\top u$ for all $u\in D$; and $c^\top x^B=b^\top y$.
2. If $j\in N$ has $\bar c_j>0$ and $d\le 0$, let $x(t)\in\mathbb{R}^n$ have
   $x(t)_{B(r)}=\bar b_r-t\,d_r$ for every position $r$, $x(t)_j=t$, and $x(t)_k=0$ for
   $k\in N\setminus\{j\}$. Then $x(t)\in P$ and $c^\top x(t)=c^\top x^B+t\,\bar c_j$ for every
   real $t\ge 0$, and $c^\top x(t)\to+\infty$ as $t\to+\infty$.
3. If $j\in N$ has $\bar c_j>0$, and the position $i$ has $d_i>0$ and
   $\bar b_i/d_i\le\bar b_k/d_k$ for every position $k$ with $d_k>0$, so that
   $\theta=\bar b_i/d_i$ is the minimum of $\bar b_k/d_k$ over the positions $k$ with $d_k>0$,
   then there is an injective map $B'$ with $B'(i)=j$ and $B'(k)=B(k)$ for $k\ne i$, whose image
   is $(B\setminus\{B(i)\})\cup\{j\}$, such that $A_{B'}$ is invertible and
   $A_{B'}^{-1}b\ge 0$, and whose basic solution $x^{B'}$, defined as for $B$, satisfies
   $c^\top x^{B'}=c^\top x^B+\theta\,\bar c_j$ and $c^\top x^B\le c^\top x^{B'}$, with
   $c^\top x^B<c^\top x^{B'}$ if $\theta>0$, and also if $B$ is nondegenerate: $\bar b_r>0$ for
   every position $r$.

Source: D. Bertsimas, lecture slides for *Introduction to Mathematical Programming* (MIT
15.081J/6.251J), MIT OpenCourseWare, Fall 2009, the version read: Lecture 3, Slide 2 (standard
form and basic solutions), Lecture 4, Slides 9–10 (basic directions, reduced costs and the
optimality criterion), Lecture 5, Slides 5–8 (the change $\theta\,\bar c_j$ of the objective
along a basic direction, unboundedness when the direction stays nonnegative, and the ratio test),
Lecture 6, Slides 2–3 (one iteration: the new basis and its basic solution) and Lecture 8,
Slides 7–9 (weak duality, and $c_B^\top A_B^{-1}$ as an optimal dual solution of equal cost). The
slides minimize $c^\top x$, so their reduced costs and directions have the opposite signs; this
theorem is the maximization form, obtained by replacing $c$ with $-c$ (derived here). The slides
also assume that the rows of $A$ are linearly independent (Lecture 3, Slide 2); this theorem does
not, and the statement without that assumption is derived here. -/
theorem simplex_optimality_unboundedness_improvement_criteria
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (B : Fin m ↪ Fin n) (hB : IsUnit (A.submatrix id B).det)
    (hfeas : 0 ≤ (A.submatrix id B)⁻¹ *ᵥ b) :
    let P : Set (Fin n → ℝ) := {x | A *ᵥ x = b ∧ 0 ≤ x}
    let D : Set (Fin m → ℝ) := {u | c ≤ Aᵀ *ᵥ u}
    let basis := Finset.univ.map B
    let N := basisᶜ
    let M := A.submatrix id B
    let bbar := M⁻¹ *ᵥ b
    let xB : Fin n → ℝ := Function.extend B bbar 0
    let y := (Mᵀ)⁻¹ *ᵥ fun r => c (B r)
    let cbar := c - Aᵀ *ᵥ y
    let d : Fin n → Fin m → ℝ := fun j => M⁻¹ *ᵥ fun k => A k j
    ((∀ j ∈ N, cbar j ≤ 0) →
      (xB ∈ P ∧ IsMaxOn (fun x => c ⬝ᵥ x) P xB) ∧ (y ∈ D ∧ IsMinOn (fun u => b ⬝ᵥ u) D y) ∧
        c ⬝ᵥ xB = b ⬝ᵥ y) ∧
    (∀ j ∈ N, 0 < cbar j → d j ≤ 0 →
      let x : ℝ → Fin n → ℝ := fun t => Function.extend B (bbar - t • d j) (Pi.single j t)
      (∀ t : ℝ, 0 ≤ t → x t ∈ P ∧ c ⬝ᵥ x t = c ⬝ᵥ xB + t * cbar j) ∧
        Tendsto (fun t => c ⬝ᵥ x t) atTop atTop) ∧
    (∀ j ∈ N, 0 < cbar j → ∀ i : Fin m, 0 < d j i →
      (∀ k : Fin m, 0 < d j k → bbar i / d j i ≤ bbar k / d j k) →
      let θ := bbar i / d j i
      ∃ B' : Fin m ↪ Fin n,
        let M' := A.submatrix id B'
        let xB' : Fin n → ℝ := Function.extend B' (M'⁻¹ *ᵥ b) 0
        B' i = j ∧ (∀ k : Fin m, k ≠ i → B' k = B k) ∧
          Finset.univ.map B' = insert j (basis.erase (B i)) ∧
          IsUnit M'.det ∧ 0 ≤ M'⁻¹ *ᵥ b ∧
          c ⬝ᵥ xB' = c ⬝ᵥ xB + θ * cbar j ∧ c ⬝ᵥ xB ≤ c ⬝ᵥ xB' ∧
          (0 < θ → c ⬝ᵥ xB < c ⬝ᵥ xB') ∧
          ((∀ k : Fin m, 0 < bbar k) → c ⬝ᵥ xB < c ⬝ᵥ xB')) := by
  intro P D basis N M bbar xB y cbar d
  have hMinv : M * M⁻¹ = 1 := mul_nonsing_inv M hB
  have hMTinv : Mᵀ * (Mᵀ)⁻¹ = 1 := mul_nonsing_inv Mᵀ (isUnit_det_transpose M hB)
  -- The reduced costs vanish on the basic columns.
  have hcbarB : ∀ r, cbar (B r) = 0 := by
    intro r
    have h : (Aᵀ *ᵥ y) (B r) = (Mᵀ *ᵥ y) r := rfl
    have h' : Mᵀ *ᵥ y = fun r => c (B r) := by
      simp only [y, mulVec_mulVec, hMTinv, one_mulVec]
    simp only [cbar, Pi.sub_apply, h, h', sub_self]
  -- The objective of a solution of `A *ᵥ x = b`, through the dual vector and reduced costs.
  have hobj : ∀ x : Fin n → ℝ, A *ᵥ x = b → c ⬝ᵥ x = b ⬝ᵥ y + cbar ⬝ᵥ x := by
    intro x hx
    have h := LPDuality.dualityGap_eq_slackProducts A b y c x
    have hneg : Aᵀ *ᵥ y - c = -cbar := by simp only [cbar, neg_sub]
    rw [hx, sub_self, dotProduct_zero, zero_add, hneg, dotProduct_neg] at h
    rw [dotProduct_comm cbar x]
    linarith
  have hxB : A *ᵥ xB = b := by
    simp only [xB, mulVec_extend_zero, bbar, mulVec_mulVec]
    rw [show A.submatrix id B = M from rfl, hMinv, one_mulVec]
  have hxB0 : 0 ≤ xB := extend_nonneg B hfeas le_rfl
  have hval : c ⬝ᵥ xB = b ⬝ᵥ y := by
    have h0 : (fun r => cbar (B r)) = 0 := funext hcbarB
    rw [hobj xB hxB, dotProduct_extend_zero, h0, zero_dotProduct, add_zero]
  have hjB : ∀ j ∈ N, ∀ r, B r ≠ j := by
    intro j hj r h
    exact Finset.mem_compl.1 hj (h ▸ Finset.mem_map_of_mem B (Finset.mem_univ r))
  have hMd : ∀ j, M *ᵥ d j = fun k => A k j := by
    intro j
    simp only [d, mulVec_mulVec, hMinv, one_mulVec]
  -- The ray through the basic solution in the direction of a nonbasic column.
  have hray : ∀ j ∈ N, ∀ t : ℝ,
      A *ᵥ Function.extend B (bbar - t • d j) (Pi.single j t) = b ∧
        c ⬝ᵥ Function.extend B (bbar - t • d j) (Pi.single j t) = c ⬝ᵥ xB + t * cbar j := by
    intro j hj t
    have hsplit := extend_single B (bbar - t • d j) (hjB j hj) t
    have hA : A *ᵥ Function.extend B (bbar - t • d j) (Pi.single j t) = b := by
      rw [hsplit, mulVec_add, mulVec_extend_zero, mulVec_sub, mulVec_smul]
      rw [show A.submatrix id B = M from rfl, hMd j]
      ext row
      simp only [bbar, mulVec_mulVec, hMinv, one_mulVec, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, mulVec, dotProduct_single]
      ring
    refine ⟨hA, ?_⟩
    have h0 : (fun r => cbar (B r)) = 0 := funext hcbarB
    rw [hobj _ hA, ← hval, hsplit, dotProduct_add, dotProduct_extend_zero B cbar, h0,
      zero_dotProduct, zero_add, dotProduct_single]
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- The optimality criterion.
    intro hopt
    have hcbar : ∀ k, cbar k ≤ 0 := by
      intro k
      by_cases hk : k ∈ basis
      · obtain ⟨r, -, rfl⟩ := Finset.mem_map.1 hk
        exact (hcbarB r).le
      · exact hopt k (Finset.mem_compl.2 hk)
    have hyD : c ≤ Aᵀ *ᵥ y := by
      intro k
      have h := hcbar k
      simp only [cbar, Pi.sub_apply] at h
      linarith
    refine ⟨⟨⟨hxB, hxB0⟩, ?_⟩, ⟨hyD, ?_⟩, hval⟩
    · rw [isMaxOn_iff]
      rintro x ⟨hx, hx0⟩
      rw [hval]
      exact dotProduct_le_of_feasible hx hx0 hyD
    · rw [isMinOn_iff]
      intro u hu
      rw [← hval]
      exact dotProduct_le_of_feasible hxB hxB0 hu
  · -- The unboundedness criterion.
    intro j hj hcj hdj x
    refine ⟨fun t ht => ⟨⟨(hray j hj t).1, ?_⟩, (hray j hj t).2⟩, ?_⟩
    · refine extend_nonneg B (fun r => ?_) (Pi.single_nonneg.2 ht)
      have hbr : 0 ≤ bbar r := hfeas r
      have hdr : d j r ≤ 0 := hdj r
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_nonneg]
      nlinarith [mul_nonneg ht (neg_nonneg.2 hdr)]
    · have h : (fun t => c ⬝ᵥ x t) = fun t => c ⬝ᵥ xB + t * cbar j :=
        funext fun t => (hray j hj t).2
      rw [h]
      exact tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const hcj)
  · -- The pivot.
    intro j hj hcj i hdi hmin θ
    have hθ0 : 0 ≤ θ := div_nonneg (hfeas i) hdi.le
    let B' : Fin m ↪ Fin n := B.setValue i j
    have hB'i : B' i = j := Function.Embedding.setValue_eq B i j
    have hB'k : ∀ k, k ≠ i → B' k = B k := fun k hk =>
      Function.Embedding.setValue_eq_of_ne hk (hjB j hj k)
    refine ⟨B', ?_⟩
    intro M' xB'
    -- The point of the ray at `θ`.
    let z := Function.extend B (bbar - θ • d j) (Pi.single j θ)
    have hg : 0 ≤ bbar - θ • d j := by
      intro r
      have hbr : 0 ≤ bbar r := hfeas r
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_nonneg]
      rcases lt_or_ge 0 (d j r) with hr | hr
      · exact (le_div_iff₀ hr).1 (hmin r hr)
      · nlinarith [mul_nonneg hθ0 (neg_nonneg.2 hr)]
    have hz0 : 0 ≤ z := extend_nonneg B hg (Pi.single_nonneg.2 hθ0)
    have hzBi : z (B i) = 0 := by
      simp only [z, B.injective.extend_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, θ]
      rw [div_mul_cancel₀ _ hdi.ne', sub_self]
    have hzsupp : ∀ k, (¬∃ r, B' r = k) → z k = 0 := by
      intro k hk
      by_cases hkB : ∃ r, B r = k
      · obtain ⟨r, rfl⟩ := hkB
        by_cases hr : r = i
        · rw [hr, hzBi]
        · exact absurd ⟨r, hB'k r hr⟩ hk
      · have hkj : k ≠ j := fun h => hk ⟨i, hB'i.trans h.symm⟩
        simp [z, Function.extend_apply' _ _ _ hkB, hkj]
    have hzext : Function.extend B' (fun r => z (B' r)) 0 = z := by
      ext k
      by_cases hk : ∃ r, B' r = k
      · obtain ⟨r, rfl⟩ := hk
        exact B'.injective.extend_apply _ _ r
      · rw [Function.extend_apply' _ _ _ hk, hzsupp k hk, Pi.zero_apply]
    -- The basis matrix after the pivot.
    have hM' : M' = M * (1 : Matrix (Fin m) (Fin m) ℝ).updateCol i (d j) := by
      rw [mul_updateCol, Matrix.mul_one, hMd j]
      ext row r
      by_cases hr : r = i
      · subst hr
        simp [M', hB'i]
      · simp [M', M, hr, hB'k r hr]
    have hdet : M'.det = M.det * d j i := by
      rw [hM', det_mul, ← cramer_apply, cramer_one, one_apply_eq_self]
    have hM'unit : IsUnit M'.det := by
      rw [hdet]
      exact hB.mul (isUnit_iff_ne_zero.2 hdi.ne')
    have hM'z : M' *ᵥ (fun r => z (B' r)) = b := by
      rw [show M' = A.submatrix id B' from rfl, ← mulVec_extend_zero, hzext]
      exact (hray j hj θ).1
    have hbbar' : M'⁻¹ *ᵥ b = fun r => z (B' r) := by
      rw [← hM'z, mulVec_mulVec, nonsing_inv_mul _ hM'unit, one_mulVec]
    have hxB' : xB' = z := by
      simp only [xB', hbbar', hzext]
    have hobj' : c ⬝ᵥ xB' = c ⬝ᵥ xB + θ * cbar j := by
      rw [hxB']
      exact (hray j hj θ).2
    refine ⟨hB'i, hB'k, ?_, hM'unit, ?_, hobj', ?_, ?_, ?_⟩
    · ext k
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase,
        basis]
      constructor
      · rintro ⟨r, rfl⟩
        by_cases hr : r = i
        · left
          rw [hr, hB'i]
        · right
          rw [hB'k r hr]
          exact ⟨fun h => hr (B.injective h), r, rfl⟩
      · rintro (rfl | ⟨hne, r, rfl⟩)
        · exact ⟨i, hB'i⟩
        · have hr : r ≠ i := fun h => hne (h ▸ rfl)
          exact ⟨r, hB'k r hr⟩
    · rw [hbbar']
      exact fun r => hz0 (B' r)
    · rw [hobj']
      linarith [mul_nonneg hθ0 hcj.le]
    · intro hθ
      rw [hobj']
      linarith [mul_pos hθ hcj]
    · intro hnd
      have hθ : 0 < θ := div_pos (hnd i) hdi
      rw [hobj']
      linarith [mul_pos hθ hcj]

end MathlibExt.Analysis.Convex.LPSimplex
