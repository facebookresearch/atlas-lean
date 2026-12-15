/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.InnerProductSpace.CourantFischer
public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A one-sided expander mixing bound from the second adjacency eigenvalue

For a real symmetric matrix `A` with constant row sums `d` whose second largest eigenvalue is at
most `μ < d`, the quadratic form satisfies `xᵀ A x ≤ μ xᵀ x` on the vectors orthogonal to the
constants (`dotProduct_mulVec_le_of_eigenvalues₀`). The proof applies the max–min form of the
Courant–Fischer principle (`MathlibExt.Analysis.InnerProductSpace.CourantFischer`) to the plane
spanned by the constant vector and `x`.

For a `d`-regular graph on `n` vertices this gives, for every vertex set `U`, the bound
`e(U, U) ≤ d |U|² / n + μ |U|` on the number of ordered pairs of adjacent vertices of `U`
(`card_interedges_le_of_eigenvalues₀`). It implies the lemma of Alon and Chung (a set `U` whose
induced average degree is at least `κ d` has `|U| ≥ (κ - μ / d) n`), which Dinur, Evra, Livne,
Lubotzky and Mozes use for expander codes (Lemma 2.10 there), and replaces it here.

`IsSpectralExpander` and `expander_mixing_lemma` (in `SpectralExpander.lean`) do not apply to
bipartite graphs: they bound `‖A x‖` for every `x` orthogonal to the constants, while a
`d`-regular bipartite graph has the eigenvalue `-d`, whose eigenvector (`1` on one side, `-1` on
the other) is orthogonal to the constants. The bound here only uses the second largest
eigenvalue, so it holds for bipartite Ramanujan graphs. The edge count is
`card_interedges_eq_indicator_dotProduct` from the same file.

## References

* N. Alon and F. R. K. Chung, *Explicit construction of linear sized tolerant networks*,
  Discrete Math. 72 (1988), 15–19, Lemma 2.3.
* I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good locally testable codes*,
  arXiv:2207.11929, Lemma 2.10.
-/

namespace MathlibExt.Combinatorics.SpectralExpander

open Finset Matrix MathlibExt.Analysis.InnerProductSpace.CourantFischer
open EndpointMapMultigraph (indicator)

variable {n : ℕ}

private theorem rayleighForm_toEuclideanLin_toLp (A : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin n → ℝ) :
    rayleighForm (Matrix.toEuclideanLin A) (WithLp.toLp 2 z) = z ⬝ᵥ (A *ᵥ z) := by
  simp [rayleighForm, Matrix.toEuclideanLin, dotProduct, PiLp.inner_apply]

private theorem norm_toLp_sq (z : Fin n → ℝ) :
    ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))‖ ^ 2 = z ⬝ᵥ z := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [dotProduct, sq]

/-- **One-sided spectral bound for symmetric matrices with constant row sums.** Let $n \ge 2$,
$d, \mu \in \mathbb{R}$ with $\mu < d$, and $A$ a real symmetric $n \times n$ matrix with
$A \mathbf{1} = d \mathbf{1}$, where $\mathbf{1}$ is the all-ones vector, whose eigenvalues
$\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_n$, listed with multiplicity, satisfy
$\lambda_2 \le \mu$. Then $x^{\mathsf{T}} A x \le \mu\, x^{\mathsf{T}} x$ for every
$x \in \mathbb{R}^n$ with $\sum_{i} x_i = 0$. -/
theorem dotProduct_mulVec_le_of_eigenvalues₀ {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {d μ : ℝ} (hrow : A *ᵥ (1 : Fin n → ℝ) = d • (1 : Fin n → ℝ))
    (hμd : μ < d) (h1 : 1 < n) (hev : hA.eigenvalues₀ ⟨1, by simpa using h1⟩ ≤ μ)
    (x : Fin n → ℝ) (hx : ∑ i, x i = 0) :
    x ⬝ᵥ (A *ᵥ x) ≤ μ * (x ⬝ᵥ x) := by
  by_contra hcon
  push Not at hcon
  have hAt : Aᵀ = A := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hA
  have hT : (Matrix.toEuclideanLin A).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) :=
    finrank_euclideanSpace
  have hk : 1 < Fintype.card (Fin n) := by simpa using h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hx1 : x ⬝ᵥ (1 : Fin n → ℝ) = 0 := by simpa [dotProduct] using hx
  have h1x : (1 : Fin n → ℝ) ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact hx1
  have h11 : (1 : Fin n → ℝ) ⬝ᵥ (1 : Fin n → ℝ) = n := by simp [dotProduct]
  have h1Ax : (1 : Fin n → ℝ) ⬝ᵥ (A *ᵥ x) = 0 := by
    rw [dotProduct_mulVec, ← hAt, vecMul_transpose, hrow, smul_dotProduct, h1x, smul_zero]
  have hxne : x ≠ 0 := by
    rintro rfl
    simp at hcon
  -- the plane spanned by the constants and `x` has dimension two
  set o : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 1 with ho
  set u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x with hu
  have hli : LinearIndependent ℝ ![o, u] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h := congrArg (WithLp.ofLp (p := 2)) hst
    simp only [ho, hu, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero] at h
    have hs : s = 0 := by
      have := congrArg (fun v => v ⬝ᵥ (1 : Fin n → ℝ)) h
      simp only [add_dotProduct, smul_dotProduct, h11, hx1, smul_eq_mul, mul_zero, add_zero,
        zero_dotProduct] at this
      rcases mul_eq_zero.mp this with h0 | h0
      · exact h0
      · exact absurd h0 hn0.ne'
    subst hs
    simp only [zero_smul, zero_add, smul_eq_zero] at h
    exact ⟨rfl, h.resolve_right hxne⟩
  set U := Submodule.span ℝ (Set.range ![o, u]) with hU
  have hUdim : Module.finrank ℝ U = 1 + 1 := by
    rw [hU, finrank_span_eq_card hli]; simp
  -- Courant–Fischer gives a unit vector of the plane with Rayleigh quotient at most `λ₁`
  obtain ⟨y, hyU, hy1, hyR⟩ := exists_unit_le_of_submodule hT hn hk U hUdim
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hyU
  set z : Fin n → ℝ := c 0 • (1 : Fin n → ℝ) + c 1 • x with hz
  have hyz : ∑ i, c i • ![o, u] i = WithLp.toLp 2 z := by
    simp [Fin.sum_univ_two, ho, hu, hz]
  rw [hyz] at hy1 hyR
  rw [rayleighForm_toEuclideanLin_toLp] at hyR
  have hnorm := norm_toLp_sq z
  rw [hy1] at hnorm
  have hzz : z ⬝ᵥ z = c 0 ^ 2 * n + c 1 ^ 2 * (x ⬝ᵥ x) := by
    simp only [hz, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h11, hx1,
      h1x, smul_eq_mul]
    ring
  have hzAz : z ⬝ᵥ (A *ᵥ z) = c 0 ^ 2 * (d * n) + c 1 ^ 2 * (x ⬝ᵥ (A *ᵥ x)) := by
    simp only [hz, mulVec_add, mulVec_smul, hrow, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, h11, hx1, h1Ax, smul_eq_mul]
    ring
  -- but every unit vector of the plane has Rayleigh quotient above `μ`
  have hev' : z ⬝ᵥ (A *ᵥ z) ≤ μ := hyR.trans hev
  rw [hzAz] at hev'
  rw [hzz] at hnorm
  have ha : 0 ≤ c 0 ^ 2 * n * (d - μ) := by
    have : 0 ≤ d - μ := by linarith
    positivity
  have hb : 0 ≤ c 1 ^ 2 * (x ⬝ᵥ (A *ᵥ x) - μ * (x ⬝ᵥ x)) := by
    have : 0 ≤ x ⬝ᵥ (A *ᵥ x) - μ * (x ⬝ᵥ x) := by linarith
    positivity
  have hsum : c 0 ^ 2 * n * (d - μ) + c 1 ^ 2 * (x ⬝ᵥ (A *ᵥ x) - μ * (x ⬝ᵥ x)) ≤ 0 := by
    have hμ1 : μ * (c 0 ^ 2 * n + c 1 ^ 2 * (x ⬝ᵥ x)) = μ := by rw [← hnorm]; ring
    have key : c 0 ^ 2 * n * (d - μ) + c 1 ^ 2 * (x ⬝ᵥ (A *ᵥ x) - μ * (x ⬝ᵥ x)) =
        (c 0 ^ 2 * (d * n) + c 1 ^ 2 * (x ⬝ᵥ (A *ᵥ x))) -
          μ * (c 0 ^ 2 * n + c 1 ^ 2 * (x ⬝ᵥ x)) := by ring
    rw [key, hμ1]; linarith
  have ha0 : c 0 ^ 2 * n * (d - μ) = 0 := by linarith
  have hb0 : c 1 ^ 2 * (x ⬝ᵥ (A *ᵥ x) - μ * (x ⬝ᵥ x)) = 0 := by linarith
  have hc0 : c 0 ^ 2 = 0 := by
    rcases mul_eq_zero.mp ha0 with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact h'
      · exact absurd h' hn0.ne'
    · linarith
  have hc1 : c 1 ^ 2 = 0 := by
    rcases mul_eq_zero.mp hb0 with h | h
    · exact h
    · linarith
  rw [hc0, hc1] at hnorm
  norm_num at hnorm

/-- **One-sided expander mixing bound.** Let $n \ge 2$, $d \in \mathbb{N}$, $\mu \ge 0$, and $G$ a
$d$-regular simple graph on $n$ vertices whose real adjacency matrix has eigenvalues
$\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_n$, listed with multiplicity, with
$\lambda_2 \le \mu$. Then for every set $U$ of vertices, the number of ordered pairs
$(u, v) \in U \times U$ of adjacent vertices is at most
$d \lvert U \rvert^2 / n + \mu \lvert U \rvert$.

Source: after Lemma 2.3 of N. Alon and F. R. K. Chung, *Explicit construction of linear sized
tolerant networks*, Discrete Math. 72 (1988), 15–19, and Lemma 2.10 of I. Dinur, S. Evra,
R. Livne, A. Lubotzky and S. Mozes, *Good locally testable codes*, arXiv:2207.11929v1. -/
theorem card_interedges_le_of_eigenvalues₀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) {μ : ℝ} (hμ0 : 0 ≤ μ) (h1 : 1 < n)
    (hev : (G.isHermitian_adjMatrix (R := ℝ)).eigenvalues₀ ⟨1, by simpa using h1⟩ ≤ μ)
    (U : Finset (Fin n)) :
    ((G.interedges U U).card : ℝ) ≤ d * U.card ^ 2 / n + μ * U.card := by
  rcases le_or_gt (d : ℝ) μ with hdμ | hμd
  · -- for `μ ≥ d` the bound follows from `d`-regularity alone
    have hcount : (G.interedges U U).card ≤ d * U.card := by
      rw [SimpleGraph.interedges, Rel.interedges, Finset.card_filter, Finset.sum_product]
      calc ∑ v ∈ U, ∑ w ∈ U, (if G.Adj v w then 1 else 0)
          = ∑ v ∈ U, (U.filter (G.Adj v)).card :=
            Finset.sum_congr rfl fun v _ => (Finset.card_filter _ _).symm
        _ ≤ ∑ _v ∈ U, d := Finset.sum_le_sum fun v _ => by
            rw [← hreg v, ← G.card_neighborFinset_eq_degree]
            exact Finset.card_le_card fun w hw =>
              (G.mem_neighborFinset v w).2 (Finset.mem_filter.1 hw).2
        _ = d * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : (d : ℝ) * U.card ≤ μ * U.card := mul_le_mul_of_nonneg_right hdμ (Nat.cast_nonneg _)
    have h3 : (0 : ℝ) ≤ d * U.card ^ 2 / n := by positivity
    calc ((G.interedges U U).card : ℝ) ≤ d * U.card := by exact_mod_cast hcount
      _ ≤ _ := by linarith
  have hrow : G.adjMatrix ℝ *ᵥ (1 : Fin n → ℝ) = (d : ℝ) • (1 : Fin n → ℝ) := by
    funext v
    have := G.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) (a := 1) hreg (v := v)
    simpa using this
  have hAt : (G.adjMatrix ℝ)ᵀ = G.adjMatrix ℝ := G.transpose_adjMatrix
  have hquad := dotProduct_mulVec_le_of_eigenvalues₀ (G.isHermitian_adjMatrix (R := ℝ))
    hrow hμd h1 hev
  clear hev
  rw [card_interedges_eq_indicator_dotProduct]
  generalize G.adjMatrix ℝ = A at hrow hAt hquad
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨ind, hind⟩ : ∃ ind : Fin n → ℝ, ind = indicator U := ⟨_, rfl⟩
  rw [← hind]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = U.card / n := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin n → ℝ, x = ind - a • (1 : Fin n → ℝ) := ⟨_, rfl⟩
  have hind1 : ind ⬝ᵥ (1 : Fin n → ℝ) = U.card := by simp [hind, indicator, dotProduct]
  have hindind : ind ⬝ᵥ ind = U.card := by
    simp only [hind, indicator, dotProduct]
    simp [apply_ite]
  have h11 : (1 : Fin n → ℝ) ⬝ᵥ (1 : Fin n → ℝ) = n := by simp [dotProduct]
  have hx1 : x ⬝ᵥ (1 : Fin n → ℝ) = 0 := by
    rw [hx, sub_dotProduct, smul_dotProduct, hind1, h11, ha, smul_eq_mul]
    field_simp; ring
  have hxsum : ∑ i, x i = 0 := by simpa [dotProduct] using hx1
  have h1Ax : (1 : Fin n → ℝ) ⬝ᵥ (A *ᵥ x) = 0 := by
    rw [dotProduct_mulVec, ← hAt, vecMul_transpose, hrow, smul_dotProduct, dotProduct_comm,
      hx1, smul_zero]
  have hquad := hquad x hxsum
  have hmain : ind ⬝ᵥ (A *ᵥ ind) = x ⬝ᵥ (A *ᵥ x) + a ^ 2 * (d * n) := by
    have hindx : ind = x + a • (1 : Fin n → ℝ) := by rw [hx, sub_add_cancel]
    rw [hindx]
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, h1Ax, hx1, hrow, h11, smul_eq_mul]
    ring
  have hxx : x ⬝ᵥ x ≤ U.card := by
    have : x ⬝ᵥ x = U.card - a * U.card := by
      rw [hx]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hindind,
        hind1, h11, smul_eq_mul]
      rw [dotProduct_comm (1 : Fin n → ℝ) ind, hind1]
      have han : a * n = U.card := by rw [ha]; field_simp
      linear_combination a * han
    rw [this]
    have : 0 ≤ a * U.card := by rw [ha]; positivity
    linarith
  rw [hmain]
  have : a ^ 2 * (d * n) = d * U.card ^ 2 / n := by
    rw [ha, eq_div_iff hn0.ne']; field_simp
  rw [this]
  have : μ * (x ⬝ᵥ x) ≤ μ * U.card := mul_le_mul_of_nonneg_left hxx hμ0
  linarith

end MathlibExt.Combinatorics.SpectralExpander

end
