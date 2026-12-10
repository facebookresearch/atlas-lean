/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMapExpansion
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Hermitian

/-!
# Eigenvalues and the spectral expansion of a regular multigraph

For at least two vertices and positive degree, the absolute spectral expansion is the
largest absolute eigenvalue of the normalized walk on the mean-zero subspace. The proof
uses an orthonormal eigenbasis of the restriction to this subspace.

Source: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*,
Bull. Amer. Math. Soc. 43 (2006), Section 2.
-/

open scoped BigOperators RealInnerProductSpace

private theorem symmetric_extremal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) :
    ∃ (t : ℝ) (x : E), x ≠ 0 ∧ A x = t • x ∧
      ∀ y : E, ‖A y‖ ^ 2 ≤ t ^ 2 * ‖y‖ ^ 2 := by
  classical
  let n := Module.finrank ℝ E
  have hn : 0 < n := Module.finrank_pos
  let b := hA.eigenvectorBasis (n := n) rfl
  let e := hA.eigenvalues (n := n) rfl
  have hi : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hmax⟩ := Finset.univ.exists_max_image (fun j => |e j|) hi
  refine ⟨e i, b i, b.toBasis.ne_zero i, hA.apply_eigenvectorBasis rfl i, ?_⟩
  intro y
  rw [← b.sum_sq_inner_left (A y), ← b.sum_sq_inner_left y, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have he : ⟪A y, b j⟫ = e j * ⟪y, b j⟫ := by
    rw [hA y (b j), hA.apply_eigenvectorBasis rfl j, real_inner_smul_right]
    rfl
  rw [he, mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq).mpr (hmax j hj)) (sq_nonneg _)

namespace MathlibExt.Combinatorics.RotationMap

private theorem abs_eigenvalue_le_bound {V L : Type*} [Fintype V] [Fintype L]
    [Nonempty V] (G : RotationMap V L) {c t : ℝ} (hc : G.IsWalkBound c)
    (f : V → ℝ) (hf : f ≠ 0) (hm : (𝔼 v, f v) = 0)
    (he : G.normalizedWalk f = t • f) : |t| ≤ c := by
  have hne : WithLp.toLp 2 f ≠ (0 : EuclideanSpace ℝ V) := by
    intro h
    exact hf (congrArg WithLp.ofLp h)
  have hp : 0 < (𝔼 v, f v ^ 2) := by
    rw [Fintype.expect_eq_sum_div_card,
      ← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 f)]
    exact div_pos (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hne))
      (Nat.cast_pos.mpr Fintype.card_pos)
  have hb := hc.2 f hm
  rw [he] at hb
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_expect] at hb
  have hs : t ^ 2 ≤ c ^ 2 := (mul_le_mul_iff_left₀ hp).mp hb
  simpa only [abs_of_nonneg hc.1] using (sq_le_sq).mp hs

/-- **Absolute spectral expansion as the largest eigenvalue modulus on mean-zero functions.**
For a regular multigraph on at least two vertices with positive degree, the absolute
spectral expansion is the largest modulus of an eigenvalue of the normalized walk restricted
to the functions of uniform mean zero.

Source: S. Hoory, N. Linial, A. Wigderson, *Expander Graphs and Their Applications*,
Bulletin of the American Mathematical Society 43 (2006), Section 2. -/
public theorem walkLambda_isGreatest_abs_eigenvalue {V L : Type*} [Fintype V] [Fintype L]
    [Nonempty L] (G : RotationMap V L) (hV : 1 < Fintype.card V) :
    IsGreatest {a : ℝ | ∃ (t : ℝ) (f : V → ℝ), f ≠ 0 ∧ (𝔼 v, f v) = 0 ∧
      G.normalizedWalk f = t • f ∧ a = |t|} G.walkLambda
    := by
  classical
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hV
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let S := (EuclideanSpace.basisFun V ℝ).toBasis.sumCoords
  let M := S.ker
  have hmem (f : EuclideanSpace ℝ V) : f ∈ M ↔ (𝔼 v, f v) = 0 := by
    simp only [M, LinearMap.mem_ker]
    change S f = 0 ↔ (𝔼 v, f v) = 0
    simp only [S, Module.Basis.coe_sumCoords_of_fintype, LinearMap.sum_apply,
      Module.Basis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, Fintype.expect_eq_sum_div_card,
      div_eq_zero_iff, hcard, or_false]
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  let f : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single a 1 - Pi.single b 1)
  have hf : f ∈ M := by
    rw [hmem]
    simp [f, Fintype.expect_eq_sum_div_card, Finset.sum_sub_distrib]
  have hfn : (⟨f, hf⟩ : M) ≠ 0 := by
    intro h
    have ha := congrArg (fun x : M => (x : EuclideanSpace ℝ V) a) h
    simp [f, hab] at ha
  let : Nontrivial M := nontrivial_of_ne (⟨f, hf⟩ : M) 0 hfn
  let W : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V :=
    (Fintype.card L : ℝ)⁻¹ • G.adjMatrix.toEuclideanLin
  have hW (g : EuclideanSpace ℝ V) :
      WithLp.ofLp (W g) = G.normalizedWalk (WithLp.ofLp g) := by
    funext v
    rw [G.normalizedWalk_eq_mulVec]
    rfl
  have hsym : W.IsSymmetric := by
    apply LinearMap.IsSymmetric.smul (by simp)
    apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      G.adjMatrix_transpose
  have hinv : ∀ g ∈ M, W g ∈ M := by
    intro g hg
    rw [hmem] at hg ⊢
    rw [hW, G.expect_normalizedWalk]
    exact hg
  let A : M →ₗ[ℝ] M := W.restrict hinv
  obtain ⟨t, x, hx, he, hb⟩ := symmetric_extremal A (hsym.restrict_invariant hinv)
  have hxn : WithLp.ofLp (x : EuclideanSpace ℝ V) ≠ 0 := by
    intro h
    apply hx
    apply Subtype.ext
    exact congrArg (WithLp.toLp 2) h
  have hxm : (𝔼 v, WithLp.ofLp (x : EuclideanSpace ℝ V) v) = 0 :=
    (hmem _).mp x.property
  have hxe : G.normalizedWalk (WithLp.ofLp (x : EuclideanSpace ℝ V)) =
      t • WithLp.ofLp (x : EuclideanSpace ℝ V) := by
    rw [← hW]
    exact congrArg (fun y : M => WithLp.ofLp (y : EuclideanSpace ℝ V)) he
  have hc : G.IsWalkBound |t| := by
    refine ⟨abs_nonneg _, ?_⟩
    intro g hg
    let y : M := ⟨WithLp.toLp 2 g, (hmem _).mpr hg⟩
    have hy := hb y
    change ‖W (WithLp.toLp 2 g)‖ ^ 2 ≤ t ^ 2 * ‖WithLp.toLp 2 g‖ ^ 2 at hy
    simp only [EuclideanSpace.real_norm_sq_eq] at hy
    change (∑ v, WithLp.ofLp (W (WithLp.toLp 2 g)) v ^ 2) ≤ t ^ 2 * ∑ v, g v ^ 2 at hy
    rw [hW] at hy
    simpa only [Fintype.expect_eq_sum_div_card, sq_abs, mul_div_assoc] using
      (div_le_div_of_nonneg_right hy (Nat.cast_nonneg (Fintype.card V)))
  have ht : G.walkLambda = |t| := le_antisymm (G.walkLambda_le_of_bound hc)
    (le_csInf ⟨|t|, hc⟩ fun _ hb => abs_eigenvalue_le_bound G hb _ hxn hxm hxe)
  refine ⟨⟨t, _, hxn, hxm, hxe, ht⟩, ?_⟩
  rintro a ⟨s, g, hgn, hgm, hge, rfl⟩
  rw [ht]
  exact abs_eigenvalue_le_bound G hc g hgn hgm hge

end MathlibExt.Combinatorics.RotationMap
