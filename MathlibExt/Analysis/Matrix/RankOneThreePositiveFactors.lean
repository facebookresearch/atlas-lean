/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Products of three positive semidefinite matrices of rank one

For a nonzero outer product, independence of its left and right vectors allows a common
intermediate vector to interpolate both of them. On a common line, positivity of the outside
factors instead constrains the scalar acting on that line.
-/

open Finset
open scoped ComplexOrder

namespace Matrix.RankOneTriple

variable {n : ℕ}

private abbrev V (n : ℕ) := Fin n → ℂ
private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev outer (x y : V n) := vecMulVec x (star y)
private abbrev square (x : V n) := outer x x
private abbrev dot (x y : V n) := star x ⬝ᵥ y

private lemma outer_mul (u v x y : V n) :
    outer u v * outer x y = dot v x • outer u y := by
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]

private lemma positive_square (x : V n) : (square x).PosSemidef := posSemidef_vecMulVec_self_star _

private lemma outer_rank (x y : V n) (hx : x ≠ 0) (hy : y ≠ 0) : (outer x y).rank = 1 := by
  have nz : outer x y ≠ 0 := vecMulVec_ne_zero hx (star_ne_zero.mpr hy)
  have ub : (outer x y).rank ≤ 1 := rank_vecMulVec_le x (star y)
  by_contra ne; have z : (outer x y).rank = 0 := by omega
  change Module.finrank ℂ (LinearMap.range (outer x y).mulVecLin) = 0 at z
  have eq := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp z)
  apply nz; apply Matrix.toLin'.injective; rw [map_zero]; exact eq

private lemma conjugate_dot (x y : V n) : star (dot x y) = dot y x := (star_dotProduct y x).symm

private lemma bridge {x y : V n} (h : LinearIndependent ℂ ![x, y]) :
    ∃ w : V n, dot x w = 1 ∧ dot w y = 1 := by
  classical
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_eq_one (s := Set.univ)
    (by simpa using h : LinearIndepOn ℂ ![x, y] Set.univ)
  let z : V n := fun i ↦ f (Pi.single i 1)
  have rep (u : V n) : z ⬝ᵥ u = f u := by
    have sum : (∑ i, u i • (Pi.single i 1 : V n)) = u := by
      funext j; rw [Finset.sum_apply, sum_eq_single j]
      · simp [Pi.smul_apply]
      · intro i _ ne; simp [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm ne)]
      · simp
    conv_rhs => rw [← sum, map_sum]
    simp only [map_smul, smul_eq_mul]; exact sum_congr rfl fun i _ ↦ mul_comm _ _
  have fx : f x = 1 := hf 0 (by trivial); have fy : f y = 1 := hf 1 (by trivial)
  refine ⟨star z, ?_, ?_⟩
  · have a : dot (star z) x = 1 := by change star (star z) ⬝ᵥ x = 1; rw [star_star, rep, fx]
    rw [← conjugate_dot, a, star_one]
  · change star (star z) ⬝ᵥ y = 1; rw [star_star, rep, fy]

private lemma in_left_range {A D : M n} {x y : V n} (hy : y ≠ 0) (h : A * D = outer x y) :
    ∃ p, A *ᵥ p = x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy; change y i ≠ 0 at hi
  have eq := congrArg (fun F : M n ↦ F.col i) h; rw [col_mul_eq_mulVec_col] at eq
  have col : (outer x y).col i = (star (y i)) • x := by ext j; exact mul_comm _ _
  refine ⟨(star (y i))⁻¹ • D.col i, ?_⟩
  rw [mulVec_smul, eq, col, smul_smul, inv_mul_cancel₀ (star_ne_zero.mpr hi), one_smul]

private lemma apply_outer (x y u : V n) : outer x y *ᵥ u = dot y u • x := by
  ext i; change (∑ j, x i * star (y j) * u j) = (∑ j, star (y j) * u j) * x i
  rw [sum_mul]; apply sum_congr rfl; intro _ _; ring

private lemma positive_pairing {A : M n} (a : A.PosSemidef) {p x : V n} (e : A *ᵥ p = x)
    (nx : x ≠ 0) : ∃ r : ℝ, 0 < r ∧ dot p x = (r : ℂ) := by
  have pos : 0 < dot p x := by
    rw [← e]; exact lt_of_le_of_ne (a.dotProduct_mulVec_nonneg _)
      (Ne.symm (mt a.dotProduct_mulVec_zero_iff.mp (e ▸ nx)))
  have r := Complex.pos_iff.mp pos; exact ⟨_, r.1, Complex.ext rfl r.2.symm⟩

private lemma scalar_nonneg {A B C : M n} (a : A.PosSemidef) (b : B.PosSemidef)
    (c : C.PosSemidef) (x : V n) (hx : x ≠ 0) (t : ℂ) (ht : t ≠ 0)
    (eq : A * B * C = t • square x) : 0 ≤ t := by
  have es : A * (B * C) = outer (t • x) x := by
    rw [← Matrix.mul_assoc, eq]; exact (smul_vecMulVec t x (star x)).symm
  obtain ⟨u, eu⟩ := in_left_range hx es
  let p := t⁻¹ • u
  have ep : A *ᵥ p = x := by
    dsimp [p]; rw [mulVec_smul, eu, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have ec := congrArg Matrix.conjTranspose es
  simp only [conjTranspose_mul, a.1.eq, b.1.eq, c.1.eq, conjTranspose_vecMulVec, star_star] at ec
  have ev : C * (B * A) = outer x (t • x) := by rw [← Matrix.mul_assoc]; exact ec
  obtain ⟨q, eqc⟩ := in_left_range (smul_ne_zero ht hx) ev
  -- The same nonzero vector x is in both outside ranges. Pair the product on its preimages.
  obtain ⟨r, hr, pr⟩ := positive_pairing a ep hx
  obtain ⟨s, hs, qs⟩ := positive_pairing c eqc hx
  have xq : dot x q = (s : ℂ) := by rw [← conjugate_dot, qs]; exact Complex.conj_ofReal _
  have val : dot p ((A * B * C) *ᵥ q) = dot x (B *ᵥ x) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, eqc]; change star p ⬝ᵥ _ = _
    rw [dotProduct_mulVec, ← a.1.eq, vecMul_conjTranspose, star_star, ep]
  rw [eq, Matrix.smul_mulVec, apply_outer] at val
  change star p ⬝ᵥ (t • (dot x q • x)) = _ at val
  rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    show star p ⬝ᵥ x = (r : ℂ) from pr, xq] at val
  have u := b.dotProduct_mulVec_nonneg x; change 0 ≤ dot x (B *ᵥ x) at u; rw [← val] at u
  have hsr : 0 < s * r := mul_pos hs hr
  have hh := Complex.nonneg_iff.mp u; apply Complex.nonneg_iff.mpr; constructor
  · have v := hh.1; simp [Complex.mul_re, Complex.mul_im] at v; nlinarith
  · have v := hh.2; simp [Complex.mul_re, Complex.mul_im, hr.ne', hs.ne'] at v; exact v.symm

private abbrev fact (T : M n) :=
  ∃ A B C : M n, A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧ A * B * C = T

private abbrev strong (T : M n) := ∃ A B C : M n, A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧
  A.rank = 1 ∧ B.rank = 1 ∧ C.rank = 1 ∧ A * B * C = T

private lemma necessary {x y : V n} (hx : x ≠ 0) (hy : y ≠ 0) (f : fact (outer x y)) :
    LinearIndependent ℂ ![x, y] ∨ (outer x y).PosSemidef := by
  by_cases h : LinearIndependent ℂ ![x, y]
  · exact Or.inl h
  right
  have no : ¬∀ t : ℂ, t • y ≠ x := fun all ↦ h (linearIndependent_fin2.mpr ⟨hy, all⟩)
  push Not at no; obtain ⟨t, et⟩ := no
  have nt : t ≠ 0 := by intro z; rw [z, zero_smul] at et; exact hx et.symm
  obtain ⟨A, B, C, a, b, c, e⟩ := f
  have ot : outer x y = t • square y := by rw [← et]; exact smul_vecMulVec ..
  rw [ot]; exact (positive_square y).smul (scalar_nonneg a b c y hy t nt (e.trans ot))

private lemma independent_factors {x y : V n} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : LinearIndependent ℂ ![x, y]) : strong (outer x y) := by
  obtain ⟨w, a, b⟩ := bridge h
  have nw : w ≠ 0 := by intro z; subst w; simp [dot] at a
  refine ⟨square x, square w, square y, positive_square _, positive_square _, positive_square _,
    outer_rank _ _ hx hx, outer_rank _ _ nw nw, outer_rank _ _ hy hy, ?_⟩
  rw [outer_mul, a, one_smul, outer_mul, b, one_smul]

private lemma projector (x : V n) (hx : x ≠ 0) : ∃ A : M n, A.PosSemidef ∧ A.rank = 1 ∧
    ∀ y : V n, A * outer x y = outer x y ∧ outer y x * A = outer y x := by
  have p : 0 < dot x x := dotProduct_star_self_pos_iff.mpr hx
  have r := Complex.pos_iff.mp p; let c := (dot x x).re
  have e : dot x x = (c : ℂ) := Complex.ext rfl r.2.symm
  have nc : (c : ℂ) ≠ 0 := by exact_mod_cast r.1.ne'
  have nonneg : (0 : ℂ) ≤ (c : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]; exact_mod_cast (inv_pos.mpr r.1).le
  refine ⟨(c : ℂ)⁻¹ • square x, (positive_square x).smul nonneg, ?_, ?_⟩
  · rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero nc)),
      outer_rank _ _ hx hx]
  · intro y; constructor
    · rw [Matrix.smul_mul, outer_mul, e, smul_smul, inv_mul_cancel₀ nc, one_smul]
    · rw [Matrix.mul_smul, outer_mul, e, smul_smul, inv_mul_cancel₀ nc, one_smul]

private lemma sufficient {x y : V n} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : LinearIndependent ℂ ![x, y] ∨ (outer x y).PosSemidef) : strong (outer x y) := by
  rcases h with hi | hp
  · exact independent_factors hx hy hi
  obtain ⟨A, a, ra, la⟩ := projector x hx; obtain ⟨C, c, rc, lc⟩ := projector y hy
  exact ⟨A, outer x y, C, a, hp, c, ra, outer_rank _ _ hx hy, rc, by rw [(la y).1, (lc x).2]⟩

private lemma strong_fact {T : M n} (h : strong T) : fact T := by
  obtain ⟨A, B, C, a, b, c, _, _, _, e⟩ := h; exact ⟨A, B, C, a, b, c, e⟩

/-- **Three-factor criterion for a nonzero rank-one matrix with positive semidefinite factors.**

Let $T=xy^*$ for nonzero complex column vectors $x,y$. There exist positive semidefinite
matrices $A,B,C$ with $T=ABC$ if and only if $x,y$ are linearly independent or $T$ itself
is positive semidefinite. In either case all three factors can be chosen to have rank one.
In particular, a nonzero scalar multiple of $xx^*$ admits such a product precisely when
its scalar is positive real; a general product of three positive factors need not be Hermitian.

Source: J. Cui, C.-K. Li and N.-S. Sze, *Products of positive semi-definite matrices*,
Linear Algebra Appl. 528 (2017), 17–24, [DOI](https://doi.org/10.1016/j.laa.2015.09.045),
read in [arXiv:1506.08962v2](https://arxiv.org/pdf/1506.08962v2#page=2), Example 1.1 and
Theorem 2.1, p. 2. Their theorem treats a block matrix with an invertible and a nilpotent
diagonal block. Its proof on p. 3 cites Wu [3, Proposition 3.5] for the direct sum with a zero
block (as attributed, not read). The vector criterion and the rank-one factors are derived here. -/
public theorem three_factors_iff {n : ℕ} (x y : Fin n → ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    let T := vecMulVec x (star y)
    let criterion := LinearIndependent ℂ ![x, y] ∨ T.PosSemidef
    ((∃ A B C : Matrix (Fin n) (Fin n) ℂ,
        A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧ A * B * C = T) ↔ criterion) ∧
      ((∃ A B C : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧
        A.rank = 1 ∧ B.rank = 1 ∧ C.rank = 1 ∧ A * B * C = T) ↔ criterion) :=
  ⟨⟨necessary hx hy, fun h ↦ strong_fact (sufficient hx hy h)⟩,
    ⟨fun h ↦ necessary hx hy (strong_fact h), sufficient hx hy⟩⟩

end Matrix.RankOneTriple
