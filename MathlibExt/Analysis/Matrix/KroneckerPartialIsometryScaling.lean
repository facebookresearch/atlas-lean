/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Partial isometries among Kronecker products

For nonzero factors, the identity for the Kronecker product determines the factor identities
up to reciprocal positive scalings. A Gram matrix detects the sign of the scaling.
-/

open scoped Kronecker ComplexOrder

namespace Matrix

variable {m n p q : Type*}

/-- **A matrix is partially isometric when multiplying it by its adjoint and itself recovers it.**

For a rectangular complex matrix this algebraic condition is $AA^*A=A$.

Source: S. R. Garcia, M. O. Patterson and W. T. Ross, *Partially isometric matrices: a brief
and selective survey*, in *#operatortheory27*, Theta Ser. Adv. Math. 23 (2020), 149–181,
read in [arXiv:1903.11648v1](https://arxiv.org/pdf/1903.11648v1#page=2), Definition 2.1, p. 2,
for square complex matrices. The rectangular version over general rings is defined here. -/
@[expose] public def IsPartialIsometry {R : Type*} [AddCommMonoid R] [Mul R] [Star R]
    [Fintype m] [Fintype n] (A : Matrix m n R) : Prop := A * Aᴴ * A = A

namespace KroneckerScaling

private lemma nonzero_entry {α β : Type*} {A : Matrix α β ℂ} (h : A ≠ 0) : ∃ i j, A i j ≠ 0 := by
  by_contra! no; exact h (Matrix.ext no)

private lemma separate {A X : Matrix m n ℂ} {B Y : Matrix p q ℂ} (a : A ≠ 0) (b : B ≠ 0)
    (e : X ⊗ₖ Y = A ⊗ₖ B) : ∃ c : ℂ, X = c • A ∧ c • Y = B := by
  obtain ⟨i, j, ha⟩ := nonzero_entry a; obtain ⟨s, t, hb⟩ := nonzero_entry b
  have h (k l u v) : X k l * Y u v = A k l * B u v :=
    congrArg (fun T : Matrix (m × p) (n × q) ℂ ↦ T (k, u) (l, v)) e
  have nz : Y s t ≠ 0 := fun no ↦ (mul_ne_zero ha hb) (by rw [← h i j s t, no, mul_zero])
  let c := B s t / Y s t
  have hx (k l) : X k l = c * A k l := by
    dsimp only [c]; field_simp [nz]; linear_combination h k l s t
  refine ⟨c, Matrix.ext hx, ?_⟩; ext u v; change c * Y u v = _
  apply mul_left_cancel₀ ha; rw [← h i j u v, hx i j]; ring

variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]

private abbrev triple (A : Matrix m n ℂ) := A * Aᴴ * A

private lemma triple_kronecker (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    triple (A ⊗ₖ B) = triple A ⊗ₖ triple B := by
  simp only [triple, conjTranspose_kronecker, ← mul_kronecker_mul]

private lemma positive_trace (A : Matrix m n ℂ) (h : A ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (Aᴴ * A).trace = (r : ℂ) := by
  have ne := mt trace_conjTranspose_mul_self_eq_zero_iff.mp h
  have pos := Complex.pos_iff.mp
    (lt_of_le_of_ne (posSemidef_conjTranspose_mul_self A).trace_nonneg (Ne.symm ne))
  exact ⟨_, pos.1, Complex.ext rfl pos.2.symm⟩

private lemma positive_scale (A : Matrix m n ℂ) (a : A ≠ 0) (c : ℂ) (h : triple A = c • A) :
    ∃ r : ℝ, 0 < r ∧ c = (r : ℂ) := by
  -- With G = A* A, trace(G* G) / trace(G) is the coefficient c.
  let G := Aᴴ * A
  obtain ⟨x, hx, ex⟩ := positive_trace A a
  obtain ⟨y, hy, ey⟩ := positive_trace G (mt conjTranspose_mul_self_eq_zero.mp a)
  have g : Gᴴ * G = Aᴴ * triple A := by
    dsimp [G, triple]; rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [g, h, Matrix.mul_smul, trace_smul, ex, smul_eq_mul] at ey
  refine ⟨y / x, div_pos hy hx, ?_⟩
  rw [Complex.ofReal_div, eq_div_iff (by exact_mod_cast hx.ne' : (x : ℂ) ≠ 0)]; exact ey

private lemma scale_iff (A : Matrix m n ℂ) (u : ℂ) (real : star u = u) (nu : u ≠ 0) :
    (u • A).IsPartialIsometry ↔ (u ^ 2) • triple A = A := by
  change (u • A) * (u • A)ᴴ * (u • A) = u • A ↔ _
  simp only [conjTranspose_smul, real, Matrix.smul_mul, Matrix.mul_smul]
  rw [show u • u • u • triple A = u • ((u ^ 2) • triple A) by simp only [smul_smul, pow_two]]
  exact smul_right_inj nu

/-- **A nonzero Kronecker product is partially isometric exactly up to reciprocal factor scaling.**

For finite rectangular complex matrices $A,B$, their Kronecker product is a partial isometry
if and only if one factor is zero or there is a positive real $t$ for which $tA$ and
$t^{-1}B$ are both partial isometries. Neither factor is assumed to be a contraction.

Source: S. R. Garcia, M. O. Patterson and W. T. Ross, *Partially isometric matrices: a brief
and selective survey*, Theta Ser. Adv. Math. 23 (2020), 149–181, read in
[arXiv:1903.11648v1](https://arxiv.org/pdf/1903.11648v1#page=10), Proposition 3.18, p. 10.
The proposition states that a Kronecker product of square matrices is a partial isometry if
and only if both factors are partial isometries. The scalar example $[2]\otimes[1/2]=[1]$
shows that the implication from the product to the factors needs a scaling: neither factor
is a partial isometry. They cite Garcia and Horn [6, §3.6] for properties of Kronecker products
(as attributed, not read). The reciprocal-scaling criterion is derived here. -/
public theorem kronecker_iff (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    (A ⊗ₖ B).IsPartialIsometry ↔ A = 0 ∨ B = 0 ∨ ∃ t : ℝ, 0 < t ∧
      ((t : ℂ) • A).IsPartialIsometry ∧ ((t : ℂ)⁻¹ • B).IsPartialIsometry := by
  constructor
  · intro h; by_cases a : A = 0
    · exact Or.inl a
    by_cases b : B = 0
    · exact Or.inr (Or.inl b)
    obtain ⟨c, ex, ey⟩ := separate a b ((triple_kronecker A B).symm.trans h)
    obtain ⟨r, hr, ce⟩ := positive_scale A a c ex
    let z := Real.sqrt r
    have hz : 0 < z := Real.sqrt_pos.mpr hr
    have zz : (z : ℂ) ^ 2 = c := by rw [ce]; exact_mod_cast Real.sq_sqrt hr.le
    have nz : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
    refine Or.inr (Or.inr ⟨z⁻¹, inv_pos.mpr hz, ?_, ?_⟩)
    · rw [Complex.ofReal_inv]; apply (scale_iff _ _ (by simp) (inv_ne_zero nz)).mpr
      rw [ex, ← zz, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 nz), one_smul]
    · rw [Complex.ofReal_inv, inv_inv]; apply (scale_iff _ _ (by simp) nz).mpr; rw [zz, ey]
  · rintro (rfl | rfl | ⟨t, ht, ha, hb⟩)
    · simp [IsPartialIsometry]
    · simp [IsPartialIsometry]
    · have nz : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      have res : ((t : ℂ) • A) ⊗ₖ ((t : ℂ)⁻¹ • B) = A ⊗ₖ B := by
        rw [smul_kronecker, kronecker_smul, smul_smul, mul_inv_cancel₀ nz, one_smul]
      change triple ((t : ℂ) • A) = _ at ha
      change triple ((t : ℂ)⁻¹ • B) = _ at hb
      change triple (A ⊗ₖ B) = _; rw [← res, triple_kronecker, ha, hb]

end KroneckerScaling

end Matrix
