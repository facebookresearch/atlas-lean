/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smith factors of a two-row specialized Jacobi–Trudi matrix

The lower-left entry is a constant multiple of the shorter diagonal-hook factor. Moving it
to the first pivot and eliminating its row and column leaves the longer diagonal-hook factor
after one more constant scaling. All denominators in the transformations are rational scalars;
no nonconstant polynomial is inverted.
-/

open Matrix Polynomial

namespace Matrix

/-- **Specialized Jacobi–Trudi matrix of a two-row partition.**

For a two-row shape $(a,b)$ with $a\ge b\ge1$, put $h_r(X)=X(X+1)\cdots(X+r-1)/r!$ with
$h_0=1$. The top row is $(h_a,h_{a+1})$ and the bottom row is $(h_{b-1},h_b)$.

Source: R. P. Stanley, *The Smith normal form of a specialized Jacobi–Trudi matrix*, European
Journal of Combinatorics 62 (2017), 178–182, [DOI](https://doi.org/10.1016/j.ejc.2016.12.008),
read in [arXiv:1508.04746v2](https://arxiv.org/pdf/1508.04746v2), §1, pp. 1–2 and (1.1).
This is the size-two instance of the matrix for an arbitrary partition. -/
@[expose] public noncomputable def twoRowJacobiTrudi (a b : ℕ) : Matrix (Fin 2) (Fin 2) ℚ[X] :=
  let h (r : ℕ) := C (r.factorial : ℚ)⁻¹ * ascPochhammer ℚ r
  !![h a, h (a + 1); h (b - 1), h b]

namespace TwoRowJacobiTrudi

/-- **Explicit row and column transformations for the two-row Jacobi–Trudi matrix.**

For $a\ge b\ge1$ set $s=(b-1)!$, $v=(X+b-1)/b$, $u=\prod_{j=b-1}^{a-1}(X+j)/a!$ and
$g=-a!\,b(a+1)/(a+1-b)$. The row matrix has rows $(0,s)$ and $(g,-gus)$; the column matrix
has rows $(1,-v)$ and $(0,1)$. Both have nonzero rational constant determinants.

Source: R. P. Stanley, *The Smith normal form of a specialized Jacobi–Trudi matrix*, European
Journal of Combinatorics 62 (2017), 178–182, [DOI](https://doi.org/10.1016/j.ejc.2016.12.008),
read in [arXiv:1508.04746v2, Theorem 1.1, p. 2](https://arxiv.org/pdf/1508.04746v2#page=2).
Stanley states the diagonal-hook factors for general partitions. These two-row transformation
matrices are defined here and their unimodularity and product identity are proved here. -/
@[expose] public noncomputable def transforms (a b : ℕ) :
    Matrix (Fin 2) (Fin 2) ℚ[X] × Matrix (Fin 2) (Fin 2) ℚ[X] :=
  let k := b - 1
  let s : ℚ[X] := C (k.factorial : ℚ)
  let v : ℚ[X] := C (b : ℚ)⁻¹ * (X + (k : ℚ[X]))
  let u : ℚ[X] := C (a.factorial : ℚ)⁻¹ * (ascPochhammer ℚ (a - k)).comp (X + (k : ℚ[X]))
  let g : ℚ := -((a.factorial : ℚ) * b * (a + 1 : ℚ)) / ((a + 1 : ℚ) - b)
  (!![0, s; C g, -(C g * u * s)], !![1, -v; 0, 1])

private abbrev Pol := ℚ[X]

private abbrev Mat := Matrix (Fin 2) (Fin 2) Pol
private noncomputable def F (r : ℕ) : Pol := ascPochhammer ℚ r
private noncomputable def h (r : ℕ) : Pol := C (r.factorial : ℚ)⁻¹ * F r
private noncomputable def A (a b : ℕ) : Mat := !![h a, h (a + 1); h (b - 1), h b]
private noncomputable def d₁ (b : ℕ) : Pol := F (b - 1)
private noncomputable def d₂ (a : ℕ) : Pol := (X - 1) * F a
private noncomputable def s (b : ℕ) : Pol := C ((b - 1).factorial : ℚ)
private noncomputable def v (b : ℕ) : Pol := C (b : ℚ)⁻¹ * (X + ((b - 1 : ℕ) : Pol))
private noncomputable def u (a b : ℕ) : Pol := C (a.factorial : ℚ)⁻¹ *
  (F (a - (b - 1))).comp (X + ((b - 1 : ℕ) : Pol))
private def gamma (a b : ℕ) : ℚ := -((a.factorial : ℚ) * (b : ℚ) * (a + 1 : ℚ)) / ((a + 1 : ℚ) - b)
private noncomputable def P (a b : ℕ) : Mat :=
  !![0, s b; C (gamma a b), -(C (gamma a b) * u a b * s b)]
private noncomputable def Q (b : ℕ) : Mat := !![1, -(v b); 0, 1]

private theorem complete_at_nat (r n : ℕ) : (h r).eval (n : ℚ) = ((n + r - 1).choose r : ℚ) := by
  rw [h, eval_mul, eval_C, F, ascPochhammer_nat_eq_natCast_ascFactorial,
    Nat.ascFactorial_eq_factorial_mul_choose', Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]

private theorem monic_hooks (a b : ℕ) : (d₁ b).Monic ∧ (d₂ a).Monic := by
  refine ⟨monic_ascPochhammer ℚ _, ?_⟩
  exact (show (X - 1 : ℚ[X]).Monic by simpa using monic_X_sub_C (1 : ℚ)).mul
    (monic_ascPochhammer ℚ a)

/- Scaling the shorter hook cancels its factorial denominator. -/
private theorem s_mul_short (b : ℕ) : s b * h (b - 1) = d₁ b := by
  have hf : (((b - 1).factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [s, h, d₁, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hf, C_1, one_mul]

/- Scaling the longer hook leaves one linear factor and a denominator of `b`. -/
private theorem s_mul_long {b : ℕ} (hb : 1 ≤ b) : s b * h b = d₁ b * v b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hc : (n.factorial : ℚ) * ((n + 1).factorial : ℚ)⁻¹ = ((n + 1 : ℕ) : ℚ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hf,
      one_mul]
  simp only [s, h, F, d₁, v, Nat.succ_sub_one, ascPochhammer_succ_right]
  rw [← mul_assoc (C _) (C _), ← C_mul, hc]
  ac_rfl

private theorem factor_first {a b : ℕ} (hba : b ≤ a) :
    d₁ b * (F (a - (b - 1))).comp (X + ((b - 1 : ℕ) : Pol)) = F a := by
  have hsum : b - 1 + (a - (b - 1)) = a := by omega
  simpa only [d₁, F, hsum] using ascPochhammer_mul ℚ (b - 1) (a - (b - 1))

/- The first hook is the short pivot times its shifted Pochhammer quotient. -/
private theorem u_mul_first {a b : ℕ} (hba : b ≤ a) : u a b * d₁ b = h a := by
  rw [u, h, mul_assoc, mul_comm _ (d₁ b), factor_first hba]

/- The short pivot divides the second diagonal entry. -/
private theorem hook_divides {a b : ℕ} (hba : b ≤ a) : d₁ b ∣ d₂ a := by
  refine ⟨(X - 1) * (F (a - (b - 1))).comp (X + ((b - 1 : ℕ) : Pol)), ?_⟩
  rw [d₂, ← factor_first hba]
  ac_rfl

/- The scaled residual of two normalized rising factorials is `(X - 1) * F a`. -/
private theorem residual {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    C (gamma a b) * (h (a + 1) - h a * v b) = d₂ a := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have ha' : (a : ℚ) + 1 ≠ 0 := by positivity
  have hf : (a.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have hab : (a : ℚ) + 1 - b ≠ 0 := by
    have : (b : ℚ) ≤ a := by exact_mod_cast hba
    linarith
  apply Polynomial.funext
  intro x
  simp only [h, v, d₂, F, gamma, ascPochhammer_succ_right, eval_mul, eval_sub, eval_add,
    eval_C, eval_X, eval_natCast, eval_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    Nat.cast_sub hb]
  field_simp [hb', ha', hf, hab]
  ring

/- The row operation clears the lower left entry, and the column operation clears
    the upper right entry without changing the diagonal. -/
private theorem transform {a b : ℕ} (h0 : s b * h (b - 1) = d₁ b)
    (h1 : s b * h b = d₁ b * v b) (hq : u a b * d₁ b = h a)
    (hr : Polynomial.C (gamma a b) * (h (a + 1) - h a * v b) = d₂ a) :
    P a b * A a b * Q b = Matrix.diagonal ![d₁ b, d₂ a] := by
  have hPA : P a b * A a b = !![d₁ b, d₁ b * v b; 0, d₂ a] := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_two]
    · simpa [P, A] using h0
    · simpa [P, A] using h1
    · calc
        _ = Polynomial.C (gamma a b) * (h a - u a b * (s b * h (b - 1))) := by
          change Polynomial.C _ * h a + -(Polynomial.C _ * u a b * s b) * h (b - 1) = _
          ring
        _ = 0 := by rw [h0, hq, sub_self, mul_zero]
    · calc
        _ = Polynomial.C (gamma a b) * (h (a + 1) - u a b * (s b * h b)) := by
          change Polynomial.C _ * h (a + 1) + -(Polynomial.C _ * u a b * s b) * h b = _
          ring
        _ = d₂ a := by rw [h1, ← mul_assoc (u a b), hq, hr]
  rw [hPA]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]

/- Both change - of - basis matrices are invertible over the polynomial ring. -/
private theorem transform_units {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    IsUnit (P a b) ∧ IsUnit (Q b) := by
  have hP : (P a b).det = -s b * C (gamma a b) := by
    simp [P, Matrix.det_fin_two_of, neg_mul]
  have hQ : (Q b).det = 1 := by simp [Q, Matrix.det_fin_two_of]
  have hb' : 0 < (b : ℚ) := by exact_mod_cast (Nat.zero_lt_of_lt hb)
  have hba' : (b : ℚ) ≤ a := by exact_mod_cast hba
  have hden : 0 < (a : ℚ) + 1 - b := by linarith
  have hγ : gamma a b ≠ 0 := by
    unfold gamma
    exact div_ne_zero (neg_ne_zero.mpr (by positivity)) hden.ne'
  have hc : IsUnit (-(((b - 1).factorial : ℚ)) * gamma a b) := by
    apply isUnit_iff_ne_zero.mpr
    exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) hγ
  constructor
  · apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [hP]
    simpa only [s, map_mul, map_neg] using hc.map (C : ℚ →+* Pol)
  · apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [hQ]
    exact isUnit_one

/-- **Binomial evaluation of the specialized two-row Jacobi–Trudi matrix.**

At a natural number $n$, each $h_r(X)$ in the matrix evaluates to $\binom{n+r-1}{r}$.

Source: R. P. Stanley, *The Smith normal form of a specialized Jacobi–Trudi matrix*, European
Journal of Combinatorics 62 (2017), 178–182, [DOI](https://doi.org/10.1016/j.ejc.2016.12.008),
read in [arXiv:1508.04746v2, (1.1), p. 2](https://arxiv.org/pdf/1508.04746v2#page=2).
The evaluation at zero, with $h_0=1$, is also proved here. -/
public theorem eval_matrix (a b n : ℕ) :
    let f (r : ℕ) := ((n + r - 1).choose r : ℚ)
    (twoRowJacobiTrudi a b).map (evalRingHom (n : ℚ)) = !![f a, f (a + 1); f (b - 1), f b] := by
  dsimp only
  ext i j : 1
  fin_cases i <;> fin_cases j <;> exact complete_at_nat _ n

/-- **Monic Smith factors for two-row specialized Jacobi–Trudi matrices.**

For $a\ge b\ge1$, let $F_r(X)=\prod_{j=0}^{r-1}(X+j)$. The monic factors are $F_{b-1}$
from the second diagonal hook and $(X-1)F_a$ from the first. The first divides the second;
in particular it is $1$ when $b=1$. The displayed changes of basis are over $\mathbb Q[X]$.

Source: R. P. Stanley, *The Smith normal form of a specialized Jacobi–Trudi matrix*, European
Journal of Combinatorics 62 (2017), 178–182, [DOI](https://doi.org/10.1016/j.ejc.2016.12.008),
read in [arXiv:1508.04746v2, Theorem 1.1, p. 2](https://arxiv.org/pdf/1508.04746v2#page=2).
The factors are Stanley's diagonal-hook formula for the partition $(a,b)$ at size two. The
specific unimodular witnesses and the identity for their product are proved here. -/
public theorem smith_form {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    let d₁ := ascPochhammer ℚ (b - 1)
    let d₂ := (X - 1) * ascPochhammer ℚ a
    let (P, Q) := transforms a b
    IsUnit P ∧ IsUnit Q ∧ P * twoRowJacobiTrudi a b * Q = Matrix.diagonal ![d₁, d₂] ∧
      d₁.Monic ∧ d₂.Monic ∧ d₁ ∣ d₂ := by
  obtain ⟨hP, hQ⟩ := transform_units hb hba
  obtain ⟨hm₁, hm₂⟩ := monic_hooks a b
  exact ⟨hP, hQ, transform (s_mul_short b) (s_mul_long hb) (u_mul_first hba) (residual hb hba),
    hm₁, hm₂, hook_divides hba⟩

end TwoRowJacobiTrudi

end Matrix
