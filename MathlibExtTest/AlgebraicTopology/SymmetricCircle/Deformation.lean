/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SymmetricCircle.Deformation

/-! # Tests for finite symmetric powers of the circle -/

noncomputable section

open AlgebraicTopology.SymmetricCircle Polynomial Set
open scoped unitInterval Polynomial

namespace CirclePowerTest

private def pair (a b : Circle) : Stage 2 := Sym.ofVector (List.Vector.ofFn ![a, b])
private def ii : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
private def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

private lemma pair_product (a b : Circle) : multiply 2 (pair a b) = a * b := by
  rw [pair, multiply_tuple, Fin.prod_univ_two]; rfl

private lemma pair_coeff (a b : Circle) (i : Fin 2) :
    (polynomialCoordinates 1 (includeCircle 2 (pair a b))).val i =
      ((X + C (a : ℂ)) * (X + C (b : ℂ))).coeff i := by
  unfold pair; rw [include_tuple_coeff, Fin.prod_univ_two]; rfl

private lemma linear_coeff (a b : Circle) :
    (polynomialCoordinates 1 (includeCircle 2 (pair a b))).val 1 = (a : ℂ) + b := by
  rw [pair_coeff]; simp [mul_coeff_one, add_comm]

private lemma constant_coeff (a b : Circle) :
    (polynomialCoordinates 1 (includeCircle 2 (pair a b))).val 0 = (a : ℂ) * b := by
  rw [pair_coeff]; simp

private lemma padded (q : Circle) : pad 1 q = pair q 1 := by
  rw [pad_eq]; change Sym.ofVector (List.Vector.ofFn _) = Sym.ofVector (List.Vector.ofFn _)
  congr 2; funext j; fin_cases j <;> rfl

-- A repeated point really separates during the deformation. At t=1/2 the
-- polynomial is T²+1. Its two entries are i and -i, not the repeated point
-- -1 at t=0 or the repeated point 1 at t=1. Their product stays exactly 1.
example : deformation 1 (half, pair (-1) (-1)) = pair ii (-ii) ∧
    pair ii (-ii) ≠ pair (-1) (-1) ∧ pair ii (-ii) ≠ pad 1 1 := by
  have ni : ((-ii : Circle) : ℂ) = -Complex.I := Circle.coe_neg ii
  have prod : multiply 2 (pair (-1) (-1)) = 1 := by rw [pair_product]; simp
  constructor
  · apply deformation_eq_of_coeff; intro i; rw [prod, padded]
    let avg (x y : ℂ) := (1 - (half : ℝ)) • x + (half : ℝ) • y
    fin_cases i
    · refine (constant_coeff ii (-ii)).trans (Eq.trans ?_
        (congrArg₂ avg (constant_coeff (-1) (-1)).symm (constant_coeff 1 1).symm))
      norm_num [avg, half, Complex.real_smul, ni, show (ii : ℂ) = Complex.I from rfl]
    · refine (linear_coeff ii (-ii)).trans (Eq.trans ?_
        (congrArg₂ avg (linear_coeff (-1) (-1)).symm (linear_coeff 1 1).symm))
      norm_num [avg, half, Complex.real_smul, ni, show (ii : ℂ) = Complex.I from rfl]
  · constructor
    · intro h
      have e := congrArg (fun s : Stage 2 => (polynomialCoordinates 1 (includeCircle 2 s)).val 1) h
      rw [linear_coeff, linear_coeff] at e; norm_num [ni, show (ii : ℂ) = Complex.I from rfl] at e
    · rw [padded]; intro h
      have e := congrArg (fun s : Stage 2 => (polynomialCoordinates 1 (includeCircle 2 s)).val 1) h
      rw [linear_coeff, linear_coeff] at e; norm_num [ni, show (ii : ℂ) = Complex.I from rfl] at e

-- A nonunit tuple with multiplicity: the multiset behind the monic polynomial
-- (T+2)²(T-3) has negative-root entries 2,2,-3 and constant coefficient -12.
private def nz (z : ℂ) (h : z ≠ 0) : Nonzero := ⟨z, h⟩
private def triple : Punctured 3 :=
  Sym.ofVector (List.Vector.ofFn ![nz 2 (by norm_num), nz 2 (by norm_num), nz (-3) (by norm_num)])

private lemma triple_const : (polynomialCoordinates 2 triple).val 0 = -12 := by
  rw [triple, coordinates_tuple, Fin.prod_univ_succ, Fin.prod_univ_two]; norm_num [nz]

-- Recover all three roots of the polynomial from its coordinates with the
-- sign convention of the factors T+a. In particular -2 occurs twice, not once.
example : let c := polynomialCoordinates 2 triple
    ((X : ℂ[X]) ^ 3 + ofFn 3 c.val).roots = {(-2 : ℂ), -2, 3} := by
  intro c; rw [roots_inverse, show (polynomialCoordinates 2).symm c = triple from
    (polynomialCoordinates 2).symm_apply_apply triple]
  have tr : triple.val = {nz 2 (by norm_num), nz 2 (by norm_num), nz (-3) (by norm_num)} := rfl
  rw [tr]; simp [nz]

-- Radial projection changes the magnitude of this constant coefficient but
-- not its phase: two copies of +2 and one of -3 give a half-turn, not +1.
example : multiply 3 (normalize 3 triple) = -1 := by
  apply Circle.ext; rw [multiply_normalize, triple_const]; norm_num

-- Fiber preservation is stronger than identifying the homotopy type. A
-- half-turn fiber is inhabited, contractible, and distinct from the identity
-- fiber; the padded point stays fixed even at intermediate times.
example (n : ℕ) (t : I) : ContractibleSpace ((multiply (n + 1)) ⁻¹' {(-1 : Circle)}) ∧
    multiply _ (deformation n (t, pad n (-1))) ≠ 1 ∧
    deformation n (t, pad n (-1)) = pad n (-1) := by
  refine ⟨contractible_fiber n _, ?_, (deformation_over n t).2 _⟩
  rw [(deformation_over n t).1, multiply_pad]; exact Circle.neg_ne_self 1

end CirclePowerTest
