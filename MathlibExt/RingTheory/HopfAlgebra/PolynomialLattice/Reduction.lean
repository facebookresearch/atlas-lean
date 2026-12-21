/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.PolynomialLattice.Lift
public import MathlibExt.RingTheory.HopfAlgebra.PolynomialLattice.Endpoints
import Mathlib.Tactic

/-!
# Reading the integral operations in the bases after reduction modulo p
-/

public noncomputable section
open Module Polynomial
open scoped TensorProduct
namespace PolynomialLattice
variable (s : Nat.Primes → ℕ → Bool) (p : Nat.Primes)
local notation "D" => denominator s
local notation "r" => reciprocal D
local notation "K" => ZMod p.val

lemma selected_ne (n : ℕ) : r n ≠ 0 := inv_ne_zero (by exact_mod_cast (denom_pos s n).ne')

def multiplyTerm (i j : ℕ) : lattice r :=
  let h := admissible s
  ⟨(generator r i).val * (generator r j).val, ((reciprocal_closed h.pos h.zero h.one).mpr h).mul
    _ (generator r i).property _ (generator r j).property⟩

lemma term_eq (i j : ℕ) : multiplyTerm s i j = (productCoeff D i j : ℤ) • generator r (i + j) :=
  Subtype.ext (marked_product (admissible s) i j)

lemma lift_read (n i j : ℕ) (w : lattice r ⊗[ℤ] lattice r)
    (hw : tensorComparison (lattice r) w = delta (generator r n).val) :
    let b := monomialBasis r (selected_ne s)
    (b.tensorProduct b).repr w (i,j) = if i + j = n then (coproductCoeff D i j : ℤ) else 0 := by
  intro b; have e := tensor_coordinate r (selected_ne s) w i j; rw [hw] at e
  have hn := mul_ne_zero (selected_ne s i) (selected_ne s j)
  by_cases h : i + j = n
  · subst n; rw [marked_coproduct (admissible s)] at e; rw [ite_eq_left rfl]
    exact_mod_cast (mul_right_cancel₀ hn e).symm
  · rw [delta_read] at e
    change _ * (monomial n _).coeff (i + j) = _ at e
    rw [coeff_monomial_of_ne _ h, mul_zero] at e
    rw [ite_eq_right h]; exact_mod_cast (mul_eq_zero.mp e.symm).resolve_right hn

/-- **Marked tensor-basis coordinates of multiplication and primitive comultiplication modulo p.**
Write $e_n=x^n/d_n$ for the marked generators. After extension of scalars to $\mathbb F_p$,
the class of the integral product $e_i e_j$ has
coordinate $d_{i + j}/(d_i d_j)$ in degree $i + j$. The integral lift of $\Delta e_n$ has reduced
coordinate $\binom{i + j}{i}d_i d_j/d_n$ at $(i,j)$ if $i + j=n$, and zero elsewhere. The quotients
are taken in the integers before reducing, including when some $d_i$ are divisible by $p$.

Source: Derived here for the reduction question posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 16, printed p. 292. -/
lemma tensor_tables (i j n : ℕ) (w : lattice r ⊗[ℤ] lattice r)
    (hw : tensorComparison (lattice r) w = delta (generator r n).val) :
    let b := monomialBasis r (selected_ne s)
    (b.baseChange K).repr (1 ⊗ₜ[ℤ] multiplyTerm s i j) (i + j) = (productCoeff D i j : K) ∧
    ((b.tensorProduct b).baseChange K).repr (1 ⊗ₜ[ℤ] w) (i,j) =
      if i + j = n then (coproductCoeff D i j : K) else 0 := by
  intro b; constructor
  · rw [Basis.baseChange_repr_tmul, term_eq, ← basis_apply r (selected_ne s)]; change
      b.repr ((productCoeff D i j : ℤ) • b (i + j)) (i + j) • (1 : K) = _
    simp [zsmul_eq_mul]
  · rw [Basis.baseChange_repr_tmul, lift_read s n i j w hw]; split_ifs <;> simp [zsmul_eq_mul]

end PolynomialLattice
