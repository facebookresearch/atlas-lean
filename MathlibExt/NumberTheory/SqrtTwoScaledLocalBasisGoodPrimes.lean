/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.Ring

/-! # A scaled basis at the good primes of the field of square root of two -/

namespace MetaMathlibExt
open NumberField Matrix
open scoped NumberField Matrix

/-- **A scaled basis of the square-root-of-two field gives the same lattice at good primes.**
Let $K$ be a number field of degree $2$ over $\mathbb Q$ and $t\in K$ with $t^2=2$. The trace
Gram matrix of $(1/3,2t)$ over $\mathbb Q$ is diagonal with entries $2/9$ and $16$, and its
discriminant is $32/9$. For every prime $p\ne2,3$, in $\mathbb Q_p\otimes_{\mathbb Q}K$ the
$\mathbb Z_p$-span of $(1/3)\cdot1$ and $2\cdot(1\otimes t)$ equals the $\mathbb Z_p$-span of $1$
and $1\otimes t$. This is the change-of-basis part of the source example; the declaration does
not identify either span with the product of the valuation rings at the primes above $p$.

Source: W. Stein, [*Algebraic Number Theory, a Computational Approach*](https://wstein.org/books/ant/ant.pdf),
§18.1, Example 18.1.7, p. 184, following Lemma 18.1.6. -/
public theorem sqrt_two_scaled_local_basis_good_primes {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (t : K) (ht : t ^ 2 = 2) (p : ℕ) [Fact p.Prime]
    (h₂ : p ≠ 2) (h₃ : p ≠ 3) :
    Algebra.traceMatrix ℚ ![(1 / 3 : K), 2 * t] = !![2 / 9, 0; 0, 16] ∧
      Algebra.discr ℚ ![(1 / 3 : K), 2 * t] = 32 / 9 ∧
      let V := TensorProduct ℚ ℚ_[p] K
      let u : V := TensorProduct.tmul ℚ (1 : ℚ_[p]) t
      Submodule.span ℤ_[p] ({(1 / 3 : ℚ_[p]) • (1 : V), (2 : ℚ_[p]) • u} : Set V) =
        Submodule.span ℤ_[p] ({1, u} : Set V) := by
  have tr := trace_add_mul hK (m := 2) (by simpa using ht) Int.prime_two.squarefree (by norm_num)
  have gram : Algebra.traceMatrix ℚ ![(1/3:K),2*t]=!![2/9,0;0,16] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Algebra.traceMatrix_apply,
      Algebra.traceForm_apply,of_apply]
    · have H := tr (1/9) 0; norm_num at H ⊢; convert H using 2
    · have H := tr 0 (2/3); norm_num at H ⊢; convert H using 2; ring
    · have H := tr 0 (2/3); norm_num at H ⊢; convert H using 2; ring
    · change Algebra.trace ℚ K (2*t*(2*t))=16
      rw [show 2*t*(2*t)=8 by linear_combination 4*ht]; have H := tr 8 0; norm_num at H; exact H
  refine ⟨gram,?_,?_⟩
  · rw [Algebra.discr_def,gram,det_fin_two]; norm_num
  · dsimp only
    let V := TensorProduct ℚ ℚ_[p] K
    let u : V := TensorProduct.tmul ℚ (1:ℚ_[p]) t
    let M := Submodule.span ℤ_[p] ({(1/3:ℚ_[p]) • (1:V),(2:ℚ_[p]) • u} : Set V)
    let L := Submodule.span ℤ_[p] ({1,u} : Set V)
    have unit (n : ℕ) (h : ¬p ∣ n) : IsUnit (n:ℤ_[p]) := by
      apply PadicInt.isUnit_iff.mpr
      change ‖(n:ℚ_[p])‖=1; have E := Padic.eq_padicNorm (p:=p) (n:ℚ)
      push_cast at E; rw [E,(padicNorm.nat_eq_one_iff n).mpr h]; norm_num
    have U := unit 2 (fun h ↦ h₂ (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left
      (Fact.out : p.Prime).ne_one))
    have W := unit 3 (fun h ↦ h₃ (((Nat.dvd_prime Nat.prime_three).mp h).resolve_left
      (Fact.out : p.Prime).ne_one))
    obtain ⟨b,eb⟩ := U; obtain ⟨c,ec⟩ := W
    have bc : ((b:ℤ_[p]):ℚ_[p])=2 := by rw [eb]; norm_cast
    have cc : ((c:ℤ_[p]):ℚ_[p])=3 := by rw [ec]; norm_cast
    have inv (a : ℤ_[p]ˣ) : (((a⁻¹:ℤ_[p]ˣ):ℤ_[p]):ℚ_[p])=(((a:ℤ_[p]):ℚ_[p]))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left; rw [← PadicInt.coe_mul]; simp
    have lift (a : ℤ_[p]) (v : V) : a • v = (a:ℚ_[p]) • v := by rfl
    change M=L; apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro z (rfl|h)
    · rw [one_div,← cc,← inv,← lift]; exact L.smul_mem _ (Submodule.subset_span (by simp))
    · obtain rfl := Set.mem_singleton_iff.mp h; rw [← bc,← lift]
      exact L.smul_mem _ (Submodule.subset_span (by simp))
    · have H := M.smul_mem (c:ℤ_[p]) (Submodule.subset_span (by simp) : (1/3:ℚ_[p]) • (1:V) ∈ M)
      rw [lift,smul_smul,cc] at H; norm_num at H; exact H
    · obtain rfl := Set.mem_singleton_iff.mp h
      have H := M.smul_mem ((b⁻¹:ℤ_[p]ˣ):ℤ_[p])
        (Submodule.subset_span (by simp) : (2:ℚ_[p]) • u ∈ M)
      rw [lift,smul_smul,inv,bc] at H; norm_num at H; exact H

end MetaMathlibExt
