/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! # Integer arithmetization of three-literal clauses -/

@[expose] public section

namespace ClausePolynomial
open MvPolynomial Finset

private noncomputable def literal {I : Type*} (l : I × Bool) : MvPolynomial I ℤ :=
  if l.2 then X l.1 else 1 - X l.1

/-- **Clause truth polynomial.**
For a list of signed variables use one minus the product of the falsity polynomials of its
literals. An empty clause gives zero. Repeated literals need not be removed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §8.5.1 (arithmetization) and §8.5.2 (the Boolean-cube sum in the proof of Theorem
8.18), pp. 158–159, <https://theory.cs.princeton.edu/complexity/book.pdf>. This implements the
source's polynomial representation of disjunction. -/
@[no_expose] noncomputable def clause {I : Type*} (c : List (I × Bool)) : MvPolynomial I ℤ :=
  1 - (c.map fun l => 1 - literal l).prod

/-- **Multiply all clause polynomials.**
Each input term here is a clause, and the outer list is their conjunction. Multiplication
over an empty list yields one. The construction uses integer coefficients.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §8.5.1 (arithmetization) and §8.5.2 (the Boolean-cube sum in the proof of Theorem
8.18), pp. 158–159, <https://theory.cs.princeton.edu/complexity/book.pdf>. This is the product
representation before expansion into monomials. -/
noncomputable def formula {I : Type*} (cs : List (List (I × Bool))) : MvPolynomial I ℤ :=
  (cs.map clause).prod

private theorem degree_factors {I : Type*} (c : List (I × Bool)) :
    ((c.map fun l => 1 - literal l).prod).totalDegree ≤ c.length := by
  induction c with
  | nil => simp
  | cons p c ih =>
    obtain ⟨i,b⟩ := p; simp only [List.map_cons,List.prod_cons,List.length_cons]
    apply (totalDegree_mul _ _).trans
    have h : (1-literal (i,b)).totalDegree ≤ 1 := by
      apply (totalDegree_sub _ _).trans; apply max_le (by simp)
      cases b
      · exact (totalDegree_sub _ _).trans (by simp)
      · exact (totalDegree_X _).le
    omega

private theorem eval_factors {I : Type*} (x : I → Bool) (c : List (I × Bool)) :
    eval (fun i => (x i).toNat : I → ℤ) (c.map fun l => 1-literal l).prod =
      (if c.any (fun l => x l.1 == l.2) then 0 else 1) := by
  induction c with
  | nil => simp
  | cons p c ih =>
    obtain ⟨i,b⟩ := p; simp only [List.map_cons,List.prod_cons,List.any_cons,
      map_mul,map_sub,map_one,ih]
    cases b <;> by_cases h : x i = true <;> by_cases hh : c.any (fun l => x l.1 == l.2) = true <;>
      simp_all [literal]

private theorem eval_formula {I : Type*} (x : I → Bool) (cs : List (List (I × Bool))) :
    eval (fun i => (x i).toNat : I → ℤ) (formula cs) =
      if cs.all (fun c => c.any (fun l => x l.1 == l.2)) then 1 else 0 := by
  induction cs with
  | nil => simp [formula]
  | cons c cs ih =>
    change eval _ (clause c * formula cs) = _
    rw [map_mul,ih]; simp only [clause,map_sub,map_one,eval_factors,List.all_cons]
    have conj (p q : Bool) : ((1 : ℤ) - (if p then 0 else 1)) * (if q then 1 else 0) =
        (if p && q then 1 else 0) := by cases p <;> cases q <;> decide
    exact conj _ _

/-- **Degree bound and exact Boolean-cube sum.**
Let a CNF over finitely many Boolean variables have $m$ clauses of width at most three.
Its polynomial has total degree at most $3m$. At each Boolean assignment the integer value
is one on satisfaction and zero otherwise; hence the sum over all assignments counts the
models exactly, without reduction modulo a prime. Empty clauses and empty formulas are allowed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §8.5.1 (arithmetization) and §8.5.2 (the Boolean-cube sum in the proof of Theorem
8.18), pp. 158–159, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source uses the
clause product and its sum on the Boolean cube to count solutions. -/
theorem specification {I : Type*} [Fintype I] [DecidableEq I] (cs : List (List (I × Bool)))
    (width : ∀ c ∈ cs, c.length ≤ 3) :
    (formula cs).totalDegree ≤ 3*cs.length ∧
    (∀ x : I → Bool, eval (fun i => (x i).toNat : I → ℤ) (formula cs) =
      if cs.all (fun c => c.any (fun l => x l.1 == l.2)) then 1 else 0) ∧
    (∑ x : I → Bool, eval (fun i => (x i).toNat : I → ℤ) (formula cs)) =
      ((univ.filter (fun x : I → Bool =>
        cs.all (fun c => c.any (fun l => x l.1 == l.2)))).card : ℤ) := by
  classical
  refine ⟨?_,fun x => eval_formula x cs,?_⟩
  · induction cs with
    | nil => simp [formula]
    | cons c cs ih =>
      change (clause c * formula cs).totalDegree ≤ _
      apply (totalDegree_mul _ _).trans
      have h := (totalDegree_sub (1 : MvPolynomial I ℤ) _).trans
        (max_le (by simp) (degree_factors c))
      change (clause c).totalDegree ≤ c.length at h
      have u := width c (by simp); have t := ih (fun k hk => width k (by simp [hk]))
      simp only [List.length_cons]; omega
  · simp only [eval_formula]; simp

end ClausePolynomial
