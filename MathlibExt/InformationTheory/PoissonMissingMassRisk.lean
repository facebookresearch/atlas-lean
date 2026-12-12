/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real

/-- **Exact squared error for singleton prediction of missing mass under Poisson sampling.**
Let each symbol of mass $p$ have an independent count of mean $tp$, with $t>0$.
Estimate the total mass of unobserved symbols by the number of singleton counts divided
by $t$. The error contribution of a symbol is $-p$ for count zero, $1/t$ for count one,
and zero otherwise. Averaging squared error at any initial offset $x$ yields $x^2$ plus
the sum of $e^{-tp}(p^2+p/t)$ over the alphabet. Hence the estimator is unbiased and its
mean squared error is at most $1/t$ for a normalized law. The recursion below averages
independent counts, not iid draws of a fixed sample size.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.10(a), p. 665, asks about distribution estimation when a
positive-mass symbol may go unseen. The Poisson-sampling singleton risk formula here is
derived separately, not attributed to the exercise's divergence calculation.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem poisson_missing_mass_risk (t : ℝ) (ht : 0 < t) (ps : List ℝ)
    (hp : ∀ p ∈ ps, 0 ≤ p) :
    let step := fun (p : ℝ) (F : ℝ → ℝ) x => exp (-(t*p))*F (x-p) +
      (t*p)*exp (-(t*p))*F (x+1/t) + (1-exp (-(t*p))-(t*p)*exp (-(t*p)))*F x
    let V := (ps.map fun p => exp (-(t*p))*(p^2+p/t)).sum
    (∀ x, ps.foldr step id x = x) ∧ (∀ x, ps.foldr step (fun y => y^2) x = x^2+V) ∧
      V ≤ ps.sum/t := by
  intro step V
  have bound p (h : 0 ≤ p) : exp (-(t*p))*(p^2+p/t) ≤ p/t := by
    rw [exp_neg,←div_eq_inv_mul]; apply (div_le_iff₀ (exp_pos _)).mpr
    have e := add_one_le_exp (t*p)
    have z := mul_le_mul_of_nonneg_left e (div_nonneg h ht.le)
    convert z using 1; field_simp
  have first (xs : List ℝ) (x : ℝ) : xs.foldr step id x = x := by
    induction xs generalizing x with
    | nil => rfl
    | cons p xs ih => simp only [List.foldr_cons,step,ih]; field_simp [ht.ne']; ring
  have second (xs : List ℝ) (x : ℝ) : xs.foldr step (fun y => y^2) x =
      x^2+(xs.map fun p => exp (-(t*p))*(p^2+p/t)).sum := by
    induction xs generalizing x with
    | nil => simp
    | cons p xs ih => simp only [List.foldr_cons,step,ih,List.map_cons,List.sum_cons]
                      field_simp [ht.ne']; ring
  refine ⟨first ps,second ps,?_⟩; dsimp only [V]
  induction ps with
  | nil => simp
  | cons p xs ih =>
    simp only [List.map_cons,List.sum_cons,add_div]
    exact add_le_add (bound p (hp p (by simp))) (ih (fun q hq => hp q (by simp [hq])))

end InformationTheory
