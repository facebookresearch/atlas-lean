/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset Real

/-- **The Hellinger Bayes action is the normalized square of the posterior mean root.**
At a fixed observation, average the square roots of the candidate probability vectors with
the posterior weights, giving a vector $a$. Write $Z$ for its Euclidean norm, assumed
positive. The unique optimal predictive law for squared Hellinger loss (the sum of squared
root differences, without a factor of one half) has coordinates $(a_i/Z)^2$. Its posterior
risk is $2(1-Z)$. The excess risk of any other law is exactly $Z$ times the squared
Hellinger loss to this optimizer. Zero-probability coordinates are allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.6, pp. 661–662, asks for Bayes actions under divergence losses.
The squared Hellinger action and exact excess-risk identity for finite alphabets are derived
here, not the Pearson and relative-entropy formulas asked for there.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem hellinger_posterior_centroid {T X : Type*} [Fintype T] [Fintype X]
    (π : T → ℝ) (p : T → X → ℝ) (hp : ∀ t x, 0 ≤ p t x) (hn : ∀ t, ∑ x, p t x = 1)
    (hw : ∀ t, 0 ≤ π t) (hπ : ∑ t, π t = 1) :
    let a := fun x => ∑ t, π t * sqrt (p t x)
    let Z := sqrt (∑ x, (a x)^2)
    let u := fun x => (a x / Z)^2
    let H := fun (q r : X → ℝ) => ∑ x, (sqrt (q x) - sqrt (r x))^2
    let V := fun q => ∑ t, π t * H (p t) q
    0 < Z → (∀ x, 0 ≤ u x) ∧ (∑ x, u x) = 1 ∧ V u = 2*(1-Z) ∧
      ∀ q : X → ℝ, (∀ x, 0 ≤ q x) → (∑ x, q x) = 1 →
        V q = 2*(1-Z) + Z * H u q ∧ (V q = V u ↔ q = u) := by
  intro a Z u H V hz
  have ha x : 0 ≤ a x := sum_nonneg fun t _ => mul_nonneg (hw t) (sqrt_nonneg _)
  have zsq : Z^2 = ∑ x, (a x)^2 := sq_sqrt (sum_nonneg fun x _ => sq_nonneg _)
  have hu x : 0 ≤ u x := sq_nonneg _
  have root x : sqrt (u x) = a x / Z := sqrt_sq (div_nonneg (ha x) hz.le)
  have un : ∑ x, u x = 1 := by
    dsimp only [u]; simp_rw [div_pow,←sum_div,←zsq]; exact div_self (pow_ne_zero _ hz.ne')
  have inner (b q : X → ℝ) (hb : ∀ x, 0 ≤ b x) (hq : ∀ x, 0 ≤ q x)
      (bn : ∑ x, b x = 1) (qn : ∑ x, q x = 1) :
      H b q = 2 - 2*(∑ x, sqrt (b x)*sqrt (q x)) := by
    dsimp only [H]; simp_rw [sub_sq, sq_sqrt (hb _),sq_sqrt (hq _),mul_assoc];
    rw [sum_add_distrib,sum_sub_distrib,←mul_sum,bn,qn]; ring
  have risk (q : X → ℝ) (hq : ∀ x, 0 ≤ q x) (qn : ∑ x, q x = 1) :
      V q = 2 - 2*(∑ x, a x * sqrt (q x)) := by
    dsimp only [V]; simp_rw [fun t => inner (p t) q (hp t) hq (hn t) qn, mul_sub, sum_sub_distrib,
      ←sum_mul, hπ, one_mul]; dsimp only [a]; simp_rw [sum_mul]
    rw [sum_comm (f := fun x t => π t * sqrt (p t x) * sqrt (q x))]
    simp_rw [mul_left_comm (π _) 2, mul_sum, mul_assoc]
  have scale (q : X → ℝ) (hq : ∀ x, 0 ≤ q x) (qn : ∑ x, q x = 1) :
      V q = 2*(1-Z) + Z*H u q := by
    rw [risk q hq qn,inner u q hu hq un qn]; simp_rw [root,div_mul_eq_mul_div,←sum_div]
    field_simp [hz.ne']; ring
  have vu : V u = 2*(1-Z) := by rw [scale u hu un]; simp [H]
  refine ⟨hu,un,vu,?_⟩;intro q hq qn; refine ⟨scale q hq qn,⟨?_,fun h => by rw [h]⟩⟩
  intro eq; rw [scale q hq qn,vu] at eq
  have z : Z*H u q = 0 := by linarith only [eq]
  have h := (mul_eq_zero.mp z).resolve_left hz.ne'
  funext x; have cell := (sum_eq_zero_iff_of_nonneg
    (fun x _ => sq_nonneg (sqrt (u x)-sqrt (q x)))).mp h x (mem_univ _)
  have same := sub_eq_zero.mp (sq_eq_zero_iff.mp cell)
  calc
    q x = (sqrt (q x))^2 := (sq_sqrt (hq x)).symm
    _ = (sqrt (u x))^2 := congrArg (fun t : ℝ => t^2) same.symm
    _ = u x := sq_sqrt (hu x)

end InformationTheory
