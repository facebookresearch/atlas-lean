/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private noncomputable def weight (p : ℝ) (v : Option Bool) : ℝ :=
  match v with | none => p | some _ => (1-p)/2
private def next (u v : Option Bool) := u.or v
private lemma marginal (p q : ℝ) (s : Option Bool) :
    (∑ u : Option Bool, ∑ v : Option Bool, if next u v = s then weight p u * weight q v else 0) =
      weight (p*q) s := by
  cases s with
  | none => simp [Fintype.sum_option,next,weight]
  | some a => cases a <;> simp [Fintype.sum_option,next,weight] <;> ring

/-- **Composition law for random circuit restrictions.**
For $n$ Boolean input wires, choose independently at each wire whether it stays free or is
fixed to a fair bit. Wire $i$ stays free with probability $p_i$ in the first stage. In the
second, independently sampled stage, apply the same rule with probability $q_i$ only to
wires still free. For arbitrary real parameters $p_i,q_i$ in the unit interval, and any
real statistic on partial assignments, its mean after both stages equals its mean under a
single independent restriction with free probabilities $p_iq_i$. Assignments are represented
by a free symbol or one of two fixed bits. Earlier fixed values always take precedence.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §4.5, proof of Lemma 4.28, pp. 104–105.
The independent wire-dependent version also gives the uniform-parameter rule in the source. -/
theorem compose_circuit_restrictions (n : ℕ) (p q : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ i, q i ∈ Set.Icc 0 1)
    (F : (Fin n → Option Bool) → ℝ) :
    let mass := fun (r : Fin n → ℝ) (x : Fin n → Option Bool) =>
      ∏ i, if (x i).isNone then r i else (1 - r i) / 2
    let law := fun x => mass (fun i => p i * q i) x
    (∀ x, 0 ≤ law x) ∧ (∑ x, law x) = 1 ∧
      (∑ x : Fin n → Option Bool, ∑ y : Fin n → Option Bool,
        mass p x * mass q y * F (fun i => (x i).or (y i))) = ∑ z, law z * F z := by
  classical
  intro mass law
  have eqw (r : ℝ) (a : Option Bool) : (if a.isNone then r else (1-r)/2) = weight r a := by
    cases a <;> rfl
  have pos (x) : 0 ≤ law x := by
    apply prod_nonneg; intro i _; split
    · exact mul_nonneg (hp i).1 (hq i).1
    · have h := mul_le_mul (hp i).2 (hq i).2 (hq i).1 zero_le_one; linarith
  have norm : (∑ x, law x) = 1 := by
    dsimp only [law,mass]; simp_rw [eqw]; rw [← Fintype.prod_sum]
    have one i : (∑ v : Option Bool, weight (p i*q i) v) = 1 := by
      simp [Fintype.sum_option,weight]; ring
    simp [one]
  refine ⟨pos,norm,?_⟩
  let e : ((Fin n → Option Bool) × (Fin n → Option Bool)) ≃ (Fin n → Option Bool × Option Bool) :=
    Equiv.arrowProdEquivProdArrow _ _ _ |>.symm
  let out (w : Fin n → Option Bool × Option Bool) i := next (w i).1 (w i).2
  let prob (w : Fin n → Option Bool × Option Bool) :=
    ∏ i, weight (p i) (w i).1 * weight (q i) (w i).2
  have fiber z : (∑ w, if out w = z then prob w else 0) = law z := by
    have h w : (if out w = z then prob w else 0) = ∏ i,
        if next (w i).1 (w i).2 = z i then weight (p i) (w i).1 * weight (q i) (w i).2 else 0 := by
      by_cases same : out w = z
      · simp [same,prob,show ∀ i, next (w i).1 (w i).2 = z i from congrFun same]
      · obtain ⟨i,hi⟩ := not_forall.mp (fun h => same (funext h))
        rw [ite_eq_right same,prod_eq_zero (mem_univ i) (ite_eq_right hi)]
    simp_rw [h]; rw [← Fintype.prod_sum (fun i (a : Option Bool × Option Bool) =>
      if next a.1 a.2 = z i then weight (p i) a.1 * weight (q i) a.2 else 0)]
    apply prod_congr rfl; intro i _
    rw [Fintype.sum_prod_type,eqw]; exact marginal _ _ _
  calc _ = ∑ w, prob w * F (out w) := by
             rw [← Fintype.sum_prod_type (f :=
               fun w : (Fin n → Option Bool) × (Fin n → Option Bool) =>
               mass p w.1 * mass q w.2 * F (fun i => (w.1 i).or (w.2 i)))]
             apply Fintype.sum_equiv e; intro w
             dsimp [prob,e,out,next,mass]; simp_rw [eqw]; rw [prod_mul_distrib]; rfl
       _ = ∑ z, ∑ w, if out w = z then prob w * F z else 0 := by rw [sum_comm]; simp
       _ = _ := by apply sum_congr rfl; intro z _; rw [← fiber]; simp [sum_mul,ite_mul]

end BooleanCube
