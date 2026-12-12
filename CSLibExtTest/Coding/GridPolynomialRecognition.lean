/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.GridPolynomialRecognition
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

open MvPolynomial Cslib.CodingTheory.ReedMuller.Grid

namespace CSLibExtTest.Coding.GridPolynomialRecognition

private abbrev P := MvPolynomial (Fin 2) (ZMod 3)

private lemma degree_product (k : ℕ) : ((X 0 : P) ^ k * X 1).totalDegree = k + 1 := by
  rw [X_pow_eq_monomial, show (X 1 : P) = monomial (Finsupp.single 1 1) 1 from rfl,
    monomial_mul_monomial, one_mul, totalDegree_monomial _ one_ne_zero]
  change (Finsupp.degree (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 1)) = k + 1
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single]

/-- **Ternary table with minimum degree three.** On the full two-variable grid over the
three-element field, the table $x^2y$ is rejected at cutoff two and recovered as $X^2Y$
at cutoff three, even though $3=q$. The distinct polynomial $X^4Y$ gives the identical table.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.4, Exercise 13.6, p. 287, asks about $r<m(q-1)-1$. This ternary
two-variable example tests the local recognizer also at $r=3$, outside that printed range. -/
public theorem ternary_table :
    let g := fun x : Fin 2 → ZMod 3 ↦ x 0 ^ 2 * x 1
    let f := (X 0 : MvPolynomial (Fin 2) (ZMod 3)) ^ 2 * X 1
    let h := (X 0 : MvPolynomial (Fin 2) (ZMod 3)) ^ 4 * X 1
    recognize 2 g = none ∧ recognize 3 g = some f ∧ h ≠ f ∧ ∀ x, eval x h = g x := by
  intro g f h
  have hf : f ∈ restrictDegree (Fin 2) (ZMod 3) (Fintype.card (ZMod 3) - 1) := by
    rw [ZMod.card, mem_restrictDegree]
    intro s hs i
    change s ∈ ((X 0 : P) ^ 2 * X 1).support at hs
    rw [X_pow_eq_monomial, show (X 1 : P) = monomial (Finsupp.single 1 1) 1 from rfl,
      monomial_mul_monomial] at hs
    obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hs)
    fin_cases i <;> norm_num [Finsupp.single_apply, Finsupp.add_apply]
  have he : interpolate g = f := ((interpolate_spec g).2.2 f hf fun x ↦ by simp [g, f]).symm
  have hd : f.totalDegree = 3 := degree_product 2
  have hh : h.totalDegree = 5 := degree_product 4
  refine ⟨?_, ?_, fun h' ↦ by rw [h', hd] at hh; contradiction, fun x ↦ ?_⟩
  · have hn : ¬g ∈ Cslib.CodingTheory.ReedMuller.code (ZMod 3) (Fin 2) 2 := by
      rw [Cslib.CodingTheory.ReedMuller.mem_code_iff]
      rintro ⟨p, hp, hEval⟩
      have hle := (reduction_spec p).1.trans hp
      rw [_root_.funext hEval, he, hd] at hle; omega
    exact (recognize_spec 2 g).2.mpr (fun h ↦ hn (Cslib.CodingTheory.ReedMuller.mem_code_iff.mpr h))
  · rw [← he]
    exact (recognize_spec 3 g).1.mpr (Cslib.CodingTheory.ReedMuller.mem_code_iff.mpr
      ⟨f, hd.le, fun x ↦ by simp [f, g]⟩)
  · change eval x ((X 0 : P) ^ 4 * X 1) = _
    simp only [map_mul, map_pow, eval_X, g, show 4 = 3 + 1 by decide, pow_succ (x 0) 3,
      ZMod.pow_card, sq]

end CSLibExtTest.Coding.GridPolynomialRecognition
