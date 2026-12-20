/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Independence of symmetric overlapping source labels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, independent-bit sources and Definitions 6.1–6.2, pp. 168–169; §6.1.2, Definition 6.7, p.
171. Vadhan discusses extracting from independent inputs and defines collision probability.
Adjacent labels here reuse a symbol.
-/

@[expose] public section
namespace MathlibExt.Probability.SymmetricOverlapOutputIid
open Finset
variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]

/-- **Mass of an output word when adjacent labels reuse an input.** For weights `p` on `X`,
a label table `T`, a word `s` and an initial symbol `x`, `conditional p T s x` is the sum,
over the input sequences continuing from `x` whose successive pair labels spell `s`, of the
product of the weights of the new inputs. When `p` is a probability vector on `X`
(nonnegative, summing to 1), it reads as the probability that the labels emitted from `x`
spell `s`, when a new independent input is drawn at each step, the label of the ordered pair
is emitted and its second symbol is the next starting point; no output independence is
presumed. The definition itself is the weighted sum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, independent-bit sources and Definitions 6.1–6.2, pp. 168–169; §6.1.2, Definition 6.7, p.
171. Vadhan distinguishes independent inputs from extracted outputs. The adjacent-pair device
here retains one old input between steps. -/
noncomputable def conditional (p : X → ℝ) (T : X → X → A) : List A → X → ℝ
  | [],_ => 1
  | a::s,x => ∑ y,if T x y=a then p y*conditional p T s y else 0

/-- **One collision equality detects independence at every length.** Start a symmetric
pair-label rule on iid symbols from a finite law, allowing zero-mass symbols. The actual
probability that neighboring outputs agree is the independent-output collision baseline
plus an average squared deviation of the conditional label laws. Zero excess is equivalent
to those laws being constant on positive-mass input rows. It is also equivalent to every
finite output word having product mass. Symmetry identifies the incoming and outgoing
label laws at their shared input.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, independent-bit sources and Definitions 6.1–6.2, pp. 168–169; §6.1.2, Definition 6.7, p.
171. The source defines collision probability as a measure of randomness. The shared-input
diagnostic here certifies independence of outputs, not that their common marginal is uniform. -/
theorem diagnostic (p : X → ℝ) (pn : ∀ x, 0 ≤ p x) (norm : ∑ x, p x = 1)
    (T : X → X → A) (sym : ∀ x y, T x y = T y x) :
    let row := fun x a ↦ ∑ y,if T x y=a then p y else 0
    let m := fun a ↦ ∑ x,p x*row x a
    let prob := fun s ↦ ∑ x,p x*conditional p T s x
    let coll := ∑ a : A,prob [a,a]; let independent := ∑ a,(m a)^2
    coll-independent=(∑ a,∑ x,p x*(row x a-m a)^2) ∧
      (coll=independent ↔ ∀ x,0 < p x → ∀ a,row x a=m a) ∧
      (coll=independent ↔ ∀ s,prob s=(s.map m).prod) := by
  classical
  intro row m prob coll independent
  have two a : prob [a,a]=∑ y,p y*(row y a)^2 := by
    have one x : conditional p T [a] x=row x a := by simp [conditional,row]
    change (∑ x,p x*(∑ y,if T x y=a then p y*conditional p T [a] y else 0))=_
    simp_rw [one,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro y _
    have e x : p x*(if T x y=a then p y*row y a else 0)=(if T y x=a then p x else 0)*
        (p y*row y a) := by
      rw [sym x y]; split_ifs <;> ring
    simp_rw [e,← sum_mul]; change row y a*(p y*row y a)=_; ring
  have eq : coll-independent=∑ a,∑ x,p x*(row x a-m a)^2 := by
    dsimp only [coll,independent]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro a _; rw [two]
    have pt x : p x*(row x a-m a)^2=p x*(row x a)^2-2*m a*(p x*row x a)+p x*(m a)^2 := by ring
    simp_rw [pt,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,norm]; dsimp [m]; ring
  have rowEq : coll=independent ↔ ∀ x,0 < p x → ∀ a,row x a=m a := by
    constructor
    · intro h x hx a; rw [h,sub_self] at eq
      have nn a x : 0 ≤ p x*(row x a-m a)^2 := mul_nonneg (pn x) (sq_nonneg _)
      have h₁ := (sum_eq_zero_iff_of_nonneg (fun a _ ↦ sum_nonneg (fun x _ ↦ nn a x))).mp
        eq.symm a (mem_univ _)
      have h₂ := (sum_eq_zero_iff_of_nonneg (fun x _ ↦ nn a x)).mp h₁ x (mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h₂).resolve_left hx.ne'))
    · intro rows; have zero a x : p x*(row x a-m a)^2=0 := by
        by_cases h : p x=0; · simp [h]
        rw [rows x (lt_of_le_of_ne (pn x) (Ne.symm h)) a]; ring
      simp_rw [zero,sum_const_zero] at eq; linarith
  refine ⟨eq,rowEq,⟨?_,?_⟩⟩
  · intro hit s; have rows := rowEq.mp hit
    have con (s : List A) x (pos : 0 < p x) : conditional p T s x=(s.map m).prod := by
      induction s generalizing x with
      | nil => simp [conditional]
      | cons a s ih =>
        have t y : (if T x y=a then p y*conditional p T s y else 0)=
            (if T x y=a then p y else 0)*(s.map m).prod := by
          by_cases z : p y=0; · simp [z]
          rw [ih y (lt_of_le_of_ne (pn y) (Ne.symm z))]; split_ifs <;> simp
        simp only [conditional,List.map_cons,List.prod_cons]; simp_rw [t,← sum_mul]
        rw [← rows x pos a]
    have valid x : p x*conditional p T s x=p x*(s.map m).prod := by
      by_cases z : p x=0; · simp [z]
      rw [con s x (lt_of_le_of_ne (pn x) (Ne.symm z))]
    dsimp [prob]; simp_rw [valid]; rw [← sum_mul,norm,one_mul]
  · intro iid; dsimp only [coll,independent]; apply sum_congr rfl; intro a _; rw [iid]; simp [sq]

end MathlibExt.Probability.SymmetricOverlapOutputIid
