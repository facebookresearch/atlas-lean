/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Block-parity laws and a balance criterion for two block products

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, block parity extractor in Proposition 6.5, p. 170; §6.1.2, Definition 6.7, p. 171. Vadhan
divides independent bits into comparable lengths under a common bias bound. The balance
criterion here is about the algebraic product of two block factors; no declaration in this file
identifies that product with a collision probability.
-/

@[expose] public section
namespace MathlibExt.Probability.HeterogeneousParityBlockBalance
open Finset
variable {I : Type*} [DecidableEq I]

/-- **Parity law of a block of independent bits.** Starting at even, append bits whose
individual odd probabilities are given in the list. The two entries are the masses of even
and odd parity. Empty blocks are allowed. Each probability must lie between zero and one
for the recursion to represent a law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, block parity extractor in Proposition 6.5, p. 170; §6.1.2, Definition 6.7, p. 171. Vadhan
uses independent bit parities as extractor coordinates. The recursion keeps the actual
heterogeneous probabilities. -/
noncomputable def parity : List ℝ → ℝ × ℝ
  | [] => (1,0)
  | p::ps => let z := parity ps; ((1-p)*z.1+p*z.2,p*z.1+(1-p)*z.2)

/-- **Block collision factor.** Twice the probability that two independent copies of
the block parity agree equals one plus the product of the squared signed biases. Signs of
individual biases therefore do not influence this collision objective.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, block parity extractor in Proposition 6.5, p. 170; §6.1.2, Definition 6.7, p. 171.
Proposition 6.5 uses a common deviation bound. This exact finite product concerns collision
rather than variation error. -/
theorem factor (ps : List ℝ) : 2*((parity ps).1^2+(parity ps).2^2)=
    1+(ps.map (fun p ↦ (1-2*p)^2)).prod := by
  have sum (xs : List ℝ) : (parity xs).1+(parity xs).2=1 := by
    induction xs with
    | nil => simp [parity]
    | cons p tail ih => simp only [parity]; linear_combination ih
  have diff (xs : List ℝ) : ((parity xs).1-(parity xs).2)^2=(xs.map (fun p ↦ (1-2*p)^2)).prod := by
    induction xs with
    | nil => norm_num [parity]
    | cons p tail ih => simp only [parity,List.map_cons,List.prod_cons]; rw [← ih]; ring
  rw [← diff]; nlinarith [congrArg (fun z : ℝ ↦ z^2) (sum ps)]

/-- **Product of two block factors.** For a real weight `w i` on each index and two finite
sets of indices `A` and `B`, the value is $(1+\prod_{i\in A} w_i)(1+\prod_{i\in B} w_i)$.
No condition is imposed on the weights or on the two sets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, block parity extractor in Proposition 6.5, p. 170; §6.1.2, Definition 6.7, p. 171.
Definition 6.7 uses collision probability. -/
noncomputable def score (w : I → ℝ) (A B : Finset I) := (1+∏ i ∈ A,w i)*(1+∏ i ∈ B,w i)

/-- **Balance criterion and exact transfer formula.** Let every weight be nonnegative, and
let `A`, `B` be disjoint and `C`, `D` be disjoint finite sets with `A ∪ B = C ∪ D`. Then
`score w A B ≤ score w C D` iff $|\prod_A w - \prod_B w| \le |\prod_C w - \prod_D w|$.
Moreover, for every `T ⊆ A`, moving `T` from `A` to `B` changes the score by
$(1-\prod_T w)(\prod_{A \setminus T} w - \prod_B w)$, that is,
`score w (A \ T) (T ∪ B) - score w A B` equals this product.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, block parity extractor in Proposition 6.5, p. 170; §6.1.2, Definition 6.7, p. 171. Vadhan
uses a fixed block-length choice. -/
theorem balance (w : I → ℝ) (nonneg : ∀ i, 0 ≤ w i) (A B C D : Finset I)
    (ab : Disjoint A B) (cd : Disjoint C D) (same : A ∪ B = C ∪ D) :
    (score w A B ≤ score w C D ↔ |(∏ i ∈ A,w i)-(∏ i ∈ B,w i)| ≤
      |(∏ i ∈ C,w i)-(∏ i ∈ D,w i)|) ∧
      ∀ T ⊆ A,score w (A \ T) (T ∪ B)-score w A B=
        (1-∏ i ∈ T,w i)*((∏ i ∈ A \ T,w i)-(∏ i ∈ B,w i)) := by
  have eq : (∏ i ∈ A,w i)*(∏ i ∈ B,w i)=(∏ i ∈ C,w i)*(∏ i ∈ D,w i) := by
    rw [← prod_union ab,← prod_union cd,same]
  constructor
  · let a := ∏ i ∈ A,w i; let b := ∏ i ∈ B,w i; let c := ∏ i ∈ C,w i; let d := ∏ i ∈ D,w i
    change (1+a)*(1+b) ≤ (1+c)*(1+d) ↔ |a-b| ≤ |c-d|
    change a*b=c*d at eq
    have pos : 0 ≤ a+b := add_nonneg
      (prod_nonneg (fun i _ ↦ nonneg i)) (prod_nonneg (fun i _ ↦ nonneg i))
    have pos' : 0 ≤ c+d := add_nonneg
      (prod_nonneg (fun i _ ↦ nonneg i)) (prod_nonneg (fun i _ ↦ nonneg i))
    rw [← sq_le_sq₀ (abs_nonneg (a-b)) (abs_nonneg (c-d)),sq_abs,sq_abs]
    have iff := sq_le_sq₀ pos pos'; constructor
    · intro h; have z := iff.mpr (show a+b ≤ c+d by nlinarith); nlinarith
    · intro h; have z := iff.mp (show (a+b)^2 ≤ (c+d)^2 by nlinarith); nlinarith
  · intro T sub; have dis : Disjoint T B := ab.mono_left sub
    have split := prod_sdiff (f := w) sub; unfold score; rw [prod_union dis,← split]; ring

end MathlibExt.Probability.HeterogeneousParityBlockBalance
