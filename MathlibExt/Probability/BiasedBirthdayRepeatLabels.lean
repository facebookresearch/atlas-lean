/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Label of a first birthday collision

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random functions and collisions, Definition 3.21, pp. 64, 66–67. Vadhan studies
collisions of random function outputs. This result assumes fresh independent labels with arbitrary
masses and resolves a first repeat by its unordered prefix support, not a path of a frozen map.
-/

@[expose] public section
namespace MathlibExt.Probability.BiasedBirthdayRepeatLabels
open Finset
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- **Ordered weight of a first-repeat fiber.** For real weights $p$ on a finite label
type, a finite set $S$ of labels with $r=|S|$ and a label $a$, the fiber is the sum, over the
orders of $S$ (bijections from the $r$ positions to $S$), of the product of the $r$ ordered
weights times $p(a)$ when $a\in S$; it is zero when $a\notin S$. When $p$ is nonnegative
and sums to one, each summand is the probability, for iid draws from $p$, that the first $r$
draws are all different and list $S$ in that order and that the next draw is $a$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random functions and collisions, Definition 3.21, pp. 64, 66–67. Vadhan formulates
finite random mappings and output collisions. Here successive addresses are iid with a specified,
possibly nonuniform law. -/
noncomputable def fiber (p : A → ℝ) (S : Finset A) (a : A) :=
  ∑ e : Fin S.card ≃ ↥S, if a ∈ S then (∏ i,p (e i).val)*p a else 0

/-- **The first repeated label is size-biased inside its distinct prefix support.**
For nonnegative real weights $p$ on a finite label type and a finite set $S$, write
$r=|S|$, $W=r!\prod_{i\in S}p(i)$ and $D=\sum_{i\in S}p(i)$. The fiber weight of a label
$a$ is $W\,p(a)$ if $a\in S$ and zero otherwise, and the total over all labels is $Z=WD$;
both identities hold even when $Z=0$. If $Z>0$, then for each $a\in S$ the fiber weight of
$a$ divided by $Z$ is $p(a)/D$, and these ratios are all equal on $S$ exactly when the
weights $p$ are all equal on $S$. When $p$ is nonnegative and sums to one, the fiber
weights are the joint probabilities for iid draws from $p$, so the ratio is the conditional
probability that the repeated label is $a$, given that the first $r$ draws are all
different with set $S$ and the next draw repeats one of them. No conditioning is asserted
on a zero-mass event.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random functions and collisions, Definition 3.21, pp. 64, 66–67. Vadhan bounds
collision probabilities for static hashing. This exact joint and conditional law resolves both
the prior support and the identity of the first repeat under nonuniform independent draws. -/
theorem law (p : A → ℝ) (nn : ∀ a, 0 ≤ p a) (S : Finset A) :
    let W := (S.card.factorial:ℝ)*∏ i ∈ S,p i; let D := ∑ i ∈ S,p i
    let Z := ∑ a,fiber p S a
    (∀ a,fiber p S a=if a ∈ S then W*p a else 0) ∧ Z=W*D ∧
      (0<Z → (∀ a ∈ S,fiber p S a/Z=p a/D) ∧
        ((∀ a ∈ S,∀ b ∈ S,fiber p S a/Z=fiber p S b/Z) ↔ ∀ a ∈ S,∀ b ∈ S,p a=p b)) := by
  classical
  intro W D Z
  let base : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let perm : (Fin S.card ≃ ↥S) ≃ Equiv.Perm (Fin S.card) :=
    Equiv.equivCongr (Equiv.refl _) base.symm
  have n : Fintype.card (Fin S.card ≃ ↥S)=S.card.factorial := by
    rw [Fintype.card_congr perm,Fintype.card_perm,Fintype.card_fin]
  have product (e : Fin S.card ≃ ↥S) : (∏ i,p (e i).val)=∏ i ∈ S,p i := by
    rw [Equiv.prod_comp e (fun i : S ↦ p i.val),Finset.prod_coe_sort]
  have f a : fiber p S a=if a ∈ S then W*p a else 0 := by
    dsimp [fiber]; by_cases h : a ∈ S
    · simp only [h,ite_true,product,sum_const,card_univ,nsmul_eq_mul,n]; dsimp [W]; ring
    · simp [h]
  have total : Z=W*D := by dsimp [Z,D]; simp_rw [f,← sum_filter,← mul_sum]; simp
  refine ⟨f,total,?_⟩; intro pos
  have dnn : 0 ≤ D := sum_nonneg (fun i _ ↦ nn i)
  have wnn : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun i _ ↦ nn i)
  have dp : 0 < D := lt_of_le_of_ne dnn (by intro z; rw [total,← z,mul_zero] at pos; linarith)
  have wp : 0 < W := lt_of_le_of_ne wnn (by intro z; rw [total,← z,zero_mul] at pos; linarith)
  have prob a (ha : a ∈ S) : fiber p S a/Z=p a/D := by rw [f,ite_eq_left ha,total]; field_simp
  refine ⟨prob,⟨?_,?_⟩⟩
  · intro equal a ha b hb; apply (div_left_inj₀ dp.ne').mp
    simpa only [prob a ha,prob b hb] using equal a ha b hb
  · intro equal a ha b hb; rw [prob a ha,prob b hb,equal a ha b hb]

end MathlibExt.Probability.BiasedBirthdayRepeatLabels
