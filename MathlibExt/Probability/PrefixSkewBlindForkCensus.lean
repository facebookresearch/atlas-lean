/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Hidden branch means behind prefix variance and skew

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, method of conditional expectations, pp. 59–60. Vadhan conditions a payoff on successive
random bits. The conditional-moment audit of a prefix tree and its ambiguity count are derived
here.
-/

@[expose] public section
namespace MathlibExt.Probability.PrefixSkewBlindForkCensus

/-- **Signed branch coordinates of an ordered fair binary payoff tree.** A fork
stores the left conditional mean minus the parent mean; the right mean is displaced
by its negative. Thus fixing the root mean and these coordinates determines every
leaf payoff. A leaf has no further displacement.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, method of conditional expectations, pp. 59–60. Vadhan conditions a payoff on the next
random bit. The signed-gap representation for the inverse audit is defined here. -/
inductive Profile where
  | tip
  | fork (gap : ℝ) (left right : Profile)

/-- **Variance and third central moment at a prefix.** The next bit chooses either
child with probability one half. The signed displacement contributes its square to
the variance and couples to the difference of child variances in the third moment.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, method of conditional expectations, pp. 59–60. Vadhan averages over the two child prefixes.
These central-moment registers in signed branch coordinates are defined here. -/
noncomputable def moments : Profile → ℝ × ℝ
  | .tip => (0,0)
  | .fork d l r =>
    let a := moments l; let b := moments r
    ((a.1+b.1)/2+d^2,(a.2+b.2)/2+3*d*(a.1-b.1)/2)

/-- **Matching all named prefix registers, not merely the root registers.** Two
ordered profiles must have the same branching shape and agree on both moments at
every node. The fixed root mean is common and does not enter these centered reads.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, method of conditional expectations, pp. 59–60. Vadhan uses observations indexed by
prefixes. The all-prefix moment comparison is defined here. -/
def agrees : Profile → Profile → Prop
  | .tip, .tip => True
  | .fork d l r, .fork D L R =>
    moments (.fork d l r)=moments (.fork D L R) ∧ agrees l L ∧ agrees r R
  | _, _ => False

/-- **Number of independently invisible nonzero fork signs.** Count a fork if its
children have equal variances and the sibling means differ. A zero gap is not
counted, since changing its sign does not produce a second profile.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, method of conditional expectations, pp. 59–60. Vadhan works with successive conditional
means. This blind-fork statistic for second- and third-moment observations is defined here. -/
noncomputable def blind : Profile → ℕ
  | .tip => 0
  | .fork d l r => (if d≠0 ∧ (moments l).1=(moments r).1 then 1 else 0)+blind l+blind r

private theorem root_eq {x y : Profile} (h : agrees x y) : moments x=moments y := by
  cases x <;> cases y <;> first | rfl | exact h.1 | contradiction

/-- **The exact number of signed payoff profiles is two to the blind-fork count.**
For any finite ordered tree the set of all profiles matching every variance and
third moment is a finite set of the stated size. No generic-position assumption
on gaps or variances is imposed. The independent choices occur precisely at the
nonzero gaps joining two equal-variance children.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, method of conditional expectations, pp. 59–60. Vadhan's conditional-expectation method
tracks a payoff through prefixes. The exact reconstruction multiplicity behind this different
audit is derived here. -/
theorem census (x : Profile) :
    ∃ S : Finset Profile,(∀ y,y∈S ↔ agrees x y) ∧
      S.card=2^(blind x) := by
  classical
  induction x with
  | tip =>
    refine ⟨{.tip},?_,by simp [blind]⟩; intro y; cases y <;> simp [agrees]
  | fork d l r ih jh =>
    obtain ⟨L,memL,cardL⟩ := ih; obtain ⟨R,memR,cardR⟩ := jh
    let free := d≠0 ∧ (moments l).1=(moments r).1
    let D : Finset ℝ := if free then {d,-d} else {d}
    let build := fun t : ℝ × Profile × Profile ↦ Profile.fork t.1 t.2.1 t.2.2
    have inj : Function.Injective build := by rintro ⟨a,b,c⟩ ⟨e,f,g⟩ h; cases h; rfl
    have top (v : ℝ) : v∈D ↔ moments (.fork d l r)=moments (.fork v l r) := by
      by_cases z : free
      · have eq := z.2; simp only [D,ite_eq_left z,Finset.mem_insert,Finset.mem_singleton]
        simp only [moments,eq,sub_self,mul_zero,zero_div,add_zero,Prod.mk.injEq,and_true]
        constructor
        · rintro (rfl|h) <;> first | rfl | rw [h]; ring
        · intro h; have sq : v^2=d^2 := by linarith only [h]
          exact sq_eq_sq_iff_eq_or_eq_neg.mp sq
      · simp only [D,ite_eq_right z,Finset.mem_singleton]; constructor
        · rintro rfl; rfl
        · intro h; have a := congrArg Prod.fst h; have b := congrArg Prod.snd h
          dsimp only [moments] at a b; by_cases zero : d=0
          · nlinarith only [a,zero,sq_nonneg v]
          · have ne : (moments l).1≠(moments r).1 := fun e ↦ z ⟨zero,e⟩
            apply mul_right_cancel₀ (sub_ne_zero.mpr ne); linear_combination -2*b/3
    refine ⟨(D ×ˢ (L ×ˢ R)).image build,?_,?_⟩
    · intro y; cases y with
      | tip => simp [build,agrees]
      | fork v ll rr =>
        constructor
        · intro h; obtain ⟨⟨w,b,c⟩,mem,e⟩ := Finset.mem_image.mp h
          change Profile.fork w b c=Profile.fork v ll rr at e; cases e
          obtain ⟨hw,hbc⟩ := Finset.mem_product.mp mem; obtain ⟨hb,hc⟩ := Finset.mem_product.mp hbc
          have h1 := (memL _).mp hb; have h2 := (memR _).mp hc
          refine ⟨?_,h1,h2⟩; have q := (top _).mp hw
          dsimp only [moments] at q ⊢; rwa [←root_eq h1,←root_eq h2]
        · rintro ⟨h,b,c⟩
          have eq : moments (.fork d l r)=moments (.fork v l r) := by
            dsimp only [moments] at h ⊢; rwa [←root_eq b,←root_eq c] at h
          exact Finset.mem_image.mpr ⟨(v,ll,rr),Finset.mem_product.mpr ⟨(top v).mpr eq,
            Finset.mem_product.mpr ⟨(memL _).mpr b,(memR _).mpr c⟩⟩,rfl⟩
    · rw [Finset.card_image_of_injective _ inj,Finset.card_product,Finset.card_product,cardL,cardR]
      change D.card*(2^blind l*2^blind r)=2^((if free then 1 else 0)+blind l+blind r)
      by_cases z : free
      · have ne : d≠ -d := by intro eq; apply z.1; linarith only [eq]
        simp only [D,ite_eq_left z,Finset.card_pair ne,pow_add,pow_one]; ring
      · simp [D,z,pow_add]

end MathlibExt.Probability.PrefixSkewBlindForkCensus
