/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Paired extrapolation votes on a punctured line

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, line interpolation and correction, pp. 246–248. Vadhan interpolates restrictions to correct
values on a line. The degree-one pair voting counts and the rival margin are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PuncturedSecantVoteMargin
open Finset
variable {F : Type*} [Field F] [DecidableEq F]

/-- **Ordered secant votes for a proposed origin value.** Given a finite set of nonzero
query abscissae, a pair of different sites votes for $b$ when the slopes from $(0,b)$ to
the two reported points agree. This is the intercept of their unique affine interpolant.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, line interpolation and correction, pp. 246–248. Vadhan uses interpolation on punctured
lines in local correction. The ordered two-query vote total is defined here. -/
noncomputable def votes (S : Finset F) (r : F → F) (b : F) :=
  ∑ x ∈ S,(S.filter (fun y ↦ y≠x ∧ (r y-b)/y=(r x-b)/x)).card

/-- **A rival origin receives at most one trusted partner per untrusted site.**
Partition distinct nonzero abscissae into a trusted set on one affine function and the
remaining sites, whose answers are unrestricted. If their sizes are $g,e$, the true origin
has at least $g(g-1)$ ordered votes. Every rival has at most $e(e+1)$. Hence at least two
more trusted sites than remaining sites suffice for a strict plurality at the true origin.
No distributional hypothesis on the errors or the field is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, line interpolation and correction, pp. 246–248. Vadhan interpolates univariate restrictions
on lines. The combinatorial secant-vote margin for arbitrary other answers is proved here. -/
theorem margin (S G : Finset F) (sub : G ⊆ S) (r : F → F) (m b : F)
    (nz : ∀ x ∈ S, x ≠ 0) (good : ∀ x ∈ G, r x = m * x + b) :
    let E := S\G; let g := G.card; let e := E.card
    g*(g-1) ≤ votes S r b ∧ ∀ c,c≠b → votes S r c ≤ e*(e+1) ∧
      (e+2 ≤ g → votes S r c < votes S r b) := by
  classical
  intro E g e
  have slope x (hx : x∈G) : (r x-b)/x=m := by rw [good x hx]; field_simp [nz x (sub hx)]; ring
  have low : g*(g-1) ≤ votes S r b := by
    calc g*(g-1) = ∑ x ∈ G,(G.erase x).card := by
           rw [sum_congr rfl (fun x hx ↦ card_erase_of_mem hx),sum_const]; simp [g]
         _ ≤ ∑ x ∈ G,(S.filter (fun y ↦ y≠x ∧ (r y-b)/y=(r x-b)/x)).card := by
           apply sum_le_sum; intro x hx; apply card_le_card; intro y hy
           obtain ⟨ne,hg⟩ := mem_erase.mp hy
           exact mem_filter.mpr ⟨sub hg,ne,(slope y hg).trans (slope x hx).symm⟩
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ Nat.zero_le _)
  refine ⟨low,?_⟩; intro c cb
  let f := fun x ↦ (r x-c)/x
  have inj : Set.InjOn f G := by
    intro x hx y hy eq; change (r x-c)/x=(r y-c)/y at eq
    rw [good x hx,good y hy,div_eq_div_iff (nz _ (sub hx)) (nz _ (sub hy))] at eq
    apply mul_left_cancel₀ (sub_ne_zero.mpr cb); linear_combination eq
  let v := fun (T U : Finset F) ↦ ∑ x ∈ T,(U.filter (fun y ↦ y≠x ∧ f y=f x)).card
  have sym (T U : Finset F) : v T U=v U T := by
    dsimp only [v]; simp_rw [card_filter]; rw [sum_comm]; apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _; congr 1; exact propext (by grind)
  have split T U (h : G ⊆ T) : v U T=v U (T\G)+v U G := by
    dsimp only [v]; rw [← sum_add_distrib]; apply sum_congr rfl; intro x _
    conv_lhs => rw [← sdiff_union_of_subset h]
    rw [filter_union,card_union_of_disjoint]
    exact disjoint_filter_filter (Finset.disjoint_sdiff.symm)
  have cross : v E G ≤ e := by
    calc _ ≤ ∑ _ ∈ E,1 := by
            apply sum_le_sum; intro x _; apply card_le_one.mpr; intro y hy z hz
            obtain ⟨a,_,b⟩ := mem_filter.mp hy; obtain ⟨d,_,u⟩ := mem_filter.mp hz
            exact inj a d (b.trans u.symm)
         _ = _ := by simp [e]
  have internal : v G G=0 := by
    apply sum_eq_zero; intro x hx; apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
    intro y hy; obtain ⟨yg,ne,eq⟩ := mem_filter.mp hy; exact ne (inj yg hx eq)
  have outer : v E E ≤ e*(e-1) := by
    calc _ ≤ ∑ x ∈ E,(E.erase x).card := by
            apply sum_le_sum; intro x _; apply card_le_card; intro y hy
            obtain ⟨ye,ne,_⟩ := mem_filter.mp hy; exact mem_erase.mpr ⟨ne,ye⟩
         _ = _ := by rw [sum_congr rfl (fun x hx ↦ card_erase_of_mem hx),sum_const]; simp [e]
  have upper : votes S r c ≤ e*(e+1) := by
    change v S S ≤ _
    rw [split S S sub,sym S E,split S E sub,sym S G,split S G sub,internal,sym G E]
    change v E E+v E G+(v E G+0) ≤ e*(e+1)
    cases he : e with
    | zero => simp [he] at cross outer; omega
    | succ k => simp [he] at cross outer; nlinarith
  refine ⟨upper,?_⟩; intro plenty
  have d : e+1 < g-1+1 := by omega
  have z : e*(e+1) < g*(g-1) := by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ g)]
  omega

end MathlibExt.InformationTheory.PuncturedSecantVoteMargin
