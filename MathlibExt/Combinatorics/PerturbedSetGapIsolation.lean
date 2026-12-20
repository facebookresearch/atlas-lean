/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Robust gaps under coordinate isolation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7 and its matching-polynomial expansion, p. 16. Vadhan represents matchings by
distinct determinant terms. The margin bound for perturbed subset objectives is a separate
isolation result; no matching extraction or runtime bound is asserted.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PerturbedSetGapIsolation
open Finset
variable {I : Type*} [DecidableEq I]

/-- **Near-optimal competitors separated at one coordinate.** Let $F$ be a finite family of
sets, $i$ a coordinate, $c$ integer weights and $z, A, B, g$ integers. Suppose that, after erasing
$i$, every member of $F$ containing $i$ has cost at least $A$ and every member avoiding $i$ has
cost at least $B$. If some $U \in F$ containing $i$ has full cost (its cost after erasing $i$,
plus $z$) at most $\min(A+z, B) + g$, and some $V \in F$ avoiding $i$ has cost at most
$\min(A+z, B) + g$, then $B - A - g \le z \le B - A + g$. When both bounds are attained, $A + z$
and $B$ are the two class minima.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7 and its matching-polynomial expansion, p. 16. Vadhan uses distinct matching
terms in a determinant. This one-coordinate optimization is an auxiliary gap calculation for set
families. -/
theorem pivot {F : Finset (Finset I)} (i : I) (c : I → ℤ) (z A B g : ℤ)
    (mins : ∀ S ∈ F, (if i ∈ S then A else B) ≤ ∑ j ∈ S.erase i, c j)
    (U V : Finset I) (hu : U ∈ F) (hv : V ∈ F) (yes : i ∈ U) (no : i ∉ V)
    (nearU : (∑ j ∈ U.erase i, c j) + z ≤ min (A + z) B + g)
    (nearV : (∑ j ∈ V.erase i, c j) ≤ min (A + z) B + g) :
    B-A-g ≤ z ∧ z ≤ B-A+g := by
  have u := mins U hu; have v := mins V hv
  rw [ite_eq_left yes] at u; rw [ite_eq_right no] at v
  constructor <;> linarith [min_le_left (A+z) B,min_le_right (A+z) B]

/-- **A narrow interval catches few integer-grid choices.** With the other parameters
fixed, at most $2g+1$ distinct grid weights lie within $g$ of any supplied critical integer.
The center may be outside the grid, so clipping at either boundary can improve the bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7 and its matching-polynomial expansion, p. 16. The source uses randomized
polynomial evaluations to test for matchings. This interval count concerns additive perturbation
of a set objective instead. -/
theorem grid (M g : ℕ) (a : ℤ) : #{z : Fin M | a-g ≤ (z.val:ℤ) ∧ (z.val:ℤ) ≤ a+g} ≤ 2*g+1 := by
  let Z := (univ : Finset (Fin M)).filter (fun z ↦ a-g ≤ (z.val:ℤ) ∧ (z.val:ℤ) ≤ a+g)
  change Z.card ≤ _
  have h : Z.card ≤ (Icc (a-g) (a+g)).card := by
    apply card_le_card_of_injOn (fun z : Fin M ↦ (z.val:ℤ))
    · intro z hz; exact mem_Icc.mpr (mem_filter.mp hz).2
    · intro x _ y _ eq; apply Fin.ext; change (x.val:ℤ)=y.val at eq; exact_mod_cast eq
  rw [Int.card_Icc] at h; omega

open Classical in
/-- **Independent-grid isolation with a gap tolerance.** Let $F$ be a finite family of
subsets of a finite index set $I$, let $M$ be a natural number and $g \ge 0$ an integer tolerance.
Give each coordinate $i$ a weight $w(i)$ in the grid $0 \le w(i) < M$, and let the cost of a set
be the sum of its coordinates' weights. Call an assignment bad when two different members of $F$
both have cost at most $g$ more than every member of $F$. The number of bad assignments is at
most $|I|(2g+1)M^{|I|-1}$. Zero tolerance (tied optima) is allowed, and the bound may be vacuous
when $M$ is small.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7 and its matching-polynomial expansion, p. 16. Vadhan gives a randomized
determinant decision test, not this perturbation bound. The proof charges near ties to
conditional single-coordinate windows. -/
theorem isolation [Fintype I] (F : Finset (Finset I)) (M g : ℕ) :
    let cost := fun (w : I → Fin M) (S : Finset I) ↦ ∑ i ∈ S,(w i).val
    let bad := univ.filter (fun w : I → Fin M ↦ ∃ U ∈ F, ∃ V ∈ F,U ≠ V ∧
      (∀ T ∈ F,cost w U ≤ cost w T+g) ∧ (∀ T ∈ F,cost w V ≤ cost w T+g))
    bad.card ≤ Fintype.card I*(2*g+1)*M^(Fintype.card I-1) := by
  classical
  intro cost bad
  let fiber := fun i (w : I → Fin M) ↦ ∃ U ∈ F, ∃ V ∈ F,i ∈ U ∧ i ∉ V ∧
    (∀ T ∈ F,cost w U ≤ cost w T+g) ∧ (∀ T ∈ F,cost w V ≤ cost w T+g)
  have sub : bad ⊆ univ.biUnion (fun i ↦ univ.filter (fiber i)) := by
    intro w h; simp only [bad,mem_filter,mem_univ,true_and] at h
    obtain ⟨U,u,V,v,ne,nu,nv⟩ := h
    have ex : ∃ i,¬(i ∈ U ↔ i ∈ V) := by by_contra! h; exact ne (Finset.ext h)
    obtain ⟨i,hit⟩ := ex; apply mem_biUnion.mpr
    refine ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    by_cases a : i ∈ U
    · exact ⟨U,u,V,v,a,fun z ↦ hit (iff_of_true a z),nu,nv⟩
    · exact ⟨V,v,U,u,by by_contra h; exact hit (iff_of_false a h),a,nv,nu⟩
  have each (i : I) : (univ.filter (fiber i)).card ≤ (2*g+1)*M^(Fintype.card I-1) := by
    let e := Equiv.piSplitAt i (fun _ : I ↦ Fin M)
    let T := {j : I // j ≠ i} → Fin M
    let badAt (r : T) := (univ : Finset (Fin M)).filter (fun z ↦ fiber i (e.symm (z,r)))
    have bound (r : T) : (badAt r).card ≤ 2*g+1 := by
      by_cases both : (F.filter (fun U ↦ i ∈ U)).Nonempty ∧ (F.filter (fun V ↦ i ∉ V)).Nonempty
      · let w := fun (j : I) ↦ if h : j=i then (0:ℕ) else (r ⟨j,h⟩).val
        let c := fun S : Finset I ↦ ∑ j ∈ S.erase i,w j
        obtain ⟨P,hP,lowP⟩ := exists_min_image _ c both.1
        obtain ⟨Q,hQ,lowQ⟩ := exists_min_image _ c both.2
        have eval (S : Finset I) (z : Fin M) :
            cost (e.symm (z,r)) S=c S+if i ∈ S then z.val else 0 := by
          have other : (∑ j ∈ S.erase i,((e.symm (z,r)) j).val)=c S := by
            apply sum_congr rfl; intro j hj; have ne := ne_of_mem_erase hj
            simp [w,e,Equiv.piSplitAt_symm_apply,ne]
          by_cases h : i ∈ S
          · change (∑ j ∈ S,_) = _; rw [← sum_erase_add _ _ h,other,ite_eq_left h]
            simp [e,Equiv.piSplitAt_symm_apply]
          · rw [ite_eq_right h,add_zero]; simpa [Finset.erase_eq_of_notMem h,cost] using other
        apply le_trans (card_le_card ?_) (grid M g ((c Q:ℤ)-c P)); intro z hz
        simp only [badAt,mem_filter,mem_univ,true_and,fiber] at hz
        obtain ⟨U,u,V,v,a,b,nu,nv⟩ := hz
        have ub := nu Q (mem_filter.mp hQ).1; have vb := nv P (mem_filter.mp hP).1
        rw [eval,eval,ite_eq_left a,ite_eq_right (mem_filter.mp hQ).2] at ub
        rw [eval,eval,ite_eq_right b,ite_eq_left (mem_filter.mp hP).2] at vb
        have ul := lowP U (mem_filter.mpr ⟨u,a⟩); have vl := lowQ V (mem_filter.mpr ⟨v,b⟩)
        apply mem_filter.mpr; exact ⟨mem_univ _,by omega⟩
      · have em : badAt r=∅ := filter_eq_empty_iff.mpr fun z _ h ↦ by
          obtain ⟨U,u,V,v,a,b,_⟩ := h
          exact both ⟨⟨U,mem_filter.mpr ⟨u,a⟩⟩,⟨V,mem_filter.mpr ⟨v,b⟩⟩⟩
        simp [em]
    have count : (univ.filter (fiber i)).card=∑ r : T,(badAt r).card := by
      simp only [card_filter]; rw [← e.symm.sum_comp]; rw [Fintype.sum_prod_type,sum_comm]
      apply sum_congr rfl; intro r _; simp only [badAt,card_filter]
    rw [count]; apply le_trans (sum_le_sum (fun r _ ↦ bound r))
    simp [T,Fintype.card_subtype_compl,mul_comm]
  apply (card_le_card sub).trans; apply (card_biUnion_le ..).trans
  apply (sum_le_sum (fun i _ ↦ each i)).trans; simp [Nat.mul_assoc]

end MathlibExt.Combinatorics.PerturbedSetGapIsolation
