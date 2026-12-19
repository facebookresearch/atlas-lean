/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset
open scoped symmDiff

private lemma uniqueCoeffs {I : Type*} {a b : Finset I → ZMod 2}
    (h : ∀ x : Finset I, (∑ T∈x.powerset,a T)=∑ T∈x.powerset,b T) : a=b := by
  classical
  funext x; induction x using Finset.strongInductionOn with
  | _ x ih =>
    have hx : x∈x.powerset := mem_powerset.mpr Subset.rfl
    have eq := h x
    rw [← add_sum_erase _ _ hx,← add_sum_erase _ _ hx] at eq
    have tail : (∑ T∈x.powerset.erase x,a T) = ∑ T∈x.powerset.erase x,b T := by
      apply sum_congr rfl; intro T ht
      exact ih T (ssubset_of_subset_of_ne (mem_powerset.mp (mem_erase.mp ht).2) (mem_erase.mp ht).1)
    rw [tail] at eq; exact add_right_cancel eq

/-- **A parity mask plus a data monomial: resilience and binary degree.**
Let $I$ be a finite coordinate set, identify an input with the set $x \subseteq I$ of its
one-coordinates, and let $H \subseteq I$ be any set of mask coordinates whose complement $U$
(the data coordinates) is nonempty. Over the two-element field let
$f(x) = [U \subseteq x] + \sum_{i \in H} [i \in x]$, the product of the data bits plus the
parity of the mask bits. Then: there is exactly one coefficient function $c$ on subsets of $I$
with $\sum_{T \subseteq x} c(T) = f(x)$ for every $x$; every such $c$ has $c(U) = 1$ and
$c(T) = 0$ whenever $|T| > |U|$, so the representation has degree exactly $|U|$; and for every
set $J$ of fewer than $|H|$ coordinates and every set $v$, the inputs $x$ with $x \cap J = v$
and $f(x) = 0$ are exactly as many as those with $x \cap J = v$ and $f(x) = 1$. When $H$ is
empty the last part is vacuous. Choosing $|H| = k + 1$ with $k < n - 1$ for $n = |I|$ gives a
$k$-resilient rule of binary degree $n - k - 1$; it attains the bound but does not prove that
no $k$-resilient rule has larger binary degree.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 6.15(a), p. 165. The witness attaining the degree bound of
that exercise, its unique subset-monomial coefficients and its exact balance on every permitted
restriction are proved here. -/
theorem resilient_parity_monomial_witness {I : Type*} [DecidableEq I] [Fintype I] (H : Finset I)
    (hd : Hᶜ.Nonempty) :
    let U := Hᶜ
    let f := fun x : Finset I => (if U⊆x then 1 else 0 : ZMod 2) +
      ∑ i∈H,if i∈x then (1:ZMod 2) else 0
    (∃! c : Finset I → ZMod 2, ∀ x, (∑ T∈x.powerset,c T)=f x) ∧
      (∀ c : Finset I → ZMod 2, (∀ x, (∑ T∈x.powerset,c T)=f x) →
        c U=1 ∧ ∀ T, U.card<T.card → c T=0) ∧
      ∀ J v : Finset I, J.card<H.card →
        (univ.filter (fun x : Finset I => x∩J=v ∧ f x=0)).card =
          (univ.filter (fun x : Finset I => x∩J=v ∧ f x=1)).card := by
  classical
  intro U f
  let a T := (if T=U then 1 else 0 : ZMod 2) + ∑ i∈H,if T={i} then (1:ZMod 2) else 0
  have repr x : (∑ T∈x.powerset,a T)=f x := by
    dsimp only [f,a]; rw [sum_add_distrib,sum_comm (s := x.powerset) (t := H)]; simp [mem_powerset]
  have uniq c (hc : ∀ x, (∑ T∈x.powerset,c T)=f x) : c=a :=
    uniqueCoeffs fun x => (hc x).trans (repr x).symm
  refine ⟨⟨a,repr,uniq⟩,?_,?_⟩
  · intro c hc; rw [uniq c hc]; constructor
    · dsimp only [a]; have ne i (hi : i∈H) : U ≠ {i} := by
        intro h; have m : i∈U := h ▸ mem_singleton_self _; exact (mem_compl.mp m) hi
      rw [sum_eq_zero (fun i hi => ite_eq_right (ne i hi))]; simp
    · intro T ht; dsimp only [a]; have ne : T≠U := fun e => (e ▸ lt_irrefl _ : ¬U.card<T.card) ht
      have tc : 1<T.card := lt_of_le_of_lt hd.card_pos ht
      rw [sum_eq_zero (fun i _ => ite_eq_right (show T≠{i} by intro e; simp [e] at tc))]; simp [ne]
  · intro J v sz
    obtain ⟨i,hi,hj⟩ := not_subset.mp (fun (h : H⊆J) => (not_le_of_gt sz) (card_le_card h))
    let e := (show Function.Involutive (fun x : Finset I => x ∆ {i}) from
      fun x => symmDiff_symmDiff_cancel_right {i} x).toPerm _
    have member (x : Finset I) (j : I) (ne : j≠i) : j∈e x ↔ j∈x := by simp [e,mem_symmDiff,ne]
    have same x : e x∩J=x∩J := by
      ext j; by_cases h : j=i
      · subst j; simp [hj]
      · simp [member x j h]
    have changeVal x : f (e x)=f x+1 := by
      have u : U⊆e x ↔ U⊆x := by
        constructor <;> intro h j hju
        · exact (member x j (fun eq => (mem_compl.mp hju) (eq ▸ hi))).mp (h hju)
        · exact (member x j (fun eq => (mem_compl.mp hju) (eq ▸ hi))).mpr (h hju)
      dsimp only [f]; simp_rw [u]; rw [← add_sum_erase _ _ hi,← add_sum_erase H _ hi]
      have eq : (∑ j∈H.erase i,if j∈e x then (1:ZMod 2) else 0)=
          ∑ j∈H.erase i,if j∈x then 1 else 0 := by
        apply sum_congr rfl; intro j hj'; simp [member x j (mem_erase.mp hj').1]
      rw [eq]; have mi : i∈e x ↔ i∉x := by simp [e,mem_symmDiff]
      have two : (1:ZMod 2)+1=0 := by decide
      by_cases h : i∈x
      · simp only [mi,h,not_true_eq_false,ite_false,ite_true,zero_add]
        linear_combination -(two : (1:ZMod 2)+1=0)
      · simp [h,mi,add_comm,add_left_comm]
    let A := univ.filter (fun x : Finset I => x∩J=v ∧ f x=0)
    let B := univ.filter (fun x : Finset I => x∩J=v ∧ f x=1)
    have flip x : e (e x)=x := by change x ∆ {i} ∆ {i}=x; simp
    have bij : A.map e.toEmbedding=B := by
      ext x; simp only [mem_map,Equiv.toEmbedding_apply,A,B,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨y,⟨hv,hy⟩,rfl⟩; simp [same,changeVal,hy,hv]
      · rintro ⟨hv,hy⟩; exact ⟨e x,⟨(same x).trans hv,by rw [changeVal,hy]; decide⟩,flip x⟩
    simpa using congrArg Finset.card bij

end MathlibExt.Complexity
