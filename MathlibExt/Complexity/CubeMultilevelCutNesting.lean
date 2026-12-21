/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Integer total-variation fitting has nested optimal binary level sets.**
Give each cube site an observed label in $0,\ldots,m$ and a nonnegative fidelity weight.
A nonnegative weight on each ordered site pair multiplies the absolute difference between
their fitted labels. The minimum total cost equals the sum of the optimal binary costs at
the $m$ successive thresholds. The largest minimizing set at each threshold exists; these
sets decrease with threshold and are all realized by one optimal integer labeling.

Source: J. Darbon and M. Sigelle, *Image restoration with discrete constrained total variation,
Part I: Fast and exact optimization*, J. Math. Imaging Vis. 26 (2006), 261–276, Section 2:
Proposition 1, equation (5), Lemmas 1–2 and Proposition 2 (not read; unverified), for writing such
an energy as a sum of binary threshold energies and for choosing the threshold minimizers nested. -/
theorem cube_multilevel_cut_nesting {n m : ℕ} (y : BoolCube n → Fin (m + 1))
    (w : BoolCube n → ℝ) (c : BoolCube n → BoolCube n → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hc : ∀ x z, 0 ≤ c x z) :
    let lev := fun (f : BoolCube n → Fin (m+1)) (i : Fin m) => univ.filter fun x => i.val<(f x).val
    let b := fun (A : Finset (BoolCube n)) x => if x∈A then (1:ℝ) else 0
    let cut := fun i A => (∑ x,w x*|b A x-b (lev y i) x|)+∑ x,∑ z,c x z*|b A x-b A z|
    let cost := fun (f : BoolCube n → Fin (m+1)) => (∑ x,w x*|((f x).val:ℝ)-(y x).val|)+
      ∑ x,∑ z,c x z*|((f x).val:ℝ)-(f z).val|
    ∃ A : Fin m → Finset (BoolCube n), (∀ i,IsGreatest {S | ∀ T,cut i S≤cut i T} (A i)) ∧
      (∀ i j,i≤j → A j⊆A i) ∧ ∃ f,(∀ i,lev f i=A i) ∧ cost f=∑ i,cut i (A i) ∧
        IsLeast (Set.range cost) (cost f) := by
  classical
  intro lev b cut cost
  have crossing (i j : Fin m) (ij : i≤j) (S T : Finset (BoolCube n)) :
      cut i (S∪T)+cut j (S∩T)≤cut i S+cut j T := by
    have unary x : w x*(|b (S∪T) x-b (lev y i) x|+|b (S∩T) x-b (lev y j) x|)≤
        w x*(|b S x-b (lev y i) x|+|b T x-b (lev y j) x|) := by
      apply mul_le_mul_of_nonneg_left _ (hw x); dsimp only [b,lev]
      simp only [mem_union,mem_inter,mem_filter,mem_univ,true_and]
      by_cases s : x∈S <;> by_cases t : x∈T <;> by_cases p : i.val<(y x).val <;>
        by_cases q : j.val<(y x).val <;> norm_num [s,t,p,q]; omega
    have binary x z : c x z*(|b (S∪T) x-b (S∪T) z|+|b (S∩T) x-b (S∩T) z|)≤
        c x z*(|b S x-b S z|+|b T x-b T z|) := by
      apply mul_le_mul_of_nonneg_left _ (hc x z); dsimp only [b]
      by_cases s : x∈S <;> by_cases t : x∈T <;>
        by_cases p : z∈S <;> by_cases q : z∈T <;> norm_num [s,t,p,q]
    have U := sum_le_sum (s := univ) (fun x _ => unary x)
    have V := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ) (fun z _ => binary x z))
    simp only [mul_add,sum_add_distrib] at U V; dsimp only [cut]; linarith only [U,V]
  have maxMin i : ∃ S : Finset (BoolCube n),IsGreatest {S | ∀ T,cut i S≤cut i T} S := by
    obtain ⟨s,_,hs⟩ := exists_min_image univ (cut i) univ_nonempty
    let good := univ.filter (fun S => cut i S=cut i s)
    obtain ⟨S,mem,mx⟩ := exists_max_image good card ⟨s,by simp [good]⟩
    have val := (mem_filter.mp mem).2; refine ⟨S,fun T => val ▸ hs T (mem_univ _),?_⟩; intro T hT
    have u := crossing i i le_rfl S T; have b := hs (S∩T) (mem_univ _)
    have h := hT s; have h' := hs (S∪T) (mem_univ _)
    have eq : cut i (S∪T)=cut i s := by linarith only [val,u,b,h,h']
    have incl := eq_of_subset_of_card_le (subset_union_left (s₂ := T))
      (mx _ (mem_filter.mpr ⟨mem_univ _,eq⟩))
    exact incl ▸ subset_union_right
  choose A best using maxMin
  have nest i j (ij : i≤j) : A j⊆A i := by
    have cross := crossing i j ij (A i) (A j); have b := (best j).1 (A i∩A j)
    have h : ∀ T,cut i (A i∪A j)≤cut i T := fun T => by linarith only [cross,b,(best i).1 T]
    exact subset_union_right.trans ((best i).2 h)
  let f := fun x : BoolCube n => (⟨(univ.filter fun i => x∈A i).card,
    Nat.lt_succ_of_le (by simpa using card_le_univ (univ.filter fun i => x∈A i))⟩ : Fin (m+1))
  have count (k : Fin (m+1)) : (univ.filter (fun i : Fin m => i.val<k.val)).card=k.val := by
    let e : Fin k.val ↪ Fin m := ⟨fun i => ⟨i.val,by omega⟩,
      fun i j eq => Fin.ext (congrArg (fun z : Fin m => z.val) eq)⟩
    have eq : univ.filter (fun i : Fin m => i.val<k.val)=univ.map e := by
      ext j; simp only [mem_filter,mem_univ,true_and,mem_map]; constructor
      · intro h; exact ⟨⟨j.val,h⟩,Fin.ext rfl⟩
      · rintro ⟨i,rfl⟩; exact i.isLt
    rw [eq,card_map,card_univ,Fintype.card_fin]
  have realize (i : Fin m) : lev f i=A i := by
    ext x; simp only [lev,mem_filter,mem_univ,true_and]; constructor
    · intro h; by_contra no
      have sub : (univ.filter fun j => x∈A j)⊆univ.filter (fun j : Fin m => j.val < i.val) := by
        intro j hj; have xj := (mem_filter.mp hj).2
        exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge (fun le => no (nest i j le xj))⟩
      have e := card_le_card sub
      rw [show (univ.filter (fun j : Fin m => j.val < i.val)).card=i.val from count i.castSucc] at e
      exact (Nat.not_lt.mpr e) h
    · intro h
      have sub : (univ.filter fun j : Fin m => j.val < i.succ.val)⊆univ.filter fun j => x∈A j := by
        intro j hj
        exact mem_filter.mpr ⟨mem_univ _,nest j i (Nat.le_of_lt_succ (mem_filter.mp hj).2) h⟩
      have e := card_le_card sub; rw [count i.succ] at e; exact e
  have coarea g : cost g=∑ i,cut i (lev g i) := by
    let bit := fun (k : Fin (m+1)) (j : Fin m) => if j.val<k.val then (1:ℝ) else 0
    have sum k : (∑ i,bit k i)=k.val := by
      dsimp only [bit]; rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,count]
    have ident (a b : Fin (m+1)) : |(a.val:ℝ)-b.val|=∑ i,|bit a i-bit b i| := by
      have mono (u v : Fin (m+1)) (le : u≤v) i : bit u i≤bit v i := by
        dsimp only [bit]; split_ifs <;> norm_num; omega
      rcases le_total a b with le|le
      · simp_rw [abs_of_nonpos (sub_nonpos.mpr (mono a b le _)),neg_sub,sum_sub_distrib,sum]
        rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast le)),neg_sub]
      · simp_rw [abs_of_nonneg (sub_nonneg.mpr (mono b a le _)),sum_sub_distrib,sum]
        exact abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast le))
    have bitEq f i x : b (lev f i) x=bit (f x) i := by simp [b,lev,bit]
    dsimp only [cost,cut]; simp_rw [ident,mul_sum,bitEq,sum_add_distrib]; congr 1
    · rw [sum_comm]
    · let F := fun x z i => c x z*|bit (g x) i-bit (g z) i|
      change (∑ x,∑ z,∑ i,F x z i)=(∑ i,∑ x,∑ z,F x z i)
      have swap x : (∑ z,∑ i,F x z i)=(∑ i,∑ z,F x z i) := sum_comm
      simp_rw [swap]; rw [sum_comm]
  refine ⟨A,best,nest,f,realize,by simpa only [realize] using coarea f,⟨⟨f,rfl⟩,?_⟩⟩
  rintro _ ⟨g,rfl⟩; rw [coarea,coarea]; simp_rw [realize]; exact sum_le_sum fun i _ => (best i).1 _

end BooleanCube
