/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.ExpSumZeros
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real Filter
open scoped BigOperators Topology

private noncomputable def finishAt (L : List ℝ) (t : ℝ) : ℝ :=
  (L.map (fun r => 1-exp (-(t*r)))).prod

private def terms : List ℝ → List (ℝ × ℝ)
  | [] => [(0,1)]
  | r::L => terms L ++ (terms L).map (fun z => (r+z.1,-z.2))

private lemma expansion (L : List ℝ) (t : ℝ) : finishAt L t=
    ((terms L).map (fun z => z.2*exp (-(t*z.1)))).sum := by
  induction L with
  | nil => simp [finishAt,terms]
  | cons r L ih =>
    have aux (A : List (ℝ × ℝ)) : (List.map (fun z => -z.2*exp (-(t*(r+z.1)))) A).sum=
        -exp (-(t*r))*(A.map (fun z => z.2*exp (-(t*z.1)))).sum := by
      induction A with
      | nil => simp
      | cons z A h =>
        rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,h]
        rw [mul_add t r,neg_add,exp_add]; ring
    simp only [terms,List.map_append,List.sum_append,List.map_map,Function.comp_def,aux]
    change (1-exp (-(t*r)))*finishAt L t=_; rw [ih]; ring

private lemma survives (L : List ℝ) (positive : ∀ r ∈ L, 0 < r) (t : ℝ) (pt : 0 < t) :
    0<finishAt L t ∧ finishAt L t≤1 ∧ 1-finishAt L t≤(L.map fun r => exp (-(t*r))).sum ∧
      ∀ r∈L,exp (-(t*r))≤1-finishAt L t := by
  induction L with
  | nil => simp [finishAt]
  | cons r L ih =>
    obtain ⟨p,le,bd,each⟩ := ih (fun a h => positive _ (List.mem_cons_of_mem _ h))
    let u := exp (-(t*r)); have pu : 0<u := exp_pos _
    have lt : u<1 := exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos pt (positive _ (by simp))))
    change 0<(1-u)*finishAt L t ∧ (1-u)*finishAt L t≤1 ∧ 1-(1-u)*finishAt L t≤u+_ ∧ _
    refine ⟨mul_pos (sub_pos.mpr lt) p,?_,?_,?_⟩
    · nlinarith only [mul_nonneg pu.le p.le,le]
    · change 1-(1-u)*finishAt L t≤u+(L.map fun r => exp (-(t*r))).sum
      nlinarith only [bd,mul_le_mul_of_nonneg_left le pu.le]
    · intro a h; rcases List.mem_cons.mp h with rfl|mem
      · change u≤1-(1-u)*finishAt L t
        nlinarith only [mul_nonneg (sub_nonneg.mpr lt.le) (sub_nonneg.mpr le)]
      · have e := each _ mem; change exp _≤1-(1-u)*finishAt L t
        nlinarith only [e,mul_nonneg pu.le p.le]

private lemma tail_order (a : ℝ) (A B : List ℝ) (pa : ∀ r ∈ A, 0 < r) (pb : ∀ r ∈ B, 0 < r)
    (ha : a ∈ A) (same : ∀ t : ℝ, 0 < t → finishAt A t = finishAt B t) : ∃ b ∈ B, b ≤ a := by
  by_contra! bad
  have lim (C : List ℝ) (big : ∀ c∈C,a<c) :
      Tendsto (fun t : ℝ => (C.map fun c => exp (-(t*(c-a)))).sum) atTop (𝓝 0) := by
    induction C with
    | nil => simp
    | cons c C ih =>
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_mul_const (sub_pos.mpr (big c (by simp))))
      simpa only [List.map_cons,List.sum_cons,zero_add,Function.comp_def,id_eq]
        using h.add (ih (fun c hc => big _ (List.mem_cons_of_mem _ hc)))
  have less := (lim B bad).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨t,pos,lt⟩ := (eventually_gt_atTop (0:ℝ) |>.and less).exists
  have lower := (survives A pa t pos).2.2.2 a ha; rw [same t pos] at lower
  have e := mul_le_mul_of_nonneg_left (lower.trans (survives B pb t pos).2.2.1) (exp_pos (t*a)).le
  have cancel : exp (t*a)*exp (-(t*a))=1 := by rw [←exp_add,add_neg_cancel,exp_zero]
  have sum (C : List ℝ) : exp (t*a)*(C.map fun r => exp (-(t*r))).sum=
      (C.map fun c => exp (-(t*(c-a)))).sum := by
    induction C with
    | nil => simp
    | cons c C ih => simp only [List.map_cons,List.sum_cons,mul_add,ih,←exp_add]; congr 2; ring
  rw [cancel,sum] at e; exact lt.not_ge e

/-- **Finitely many last-arrival probabilities identify every rate in a parallel panel.**
An independent clock of positive rate $r$ remains unfinished at exposure $t$ with
probability $e^{-tr}$. Compare panels of sizes $m,n$, allowing repeated rates and empty
panels. If their all-finished probabilities agree at $2^m+2^n$ or more distinct positive
exposures, the two rate lists are permutations. At integer exposures the same product is
the completion probability for geometric waiting times with per-tick failure chance
$e^{-r}$. The bound on the number of exposures need not be minimal.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up finite products. The recovery of
individual clock rates from the distribution of the last success time is proved here. -/
theorem parallel_coin_clock_identification (A B : List ℝ) (pa : ∀ r ∈ A, 0 < r)
    (pb : ∀ r ∈ B, 0 < r) (T : Finset ℝ)
    (many : 2 ^ A.length + 2 ^ B.length ≤ T.card) :
    (∀ t∈T,(A.map (fun r => 1-exp (-(t*r)))).prod=(B.map (fun r => 1-exp (-(t*r)))).prod) ↔
      A.Perm B := by
  classical
  have perm {L M : List ℝ} (h : L.Perm M) t : finishAt L t=finishAt M t := (h.map _).prod_eq
  refine ⟨?_,fun h t _ => perm h t⟩; intro obs
  let L := terms A ++ (terms B).map (fun z => (z.1,-z.2)); let U := (L.map Prod.fst).toFinset
  let c := fun x => (L.map (fun z => if z.1=x then z.2 else 0)).sum
  have length (V : List ℝ) : (terms V).length=2^V.length := by
    induction V with
    | nil => simp [terms]
    | cons v V ih => simp [terms,ih,pow_succ]; omega
  have size : U.card≤T.card := by
    apply le_trans ((L.map Prod.fst).toFinset_card_le); simpa [L,length] using many
  have regroup (V : List (ℝ × ℝ)) (t : ℝ) (h : ∀ z∈V,z.1∈U) :
      (∑ x∈U,(V.map (fun z => if z.1=x then z.2 else 0)).sum*exp (-(t*x)))=
        (V.map (fun z => z.2*exp (-(t*z.1)))).sum := by
    induction V with
    | nil => simp
    | cons z V ih =>
      simp only [List.map_cons,List.sum_cons,add_mul,sum_add_distrib,ite_mul,zero_mul,
        sum_ite_eq,ite_eq_left (h z (by simp)),ih (fun a m => h _ (List.mem_cons_of_mem _ m))]
  have eval t : (∑ x∈U,c x*exp (-(t*x)))=finishAt A t-finishAt B t := by
    rw [regroup L t (fun z h => by simp [U,List.mem_map_of_mem h])]
    rw [expansion,expansion]; dsimp only [L]
    simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,
      neg_mul,sub_eq_add_neg]; congr 1
    induction terms B with | nil => simp | cons x L ih => simp [ih,add_comm]
  have zero := eq_zero_of_sum_mul_exp_eq_zero size c
    (fun t ht => by rw [eval]; exact sub_eq_zero.mpr (obs _ ht))
  have same t : finishAt A t=finishAt B t := sub_eq_zero.mp (by
    rw [←eval]; exact sum_eq_zero fun x hx => by rw [zero _ hx,zero_mul])
  have recover (L M : List ℝ) (l : ∀ r∈L,0<r) (m : ∀ r∈M,0<r)
      (eq : ∀ t : ℝ,0<t → finishAt L t=finishAt M t) : L.Perm M := by
    induction hlen : L.length using Nat.strong_induction_on generalizing L M with
    | ind len ih =>
      by_cases ne : L=[]
      · subst L; cases M with
        | nil => exact List.Perm.refl _
        | cons a M =>
          obtain ⟨_,h,_⟩ := tail_order a (a::M) [] m l (by simp) (fun t h => (eq t h).symm)
          simp at h
      · obtain ⟨x,xl,least⟩ := exists_min_image L.toFinset id
          (by obtain ⟨a,m⟩ := List.exists_mem_of_ne_nil L ne; exact ⟨a,by simpa using m⟩)
        have xs : x∈L := List.mem_toFinset.mp xl; obtain ⟨b,bm,bx⟩ := tail_order x L M l m xs eq
        obtain ⟨a,al,ab⟩ := tail_order b M L m l bm (fun t h => (eq t h).symm)
        have e : b=x := le_antisymm bx ((least a (List.mem_toFinset.mpr al)).trans ab); subst b
        have pl := List.perm_cons_erase xs; have pm := List.perm_cons_erase bm
        apply pl.trans; apply List.Perm.trans _ pm.symm; apply List.Perm.cons x
        have shorter : (L.erase x).length<len := by
          rw [←hlen,List.length_erase_of_mem xs]; have := List.length_pos_iff.mpr ne; omega
        apply ih (L.erase x).length shorter (L.erase x)
          (M.erase x)
          (fun z hz => l _ (List.mem_of_mem_erase hz))
          (fun z hz => m _ (List.mem_of_mem_erase hz)) _ rfl
        intro t h; have eq2 := (perm pl t).symm.trans ((eq t h).trans (perm pm t))
        exact mul_left_cancel₀ (sub_pos.mpr (exp_lt_one_iff.mpr
          (neg_neg_of_pos (mul_pos h (l _ xs))))).ne' eq2
  exact recover A B pa pb (fun t _ => same t)

end MathlibExt.Probability
