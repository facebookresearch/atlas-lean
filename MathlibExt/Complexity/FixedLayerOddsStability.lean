/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

/-- **One fixed count’s inclusion means stably identify all relative bit odds.**
On a nonempty, nonfull count layer, give each subset mass proportional to the product of
its coordinate odds. For two positive odds tables, the inclusion-mean difference paired
with the log-odds difference equals their symmetrized relative entropy. If every atom in
both layer laws has mass at least $e>0$, this pairing dominates $e/2$ times every squared
difference of relative log odds. Equal inclusion means therefore force a common rescaling
of all odds; a common rescaling leaves the means unchanged.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, states a count-layer sampling problem. The
quantitative recovery of relative heterogeneous odds from inclusion means on one fixed
nontrivial layer is proved here. -/
theorem fixed_layer_odds_stability (n k : ℕ) (kn : k ≤ n) (a b : Fin (n + 2) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    let L := (univ : Finset (Fin (n+2))).powersetCard (k+1)
    let w := fun (v : Fin (n+2) → ℝ) (S : Finset (Fin (n+2))) => ∏ i∈S,v i
    let Z := fun v => ∑ S∈L,w v S
    let P := fun v S => w v S/Z v
    let m := fun v i => ∑ S∈L,if i∈S then P v S else 0
    let d := fun i => log (a i/b i)
    let J := ∑ i,(m a i-m b i)*d i
    J=(∑ S∈L,(P a S-P b S)*log (P a S/P b S)) ∧
      (∀ e : ℝ,0<e → (∀ S∈L,e≤P a S ∧ e≤P b S) → ∀ i j,e*(d i-d j)^2≤2*J) ∧
      (m a=m b ↔ ∃ c : ℝ,0<c ∧ ∀ i,a i=c*b i) := by
  classical
  intro L w Z P m d J
  have active : L.Nonempty := powersetCard_nonempty.mpr (by simp; omega)
  have pw v (hv : ∀ i,0<v i) S : 0<w v S := prod_pos fun i _ => hv i
  have pz v (hv : ∀ i,0<v i) : 0<Z v := sum_pos (fun S _ => pw v hv S) active
  have pp v (hv : ∀ i,0<v i) S : 0<P v S := div_pos (pw v hv S) (pz v hv)
  have norm v (hv : ∀ i,0<v i) : (∑ S∈L,P v S)=1 := by
    dsimp only [P]; rw [←sum_div]; exact div_self (pz v hv).ne'
  let r := fun S => log (P a S/P b S)
  have form S : r S=(∑ i∈S,d i)-log (Z a/Z b) := by
    dsimp only [r,P,d]
    rw [log_div (pp a ha S).ne' (pp b hb S).ne',log_div (pw a ha S).ne' (pz a ha).ne',
      log_div (pw b hb S).ne' (pz b hb).ne',log_div (pz a ha).ne' (pz b hb).ne']
    dsimp only [w]; simp_rw [log_div (ha _).ne' (hb _).ne',sum_sub_distrib,
      log_prod (fun i _ => (ha i).ne'),log_prod (fun i _ => (hb i).ne')]; ring
  have avg v : (∑ S∈L,P v S*(∑ i∈S,d i))=∑ i,m v i*d i := by
    dsimp only [m]; simp_rw [sum_mul,ite_mul,zero_mul,mul_sum]
    rw [sum_comm]; apply sum_congr rfl; intro S _; simp
  let F := fun S => (P a S-P b S)*r S
  have id : (∑ S∈L,F S)=J := by
    simp_rw [F,form,mul_sub,sub_mul,sum_sub_distrib,←sum_mul,norm a ha,norm b hb,avg]
    dsimp only [J]; simp_rw [sub_mul,sum_sub_distrib]; ring
  have lower x y (px : 0<x) (py : 0<y) : min x y*log (x/y)^2≤(x-y)*log (x/y) := by
    have forward s t (pt : 0<t) (le : t≤s) : t*log (s/t)^2≤(s-t)*log (s/t) := by
      have ratio : 1≤s/t := (one_le_div pt).mpr le
      have z := log_le_sub_one_of_pos (zero_lt_one.trans_le ratio)
      have h : t*log (s/t)≤s-t := by
        have e := mul_le_mul_of_nonneg_left z pt.le
        rwa [mul_sub,mul_div_cancel₀ _ pt.ne',mul_one] at e
      simpa [sq,mul_assoc] using mul_le_mul_of_nonneg_right h (log_nonneg ratio)
    rcases le_total x y with le|le
    · rw [min_eq_left le,log_div px.ne' py.ne']; have h := forward y x px le
      rw [log_div py.ne' px.ne'] at h; nlinarith only [h]
    · simpa [min_eq_right le] using forward x y py le
  have non S : 0≤F S := (mul_nonneg (le_min (pp _ ha S).le (pp _ hb S).le) (sq_nonneg _)).trans
    (lower _ _ (pp _ ha S) (pp _ hb S))
  have bound e (ep : 0<e) (small : ∀ S∈L,e≤P a S ∧ e≤P b S) i j : e*(d i-d j)^2≤2*J := by
    by_cases same : i=j
    · subst j; simp only [sub_self,zero_pow (by decide : 2≠0),mul_zero]
      rw [←id]; positivity [sum_nonneg (s := L) (fun S _ => non S)]
    let avail := (univ : Finset (Fin (n+2)))\{i,j}
    obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (s := avail) (n := k)
      (by simp [avail,card_sdiff_of_subset, same]; omega)
    have out u (h : u=i ∨ u=j) : u∉S := fun hu => (mem_sdiff.mp (sub hu)).2 (by simpa using h)
    let U := insert i S; let V := insert j S
    have okU : U∈L := mem_powersetCard.mpr ⟨subset_univ _,by simp [U,out i (Or.inl rfl),sz]⟩
    have okV : V∈L := mem_powersetCard.mpr ⟨subset_univ _,by simp [V,out j (Or.inr rfl),sz]⟩
    have ne : U≠V := by
      intro eq; have h : i∈V := eq ▸ mem_insert_self i S; simp [V,same,out i (Or.inl rfl)] at h
    have diff : r U-r V=d i-d j := by
      simp [form,U,V,sum_insert,out i (Or.inl rfl),out j (Or.inr rfl)]
    have cost T (mem : T∈L) : e*r T^2≤F T :=
      (mul_le_mul_of_nonneg_right (le_min (small T mem).1 (small T mem).2) (sq_nonneg _)).trans
        (lower _ _ (pp _ ha T) (pp _ hb T))
    have le := sum_le_sum_of_subset_of_nonneg (show {U,V}⊆L by
      intro T h; simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> assumption) (fun s _ _ => non s)
    rw [sum_pair ne,id] at le; rw [←diff]
    nlinarith only [le,cost U okU,cost V okV,mul_nonneg ep.le (sq_nonneg (r U+r V))]
  refine ⟨id.symm,bound,⟨?_,?_⟩⟩
  · intro same; obtain ⟨S,_,low⟩ := exists_min_image L (fun T => min (P a T) (P b T)) active
    let e := min (P a S) (P b S); have ep : 0<e := lt_min (pp _ ha S) (pp _ hb S)
    have small T h := le_min_iff.mp (low T h); have zero : J=0 := by dsimp only [J]; rw [same]; simp
    refine ⟨a 0/b 0,div_pos (ha _) (hb _),?_⟩; intro i
    have z := bound e ep small i 0; rw [zero,mul_zero] at z
    have de : d i=d 0 := by nlinarith only [nonpos_of_mul_nonpos_right z ep,sq_nonneg (d i-d 0)]
    have rat := congrArg exp de; dsimp only [d] at rat
    rw [exp_log (div_pos (ha _) (hb _)),exp_log (div_pos (ha _) (hb _))] at rat
    exact (div_eq_iff (hb _).ne').mp rat
  · rintro ⟨c,pc,eq⟩
    have scale S (mem : S∈L) : w a S=c^(k+1)*w b S := by
      simp_rw [w,eq,prod_mul_distrib,prod_const,(mem_powersetCard.mp mem).2]
    have ze : Z a=c^(k+1)*Z b := by dsimp only [Z]; rw [mul_sum]; exact sum_congr rfl scale
    funext i; apply sum_congr rfl; intro S mem; dsimp only [P]
    rw [scale S mem,ze,mul_div_mul_left _ _ (pow_ne_zero _ pc.ne')]

end MathlibExt.Probability
