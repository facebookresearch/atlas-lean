/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Least-trimmed squared location fits are means of optimal consecutive windows.**
For ordered real scores, retain exactly $k>0$ of the first $N$ observations, where $k\le N$.
At any fixed center some consecutive window costs no more than any specified retained set.
The joint minimum over retained sets and centers is the least centered scatter of a window.
A center attains this minimum exactly when it is the mean of a minimizing window. This
allows tied observations and does not assert that every optimal retained set is consecutive.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, asks for variance identities and notes the
real-valued scope of the centered-square identity. The optimal trimmed location and
consecutive-window characterization are proved here. -/
theorem trimmed_score_window (z : ℕ → ℝ) (order : Monotone z) (N k : ℕ) (hk : 0 < k)
    (kn : k ≤ N) :
    let cost := fun (s : Finset ℕ) (x : ℝ) => ∑ i∈s,(z i-x)^2
    let mean := fun (s : Finset ℕ) => (∑ i∈s,z i)/(k:ℝ)
    let W := fun j => Ico j (j+k); let ok := fun s => s⊆range N ∧ s.card=k
    (∀ s,ok s → ∀ x,∃ j,j+k≤N ∧ cost (W j) x≤cost s x) ∧
      ∃ m,IsLeast {d | ∃ s,ok s ∧ ∃ x,cost s x=d} m ∧
        IsLeast {d | ∃ j,j+k≤N ∧ cost (W j) (mean (W j))=d} m ∧
        ∀ x,(∃ s,ok s ∧ cost s x=m) ↔ ∃ j,j+k≤N ∧ mean (W j)=x ∧ cost (W j) x=m := by
  classical
  intro cost mean W ok
  have reach (x : ℝ) (d : ℕ) : ∀ l s,s⊆Ico l (l+d) → s.card=k →
      ∃ j,l≤j ∧ j+k≤l+d ∧ cost (W j) x≤cost s x := by
    induction d with
    | zero => intro l s sub sc; have h := card_le_card sub; simp [sc] at h; omega
    | succ d ih =>
      intro l s sub sc
      let U := Ico l (l+(d+1)); have sz : U.card=d+1 := by simp [U]
      by_cases full : s=U
      · have e : k=d+1 := by rw [←sc,full,sz]
        exact ⟨l,le_rfl,by omega,by rw [full]; simp [W,U,e]⟩
      obtain ⟨j,ju,js⟩ : ∃ j∈U,j∉s := by
        by_contra! bad; exact full (Subset.antisymm sub bad)
      have span := mem_Ico.mp ju
      have shrink (t : Finset ℕ) (ts : t⊆U) (tc : t.card=k) (loss : cost t x≤cost s x)
          (endp : l∉t ∨ l+d∉t) : ∃ j,l≤j ∧ j+k≤l+(d+1) ∧ cost (W j) x≤cost s x := by
        rcases endp with lo|hi
        · have small : t⊆Ico (l+1) (l+1+d) := by
            intro i hi; have b := mem_Ico.mp (ts hi)
            exact mem_Ico.mpr ⟨by by_contra! e; exact lo (by rwa [show l=i by omega]),by omega⟩
          obtain ⟨j,p,q,b⟩ := ih _ _ small tc; exact ⟨j,by omega,by omega,b.trans loss⟩
        · have small : t⊆Ico l (l+d) := by
            intro i mem; have h := mem_Ico.mp (ts mem)
            exact mem_Ico.mpr ⟨h.1,by by_contra! e; exact hi (by rwa [show l+d=i by omega])⟩
          obtain ⟨j,p,q,b⟩ := ih _ _ small tc; exact ⟨j,p,by omega,b.trans loss⟩
      by_cases lo : l∈s
      · by_cases hi : l+d∈s
        · have swap (i : ℕ) (mem : i∈s) (bad : (z j-x)^2≤(z i-x)^2) :
              ∃ t,t⊆U ∧ t.card=k ∧ cost t x≤cost s x ∧ i∉t := by
            let t := insert j (s.erase i)
            have out : j∉s.erase i := fun e => js (mem_of_mem_erase e)
            have neq : i≠j := fun e => js (e ▸ mem)
            refine ⟨t,insert_subset ju ((erase_subset ..).trans sub),?_,?_,?_⟩
            · dsimp only [t]; rw [card_insert_of_notMem out,card_erase_of_mem mem,sc]; omega
            · dsimp only [cost,t]; rw [sum_insert out]
              linarith only [bad,sum_erase_add s (fun i => (z i-x)^2) mem]
            · simp [t,neq]
          have middle := order span.1; have upper := order (show j≤l+d by omega)
          rcases le_total (z j) x with le|le
          · have gap : 0≤2*x-z j-z l := by linarith only [middle,le]
            have sq : (z j-x)^2≤(z l-x)^2 := by
              nlinarith only [mul_nonneg (sub_nonneg.mpr middle) gap]
            obtain ⟨t,u,c,b,out⟩ := swap l lo sq
            exact shrink t u c b (Or.inl out)
          · obtain ⟨t,u,c,b,out⟩ := swap (l+d) hi (sq_le_sq' (by linarith) (by linarith))
            exact shrink t u c b (Or.inr out)
        · exact shrink s sub sc le_rfl (Or.inr hi)
      · exact shrink s sub sc le_rfl (Or.inl lo)
  have cut s (hs : ok s) x : ∃ j,j+k≤N ∧ cost (W j) x≤cost s x := by
    obtain ⟨j,_,b,e⟩ := reach x N 0 s (by simpa using hs.1) hs.2; exact ⟨j,by simpa using b,e⟩
  have wc j (bound : j+k≤N) : ok (W j) := by
    refine ⟨fun i hi => mem_range.mpr ((mem_Ico.mp hi).2.trans_le bound),by simp [W]⟩
  have square s (hs : s.card=k) x : cost s x=cost s (mean s)+(k:ℝ)*(x-mean s)^2 := by
    have nonz : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
    have e : (k:ℝ)*mean s=∑ i∈s,z i := by dsimp only [mean]; field_simp
    have term i : (z i-x)^2=(z i-mean s)^2+(x^2-(mean s)^2)-z i*(2*(x-mean s)) := by ring
    dsimp only [cost]; simp_rw [term,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,hs,
      ←sum_mul,←e]; ring
  let J := range (N-k+1); obtain ⟨j,mem,small⟩ := exists_min_image J
    (fun j => cost (W j) (mean (W j))) ⟨0,mem_range.mpr (by omega)⟩
  have bound : j+k≤N := by have := mem_range.mp mem; omega
  let m := cost (W j) (mean (W j))
  have cmp t (h : t+k≤N) : m≤cost (W t) (mean (W t)) := small t (mem_range.mpr (by omega))
  have pk : (0:ℝ)<k := by exact_mod_cast hk
  refine ⟨cut,m,⟨⟨W j,wc j bound,mean (W j),rfl⟩,?_⟩,⟨⟨j,bound,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨s,hs,x,rfl⟩; obtain ⟨t,ht,b⟩ := cut s hs x; apply le_trans _ b
    rw [square _ (wc t ht).2 x]
    linarith only [cmp t ht,mul_nonneg pk.le (sq_nonneg (x-mean (W t)))]
  · rintro _ ⟨t,ht,rfl⟩; exact cmp t ht
  · intro x; constructor
    · rintro ⟨s,hs,eq⟩; obtain ⟨t,ht,b⟩ := cut s hs x; rw [eq] at b
      have e := square _ (wc t ht).2 x; have low := cmp t ht
      have z : x=mean (W t) := by
        by_contra ne
        nlinarith only [e,low,b,mul_pos pk (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      exact ⟨t,ht,z.symm,le_antisymm b (z ▸ low)⟩
    · rintro ⟨t,ht,_,e⟩; exact ⟨_,wc t ht,e⟩

end MathlibExt.Probability
