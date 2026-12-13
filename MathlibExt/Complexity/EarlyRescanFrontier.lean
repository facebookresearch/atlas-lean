/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

/-- **A budget of late rescans buys a sharp two-slope frontier for early confirmations.**
Two scan times are individually uniform on a slotted calendar and its reflection. Each of
$d>0$ columns contains levels zero through $q$, $q\ge1$; columns in $T$ have one extra
level. Slot $(i,j)$ is at time $dj+i$. Pair the passes by any permutation $e$, using the
reflected time for $e(i,j)$. Finishing at least $d$ ticks before the reflection center
means the partner is at least $d$ slots ahead; finishing late means it is behind. With
at most $b$ late outcomes, $0\le b\le d$, the most early outcomes possible is
$qb+\min(b,|T|)$. Divide both counts by the number of slots for probabilities. Tall
columns need not be consecutive, so the last level may have holes. Rotations of selected
columns attain the bound, even though competing permutations need not preserve columns.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies finite-coordinate sampling; the
deterministic couplings and sharp deadline tradeoff are local. -/
theorem early_rescan_frontier (d q : ℕ) (width : 0 < d) (height : 0 < q)
    (T : Finset (Fin d)) :
    let h := fun i : Fin d => q+(if i∈T then 1 else 0)
    let X := (i : Fin d) × Fin (h i+1)
    let pos := fun x : X => x.2.val*d+x.1.val
    let E := fun e : Equiv.Perm X => ∑ x,if pos x+d≤pos (e x) then 1 else 0
    let L := fun e : Equiv.Perm X => ∑ x,if pos (e x)<pos x then 1 else 0
    ∀ b≤d,IsGreatest {v : ℕ | ∃ e,L e≤b ∧ E e=v} (q*b+min b T.card) := by
  classical
  intro h X pos E L b bd
  let roof := fun x : X => q<x.2.val
  have level {x y : X} (lt : x.2.val<y.2.val) : pos x<pos y := by
    have v := Nat.mul_le_mul_right d (show x.2.val+1≤y.2.val by omega)
    dsimp only [pos]; rw [Nat.add_mul,one_mul] at v; have low := x.1.isLt; omega
  have levelEarly {x y : X} (early : pos x+d≤pos y) : x.2.val<y.2.val := by
    by_contra! ge; have z := Nat.mul_le_mul_right d ge; have high := y.1.isLt
    dsimp only [pos] at early; omega
  have roofCount : (∑ x : X,if roof x then 1 else 0)=T.card := by
    rw [Fintype.sum_sigma]; calc
      _ = ∑ i : Fin d,if i∈T then 1 else 0 := by
        apply sum_congr rfl; intro i _; rw [Fin.sum_univ_castSucc]
        have cap : (q+(if i∈T then 1 else 0))≤q+1 := by split <;> omega
        have inner (j : Fin (h i)) : ¬roof ⟨i,j.castSucc⟩ :=
          not_lt.mpr (Nat.le_of_lt_succ (j.isLt.trans_le cap))
        have zero : (∑ j : Fin (h i),if roof ⟨i,j.castSucc⟩ then 1 else 0)=0 :=
          sum_eq_zero fun j _ => ite_eq_right (inner j)
        rw [zero,zero_add]; by_cases ti : i∈T <;> simp [roof,h,ti]
      _ = _ := by simp
  have upper (e : Equiv.Perm X) : E e≤q*L e+min (L e) T.card := by
    let esc := fun x : X => if pos (e x)<pos x ∧ roof x then 1 else 0
    have site (x : X) : (if pos x+d≤pos (e x) then 1 else 0)+x.2.val ≤
        (e x).2.val+q*(if pos (e x)<pos x then 1 else 0)+esc x := by
      by_cases late : pos (e x)<pos x
      · have no : ¬pos x+d≤pos (e x) := by omega
        by_cases top : roof x
        · have cap := x.2.isLt; have hq : h x.1≤q+1 := by dsimp only [h]; split <;> omega
          simp [no,late,esc,top]; omega
        · have cap : x.2.val≤q := Nat.le_of_not_gt top
          simp [no,late,esc,top]; omega
      · have monot : x.2.val≤(e x).2.val := le_of_not_gt fun lt => late (level lt)
        by_cases early : pos x+d≤pos (e x)
        · have inc := levelEarly early; simp [late,esc,early]; omega
        · simpa [late,esc,early] using monot
    have summed := sum_le_sum (s:=univ) fun x _ => site x
    simp only [sum_add_distrib,←mul_sum,Equiv.sum_comp e (fun x : X => x.2.val)] at summed
    have a : (∑ x,esc x)≤L e := sum_le_sum fun x _ => by dsimp [esc]; split <;> split <;> omega
    have c : (∑ x,esc x)≤T.card := by
      rw [←roofCount]; apply sum_le_sum; intro x _; dsimp only [esc]; split <;> split <;> omega
    change E e+(∑ x : X,x.2.val)≤(∑ x : X,x.2.val)+q*L e+∑ x,esc x at summed
    have low := le_min a c; omega
  have select : ∃ S : Finset (Fin d),S.card=b ∧ (S⊆T ∨ T⊆S) := by
    rcases le_total b T.card with v|v
    · obtain ⟨S,sub,sz⟩ := exists_subset_card_eq v; exact ⟨S,sz,Or.inl sub⟩
    · obtain ⟨S,sub,sz⟩ := exists_superset_card_eq v (by simpa using bd); exact ⟨S,sz,Or.inr sub⟩
  obtain ⟨S,sz,nest⟩ := select
  let e : Equiv.Perm X := Equiv.sigmaCongrRight fun i =>
    if i∈S then finRotate (h i+1) else Equiv.refl _
  have cardcap : (S∩T).card=min b T.card := by
    rcases nest with sa|ta
    · rw [inter_eq_left.mpr sa,min_eq_left (sz ▸ card_le_card sa),sz]
    · rw [inter_eq_right.mpr ta,min_eq_right (sz ▸ card_le_card ta)]
  have hpos i : 0<h i := by dsimp only [h]; omega
  have one i (j : Fin (h i)) (hi : i∈S) :
      pos (e ⟨i,j.castSucc⟩)=pos ⟨i,j.castSucc⟩+d := by
    change ((if i∈S then finRotate (h i+1) else Equiv.refl _) j.castSucc).val*d+i.val=_
    rw [ite_eq_left hi,coe_finRotate_of_ne_last (Fin.castSucc_ne_last j)]; dsimp [pos]; ring
  have last i (hi : i∈S) : pos (e ⟨i,Fin.last (h i)⟩)<pos ⟨i,Fin.last (h i)⟩ := by
    change ((if i∈S then finRotate (h i+1) else Equiv.refl _) _).val*d+i.val<_
    rw [ite_eq_left hi,finRotate_last]; dsimp [pos]; have z := Nat.mul_pos (hpos i) width; omega
  have fixed i (j : Fin (h i+1)) (hi : i∉S) : e ⟨i,j⟩=⟨i,j⟩ := by
    change (⟨i,(if i∈S then finRotate (h i+1) else Equiv.refl _) j⟩ : X)=⟨i,j⟩
    rw [ite_eq_right hi]; rfl
  have late : L e=b := by
    dsimp only [L]; rw [Fintype.sum_sigma]; calc
      _ = ∑ i : Fin d,if i∈S then 1 else 0 := by
        apply sum_congr rfl; intro i _; by_cases hi : i∈S
        · rw [Fin.sum_univ_castSucc]; simp [one i _ hi,last i hi,hi]
        · simp [fixed i _ hi,hi]
      _ = _ := by simpa using sz
  have early : E e=q*b+min b T.card := by
    dsimp only [E]; rw [Fintype.sum_sigma]; calc
      _ = ∑ i : Fin d,if i∈S then h i else 0 := by
        apply sum_congr rfl; intro i _; by_cases hi : i∈S
        · have z := last i hi
          have no : ¬pos ⟨i,Fin.last (h i)⟩+d≤pos (e ⟨i,Fin.last (h i)⟩) := by omega
          rw [Fin.sum_univ_castSucc]; simp [one i _ hi,no,hi]
        · simp [fixed i _ hi,hi,width.ne']
      _ = _ := by rw [sum_ite_mem,univ_inter]; dsimp only [h]; rw [sum_add_distrib]
                  simp [cardcap,sz,Nat.mul_comm]
  exact ⟨⟨e,late.le,early⟩,fun x ⟨g,cap,eq⟩ => eq ▸ (upper g).trans
    (Nat.add_le_add (Nat.mul_le_mul_left q cap) (min_le_min_right _ cap))⟩

end MathlibExt.Probability
