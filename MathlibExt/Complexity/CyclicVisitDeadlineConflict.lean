/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

private def edge5 (a b : Fin 5) : Prop := b=a+1 ∨ a=b+1
private instance instDecidableEdge5 (a b : Fin 5) : Decidable (edge5 a b) := by
  unfold edge5; infer_instance

private theorem coverage (a b c d e : Fin 5) (diff : [a, b, c, d, e].Nodup) :
    (edge5 e b ∨ edge5 e c ∨ edge5 e d) ∧ (edge5 c d ∨ edge5 c e ∨ edge5 d e) ∧
    (edge5 a b ∨ edge5 a c ∨ edge5 a d) ∧ (edge5 a b ∨ edge5 a c ∨ edge5 b c) := by
  revert c d e; fin_cases a <;> fin_cases b <;> decide

/-- **Two-visit and three-visit deadline optima can conflict at six gaps but not at five.**
Order nonnegative integer gaps around a cyclic service tour. Starting just after any service,
the next two or three visits must finish by their respective deadlines. For five sorted
gaps $a\le b\le c\le d\le e$, write $S$ for their sum. A single cyclic order achieves
both deadlines precisely when the two-visit allowance is at least $\max(b+e,c+d)$ and
the three-visit allowance is at least $S-\min(a+d,b+c)$. For six gaps of lengths one
through six, the entire Pareto frontier instead consists of $(8,12)$ and $(9,11)$:
although separately attainable, the two deadlines eight and eleven are incompatible.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, provides finite-coordinate sampling for a
service start. The worst-start deadlines and their compatibility comparison are proved here. -/
theorem cyclic_visit_deadline_conflict :
    let ok := fun {n : ℕ} (g : Fin (n+1) → ℕ) (p : Equiv.Perm (Fin (n+1))) (A B : ℕ) =>
      ∀ i, g (p i)+g (p (i+1))≤A ∧ g (p i)+g (p (i+1))+g (p (i+2))≤B
    (∀ (g : Fin 5 → ℕ),Monotone g → ∀ A B : ℕ,
      (∃ p,ok g p A B) ↔ max (g 1+g 4) (g 2+g 3)≤A ∧
        (∑ i,g i)≤B+min (g 0+g 3) (g 1+g 2)) ∧
      ∀ A B : ℕ,(∃ p,ok (fun i : Fin 6 => i.val+1) p A B) ↔
        (8≤A ∧ 12≤B) ∨ (9≤A ∧ 11≤B) := by
  classical
  intro ok
  constructor
  · intro g mono A B
    have h01 := mono (show (0:Fin 5)≤1 by decide); have h12 := mono (show (1:Fin 5)≤2 by decide)
    have h23 := mono (show (2:Fin 5)≤3 by decide); have h34 := mono (show (3:Fin 5)≤4 by decide)
    constructor
    · rintro ⟨p,fit⟩
      let v := fun i => g (p i)
      have s : (∑ i,v i)=∑ i,g i := Equiv.sum_comp p g
      have rotate i : v i+v (i+1)+v (i+2)+v (i+3)+v (i+4)=∑ j,g j := by
        have cycle : (∑ j : Fin 5,v (i+j))=∑ j,v j := Equiv.sum_comp (Equiv.addLeft i) v
        rw [Fin.sum_univ_five,add_zero] at cycle; exact cycle.trans s
      have onEdge i j (h : edge5 (p.symm i) (p.symm j)) :
          g i+g j≤A ∧ (∑ t,g t)≤B+(g i+g j) := by
        have atEdge k : v k+v (k+1)≤A ∧ (∑ t,g t)≤B+(v k+v (k+1)) := by
          have tail := (fit (k+2)).2
          change v (k+2)+v (k+2+1)+v (k+2+2)≤B at tail
          have shifts : ∀ k : Fin 5,k+2+1=k+3 ∧ k+2+2=k+4 := by decide
          rw [(shifts k).1,(shifts k).2] at tail
          have z := rotate k
          exact ⟨(fit k).1,by omega⟩
        rcases h with e|e
        · have step := atEdge (p.symm i); rw [←e] at step; simpa [v] using step
        · have step := atEdge (p.symm j); rw [←e] at step; simpa [v,Nat.add_comm] using step
      have distinct : [p.symm 0,p.symm 1,p.symm 2,p.symm 3,p.symm 4].Nodup := by simp
      obtain ⟨big,trio,tiny,low⟩ := coverage _ _ _ _ _ distinct
      have bound1 : g 1+g 4≤A := by rcases big with w|w|w <;> have h := (onEdge _ _ w).1 <;> omega
      have bound2 : g 2+g 3≤A := by rcases trio with w|w|w <;> have h := (onEdge _ _ w).1 <;> omega
      have cap1 : (∑ t,g t)≤B+(g 0+g 3) := by
        rcases tiny with w|w|w <;> have h := (onEdge _ _ w).2 <;> omega
      have cap2 : (∑ t,g t)≤B+(g 1+g 2) := by
        rcases low with w|w|w <;> have h := (onEdge _ _ w).2 <;> omega
      exact ⟨max_le bound1 bound2,by omega⟩
    · rintro ⟨two,three⟩
      let e : Fin 5 ≃ Fin 5 := ⟨![0,3,2,1,4],![0,3,2,1,4],by decide,by decide⟩
      rw [Fin.sum_univ_five] at three
      refine ⟨e,?_⟩; intro i; fin_cases i <;>
        dsimp [e,Matrix.cons_val_succ,Matrix.cons_val_zero] <;> constructor <;> omega
  · intro A B
    let f := fun i : Fin 6 => i.val+1
    have ext6 (p : Equiv.Perm (Fin 6)) (i : Fin 6) :
        f (p i)+f (p (i+1))+f (p (i+2))+f (p (i+3))+f (p (i+4))+f (p (i+5))=21 := by
      have z : (∑ j : Fin 6,f (p (i+j)))=∑ j,f j := Equiv.sum_comp ((Equiv.addLeft i).trans p) f
      rw [show (∑ j,f j)=21 by decide,Fin.sum_univ_six,add_zero] at z; exact z
    constructor
    · rintro ⟨p,fit⟩; let v := fun i => f (p i)
      have noSame {i j : Fin 6} (ij : i≠j) : v i≠v j := by
        intro e; apply ij; apply p.injective; apply Fin.ext
        change (p i).val+1=(p j).val+1 at e; omega
      have six := p.apply_symm_apply (5 : Fin 6); let ix := p.symm 5
      have six' : v ix=6 := by dsimp only [v,ix,f]; rw [six]; decide
      have limits j : 1≤v j ∧ v j≤6 := by dsimp [v,f]; have h := (p j).isLt; omega
      have prev : ∀ i : Fin 6,i+5+1=i := by decide
      have edge i := (fit i).1
      change ∀ i,v i+v (i+1)≤A at edge
      have a := edge ix; have b := edge (ix+5); rw [prev] at b
      have different : ∀ j : Fin 6,j+5≠j+1 := by decide
      have neq := noSame (different ix)
      have pa : 8≤A := by have t := limits (ix+1); have u := limits (ix+5); omega
      have tri i : v i+v (i+1)+v (i+2)≤B := (fit i).2
      have total i : v i+v (i+1)+v (i+2)+v (i+3)+v (i+4)+v (i+5)=21 := ext6 p i
      have both i : 21-B≤v i+v (i+1)+v (i+2) := by
        have tail := tri (i+3)
        have shifts : ∀ j : Fin 6,j+3+1=j+4 ∧ j+3+2=j+5 := by decide
        rw [(shifts i).1,(shifts i).2] at tail; have eq := total i; omega
      have pb : 11≤B := by have u := both ix; have t := tri ix; omega
      by_cases small : A=8
      · have up : 12≤B := by
          by_contra! bad
          have opp i : v (i+3)≤v i+1 ∧ v i≤v (i+3)+1 := by
            have v1 := both i; have v2 := tri i; have v3 := both (i+1); have v4 := tri (i+1)
            have shifts : ∀ j : Fin 6,j+1+1=j+2 ∧ j+1+2=j+3 := by decide
            rw [(shifts i).1,(shifts i).2] at v3 v4
            omega
          have oneNear : v (ix+1)=1 ∨ v (ix+5)=1 := by
            have n1 := limits (ix+1); have n5 := limits (ix+5); omega
          have lowDisjoint : ∀ i j : Fin 6,j=i+2 ∨ j=i+4 → j≠i ∧ j≠i+3 := by decide
          have arg (x y : Fin 6) (x1 : v x=1) (y2 : v y=2) (dist : y=x+2 ∨ y=x+4) : False := by
            have z := opp x
            have across : ∀ i : Fin 6,i+3≠i := by decide
            have diff := noSame (across x)
            have d := noSame (lowDisjoint x y dist).2; have m := limits (x+3); omega
          rcases oneNear with left|right
          · exact arg (ix+1) (ix+5) left (by have m:=limits (ix+5); omega)
              (Or.inr (by rw [add_assoc]; rfl))
          · exact arg (ix+5) (ix+1) right (by have m:=limits (ix+1); omega)
              (Or.inl (by rw [add_assoc]; change ix+1=ix+1; rfl))
        exact Or.inl ⟨pa,up⟩
      · exact Or.inr ⟨by omega,pb⟩
    · rintro (⟨a,b⟩|⟨a,b⟩)
      · let e : Fin 6 ≃ Fin 6 := ⟨![0,4,2,3,1,5],![0,4,2,3,1,5],by decide,by decide⟩
        have small : ok f e 8 12 := by decide
        exact ⟨e,fun i => ⟨(small i).1.trans a,(small i).2.trans b⟩⟩
      · let e : Fin 6 ≃ Fin 6 := ⟨![0,3,4,1,2,5],![0,3,4,1,2,5],by decide,by decide⟩
        have small : ok f e 9 11 := by decide
        exact ⟨e,fun i => ⟨(small i).1.trans a,(small i).2.trans b⟩⟩

end MathlibExt.Probability
