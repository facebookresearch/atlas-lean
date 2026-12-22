/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Repeated audits of one-tick roots of a known odd clock -/

@[expose] public section
namespace ClockRootAudit
open Finset

/-- **A one-tick candidate changes the clock cycle and adds a cycle-dependent phase.**
Each named cycle has the same positive odd length. A state consists of its
cycle name and its clock coordinate. The proposed row first chooses the next
cycle and then adds the specified phase. Whether two ticks actually advance
one clock position is a separate condition.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies transition tables. The audited clock presentation is local. Defined here. -/
def row {I : Type*} (m : Nat) (s : I → I) (a : I → ZMod (2 * m + 1))
    (v : I × ZMod (2 * m + 1)) := (s v.1,v.2+a v.1)

private theorem factor {I : Type*} (m : Nat) (g : I × ZMod (2 * m + 1) → I × ZMod (2 * m + 1))
    (root : ∀ v, g (g v) = (v.1, v.2 + 1)) :
    ∃ s a,g=row m s a ∧ (∀ i,s (s i)=i) ∧ ∀ i,a i+a (s i)=1 := by
  let s:=fun i => (g (i,0)).1; let a:=fun i => (g (i,0)).2
  have tick i x : g (i,x+1)=((g (i,x)).1,(g (i,x)).2+1) := by
    rw [←root (i,x),root (g (i,x))]
  have phase i (k : Nat) : g (i,(k:ZMod (2 * m + 1)))=(s i,(k:ZMod (2 * m + 1))+a i) := by
    induction k with
    | zero => simp [s,a]
    | succ k ih => rw [Nat.cast_succ,tick,ih]; simp [add_assoc,add_left_comm,add_comm]
  have eq : g=row m s a := by
    funext ⟨i,x⟩; have h:=phase i x.val; simpa [row] using h
  refine ⟨s,a,eq,?_,?_⟩ <;> intro i <;> have h:=root (i,0) <;> rw [eq] at h
  · simpa [row] using congrArg Prod.fst h
  · simpa [row] using congrArg Prod.snd h

private theorem sameRow {I : Type*} {m : Nat} (s t : I → I) (a b : I → ZMod (2 * m + 1)) (i : I) x :
    row m s a (i,x)=row m t b (i,x) ↔ s i=t i ∧ a i=b i := by simp [row]

private theorem half (m : Nat) : (m+1 : ZMod (2 * m + 1))+(m+1)=1 := by
  have z : ((2 * m + 1 : Nat) : ZMod (2 * m + 1))=0 := ZMod.natCast_self _
  push_cast at z; linear_combination z

private theorem uniqueHalf {m : Nat} (a b : ZMod (2 * m + 1))
    (A : a + a = 1) (B : b + b = 1) : a = b := by
  calc a = ((m+1)+(m+1))*a := by rw [half]; ring
       _ = (m+1)*(a+a) := by ring
       _ = (m+1)*(b+b) := by rw [A,B]
       _ = ((m+1)+(m+1))*b := by ring
       _ = b := by rw [half]; ring

/-- **Two-cycle witnesses suffice against every altered root of an odd permutation clock.**
The two-tick clock has finitely many named cycles, all of the same positive
odd length. A given one-step reference pairs some cycles and advances on the
others; its phases add to one over every two steps. Buy any natural number
of observations on each cycle, at any one chosen position there. For every
positive required distance, every different one-step table with the same
two-tick action disagrees on that many tickets exactly when each reference
pair has that many tickets together, and any two different unpaired cycles
have that many together. Rival tables are not required to preserve the old
pairing. Each listed obstruction can be realized by changing exactly its two
cycles. For e arbitrary wrong reports in either explanation use distance 2e+1.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
deterministic letter rows. The bounded-error audit and witnesses are local. Proved here. -/
theorem robust {I : Type*} [Fintype I] [DecidableEq I] (m : Nat) (s : I → I)
    (a : I → ZMod (2 * m + 1)) (inv : ∀ i, s (s i) = i) (offset : ∀ i, a i + a (s i) = 1)
    (x : I → ZMod (2 * m + 1)) (tickets : I → Nat) (d : Nat) :
    let k := d+1
    let F:=row m s a
    let dist:=fun g : I × ZMod (2 * m + 1) → I × ZMod (2 * m + 1) =>
      ∑ i,if g (i,x i)=F (i,x i) then 0 else tickets i
    (∀ g, (∀ v,g (g v)=(v.1,v.2+1)) → g ≠ F → k ≤ dist g) ↔
      (∀ i,s i ≠ i → k ≤ tickets i+tickets (s i)) ∧
        ∀ i j,i ≠ j → s i=i → s j=j → k ≤ tickets i+tickets j := by
  classical
  intro k F dist
  have two i j (neq : i≠j) (paired : (s i=j ∧ s j=i) ∨ (s i=i ∧ s j=j)) :
      ∃ g, (∀ v,g (g v)=(v.1,v.2+1)) ∧ g≠F ∧ dist g=tickets i+tickets j := by
    let t:=fun u => if u=i then (if s i=j then i else j) else
                     if u=j then (if s i=j then j else i) else s u
    let b:=fun u => if u=i then (if s i=j then (m+1:ZMod (2 * m + 1)) else 0) else
                     if u=j then (if s i=j then (m+1:ZMod (2 * m + 1)) else 1) else a u
    have safe u (ui : u≠i) (uj : u≠j) : s u≠i ∧ s u≠j := by
      rcases paired with ⟨l,r⟩|⟨l,r⟩ <;> constructor <;> intro e <;>
        have h:=inv u <;> rw [e] at h <;> grind
    let g:=row m t b
    have change u : (g (u,x u)=F (u,x u)) ↔ u≠i ∧ u≠j := by
      dsimp only [g,F]; rw [sameRow]; dsimp [t,b]; rcases paired with ⟨l,r⟩|⟨l,r⟩ <;>
        by_cases ui : u=i <;> by_cases uj : u=j <;> simp_all; grind
    refine ⟨g,?_,?_,?_⟩
    · rintro ⟨u,y⟩; dsimp [g,row]; apply Prod.ext
      · change t (t u)=u
        rcases paired with ⟨l,r⟩|⟨l,r⟩ <;> by_cases ui : u=i <;> by_cases uj : u=j <;>
          simp_all [t]
      · change y+b u+b (t u)=y+1; rw [add_assoc]; congr 1
        rcases paired with ⟨l,r⟩|⟨l,r⟩ <;> by_cases ui : u=i <;> by_cases uj : u=j <;>
          simp_all [t,b,half]; grind
    · intro eq; exact (change i).1 (congrFun eq (i,x i)) |>.1 rfl
    · change (∑ u, if g (u,x u)=F (u,x u) then 0 else tickets u)=_
      have term u : (if g (u,x u)=F (u,x u) then 0 else tickets u)=
          (if u=i then tickets i else 0)+(if u=j then tickets j else 0) := by
        by_cases a : u=i <;> by_cases b : u=j <;> simp_all
      simp_rw [term]; rw [sum_add_distrib]; simp
  constructor
  · intro all; constructor
    · intro i ne; obtain ⟨g,good,bad,n⟩:=two i (s i) (Ne.symm ne) (Or.inl ⟨rfl,inv i⟩)
      exact n ▸ all g good bad
    · intro i j ne a b; obtain ⟨g,good,bad,n⟩:=two i j ne (Or.inr ⟨a,b⟩); exact n ▸ all g good bad
  · rintro ⟨pr,sg⟩ g good bad; obtain ⟨t,b,rfl,tt,bb⟩:=factor m g good
    let miss:=fun i => row m t b (i,x i)≠F (i,x i)
    have mdef i : miss i ↔ ¬(t i=s i ∧ b i=a i) := not_congr (sameRow t s b a i (x i))
    have charge i j (ne : i≠j) (mi : miss i) (mj : miss j) :
        tickets i+tickets j≤dist (row m t b) := by
      let v:=fun u => if row m t b (u,x u)=F (u,x u) then 0 else tickets u
      have q : ({i,j}:Finset I)⊆univ := subset_univ _
      have h:=sum_le_sum_of_subset_of_nonneg (f:=v) q (fun _ _ _ => Nat.zero_le _)
      simpa [v,dist,ne,show row m t b (i,x i)≠F (i,x i) from mi,
        show row m t b (j,x j)≠F (j,x j) from mj] using h
    have twin i (mi : miss i) : miss (s i) := by
      intro ok; obtain ⟨map,phase⟩:=(sameRow t s b a _ _).mp ok; rw [inv] at map
      have eq:=tt (s i); rw [map] at eq; have q:=bb (s i); rw [map,phase] at q
      have v:=offset (s i); rw [inv] at v; apply (mdef i).mp mi
      exact ⟨eq,add_left_cancel (q.trans v.symm)⟩
    by_cases has : ∃ i,s i≠i ∧ miss i
    · obtain ⟨i,ne,mi⟩:=has; exact (pr i ne).trans (charge i _ (Ne.symm ne) mi (twin i mi))
    obtain ⟨i,mi⟩: ∃ i,miss i := by
      by_contra! no; apply bad; funext ⟨i,y⟩; exact (sameRow t s b a _ _).2
        (by have eq : row m t b (i,x i)=F (i,x i) := not_ne_iff.mp (no i); exact (sameRow ..).mp eq)
    have si : s i=i := by by_contra ne; exact has ⟨i,ne,mi⟩
    have ti : t i≠i := by
      intro eq; have u:=bb i; rw [eq] at u; have v:=offset i; rw [si] at v
      exact (mdef i).mp mi ⟨eq.trans si.symm,uniqueHalf _ _ u v⟩
    have sj : s (t i)=t i := by
      by_contra ne; have ok : ¬miss (t i) := fun m => has ⟨_,ne,m⟩
      obtain ⟨e,_⟩:=(sameRow t s b a _ _).mp (not_ne_iff.mp ok); rw [tt] at e
      have v:=inv (t i); rw [←e,si] at v; exact ti v.symm
    have mj : miss (t i) := by rw [mdef,tt,sj]; tauto
    exact (sg i _ (Ne.symm ti) si sj).trans (charge i _ (Ne.symm ti) mi mj)

/-- **The most expensive unpaired clock decides whether to omit one row entirely.**
For the finite collection of unpaired reference cycles choose one with the
largest nonnegative rational ticket price; assume at least one such cycle.
There may also be finitely many paired blocks with two independently priced
ends. Tickets are whole repetitions. To survive e erroneous reports in each
explanation, every paired block needs two e plus one tickets together, and
any two distinct unpaired cycles need that many together. A paired block is
priced entirely at its cheaper end. Of the unpaired cycles either omit the
most expensive and buy the full threshold everywhere else, or buy e there
and e plus one everywhere else. The cheaper of these two total prices is
exact, including ties, a single unpaired cycle, and zero ticket prices.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
named transition rows. The minimum repetition-price formula is local. Proved here. -/
theorem price {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] (e : Nat)
    (w : I → ℚ) (p q : J → ℚ) (nn : ∀ i, 0 ≤ w i) (pq : ∀ j, 0 ≤ p j ∧ 0 ≤ q j)
    (h : I) (large : ∀ i, w i ≤ w h) (B : ℚ) :
    let d : Nat := 2*e+1
    let R : ℚ := ∑ i ∈ univ.erase h,w i
    let A : ℚ := (∑ j, min (p j) (q j)*d) + min ((d:ℚ)*R) ((e:ℚ)*w h+(e+1)*R)
    (∃ (x : I → Nat) (y z : J → Nat), (∀ i j,i≠j → d≤x i+x j) ∧ (∀ j,d≤y j+z j) ∧
      (∑ i,w i*x i)+(∑ j,(p j*y j+q j*z j))≤B) ↔ A≤B := by
  classical
  intro d R A
  have du : (d : ℚ)=2*e+1 := by dsimp [d]; push_cast; ring
  let W:=∑ i,w i
  have total i : (∑ k ∈ univ.erase i,w k)=W-w i := by
    have eq:=sum_erase_add univ w (mem_univ i); dsimp only [W]; linarith
  have rem : R=W-w h := total h
  have spend (j : I) (a b : Nat) : (∑ i,w i*(if i=j then (a:ℚ) else b))=
      w j*a+(W-w j)*b := by
    rw [←sum_erase_add univ _ (mem_univ j)]; simp only [ite_true]
    have rest : (∑ i ∈ univ.erase j,w i*(if i=j then (a:ℚ) else b))=∑ i ∈ univ.erase j,w i*b := by
      apply sum_congr rfl; intro i m; simp [(mem_erase.mp m).1]
    rw [rest,←sum_mul,total]; ring
  constructor
  · rintro ⟨x,y,z,single,pairs,cap⟩
    have paired : (∑ j,min (p j) (q j)*d)≤∑ j,(p j*y j+q j*z j) := by
      apply sum_le_sum; intro j _; have h : (d:ℚ)≤y j+z j := by exact_mod_cast pairs j
      calc min (p j) (q j)*d ≤ min (p j) (q j)*(y j+z j) :=
              mul_le_mul_of_nonneg_left h (le_min (pq j).1 (pq j).2)
           _ ≤ _ := by rw [mul_add]; gcongr <;> first | apply min_le_left | apply min_le_right
    obtain ⟨j,_,low⟩:=exists_min_image univ x ⟨h,mem_univ _⟩
    let t:=min e (x j)
    have te : t≤e := min_le_left ..
    have tj : t≤x j := min_le_right ..
    have td : t≤d := by dsimp [d]; omega
    have necessary i : (if i=j then t else d-t)≤x i := by
      split_ifs with eq; · simpa [eq] using tj
      have lo:=low i (mem_univ i); have need:=single i j eq; dsimp only [t,d] at *; omega
    have expense : w j*t+(W-w j)*(d-t)≤∑ i,w i*x i := by
      rw [←Nat.cast_sub td,←spend]; apply sum_le_sum; intro i _
      apply mul_le_mul_of_nonneg_left _ (nn i); have n:=necessary i
      split_ifs at n ⊢ <;> exact_mod_cast n
    have tQ : (t:ℚ)≤e := by exact_mod_cast te
    have lowPrice : w h*t+R*(d-t)≤w j*t+(W-w j)*(d-t) := by
      rw [rem,du]; nlinarith [mul_nonneg (sub_nonneg.mpr (large j))
        (show 0≤2*(e:ℚ)+1-2*t by linarith)]
    have bound : min ((d:ℚ)*R) (e*w h+(e+1)*R)≤w h*t+R*(d-t) := by
      by_cases high : R≤w h
      · apply (min_le_left ..).trans
        nlinarith [mul_nonneg (sub_nonneg.mpr high) (show 0≤(t:ℚ) by positivity)]
      · apply (min_le_right ..).trans; rw [du]
        nlinarith [mul_nonneg (sub_nonneg.mpr tQ) (show 0≤R-w h by linarith)]
    dsimp [A]; linarith
  · intro fit; let t:=if R≤w h then 0 else e
    let x:=fun i => if i=h then t else d-t
    let y:=fun j => if p j≤q j then d else 0
    let z:=fun j => if p j≤q j then 0 else d
    have te : t≤e := by dsimp [t]; split_ifs <;> omega
    have td : t≤d := by dsimp [d]; omega
    have single i j (ne : i≠j) : d≤x i+x j := by
      dsimp [x]; split_ifs <;> first | omega | (dsimp only [d] at *; omega) | grind
    have cost : (∑ i,w i*x i)=w h*t+R*(d-t) := by
      have eq i : (x i:ℚ)=if i=h then (t:ℚ) else (d-t:Nat) := by dsimp [x]; split_ifs <;> rfl
      simp_rw [eq]; rw [spend,←rem,Nat.cast_sub td]
    have rest : (∑ j,(p j*y j+q j*z j))=∑ j,min (p j) (q j)*d := by
      apply sum_congr rfl; intro j _; dsimp [y,z]; split_ifs with le
      · simp [min_eq_left le]
      · simp [min_eq_right (le_of_not_ge le)]
    refine ⟨x,y,z,single,fun j => by dsimp [y,z]; split_ifs <;> omega,?_⟩
    rw [cost,rest]; dsimp only [A] at fit; apply le_trans _ fit; rw [add_comm]; gcongr
    dsimp only [t]; split_ifs with high
    · simp only [Nat.cast_zero,mul_zero,sub_zero,zero_add]; rw [du]; apply le_min
      · exact le_of_eq (mul_comm ..)
      · nlinarith [mul_nonneg (show 0≤(e:ℚ) by positivity) (sub_nonneg.mpr high)]
    · rw [du]; apply le_min <;>
        nlinarith [mul_nonneg (show 0≤(e:ℚ) by positivity) (show 0≤R-w h by linarith)]

end ClockRootAudit
