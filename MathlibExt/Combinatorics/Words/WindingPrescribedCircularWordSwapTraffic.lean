/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Typed crossings for circular words with a pinned winding -/

@[expose] public section
namespace RingWordTraffic
variable {C : Type*}
private abbrev Tag (C : Type*) := C × ℤ
private def shifted (x : Tag C) (n : ℤ) : Tag C := (x.1,x.2+n)
private def cross (n : ℤ) (w : C → C → ℕ) (x y : Tag C) := w x.1 y.1*((y.2-x.2)/n).natAbs
private def row (n : ℤ) (w : C → C → ℕ) (x : Tag C) (l : List (Tag C)) := (l.map (cross n w x)).sum

/-- **The pair ledger counts crossings in a periodic matching with specified integer destinations.**
Each entry of the list is an occurrence: a letter and a lifted destination on the integer
covering line. For each earlier occurrence $(a,s)$ and later occurrence $(b,t)$ in the list,
add $w(a,b)\cdot|(t-s)/n|$, where $/$ is Lean's integer division, rounding down when $n>0$,
and $w$ is any tariff $C\to C\to\mathbb N$. For $n=0$ every quotient is $0$ (Lean's
$x/0=0$), so the ledger is $0$; for negative $n$ it equals the ledger for $-n$.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies words. The circular matching ledger is local. Defined here. -/
def ledger (n : ℤ) (w : C → C → ℕ) : List (C × ℤ) → ℕ
  | [] => 0
  | x::l => (l.map (fun y => w x.1 y.1*((y.2-x.2)/n).natAbs)).sum+ledger n w l

/-- **An exchange trades neighboring occurrences either in the displayed lap or across its seam.**
On the integer lift an interior exchange carries both destinations unchanged. An exchange
of the two ends lowers the last occurrence's target by one circumference on moving it to the
front and raises the first one's target on moving it to the back. The exchange is recorded
by its two letter names, in their clockwise order before exchanging.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word positions. The lifted seam operation is local. Defined here. -/
inductive Step (n : ℤ) : List (C × ℤ) → (C × C) → List (C × ℤ) → Prop
  | inner (p : List (C × ℤ)) (x y : C × ℤ) (s) :
    Step n (p++x::y::s) (x.1,y.1) (p++y::x::s)
  | seam (x y : C × ℤ) (s) : Step n (x::s++[y]) (y.1,x.1)
      ((y.1,y.2-n)::s++[(x.1,x.2+n)])

/-- **A repair records the order of all neighboring exchanges.**
Both endpoints are lifted words on the same circumference. Each step emits the pair of
letters exchanged and passes its actual lifted word to the remaining steps. A zero-step
repair leaves the lift unchanged; it does not reassign origins to repeated letters.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word transformations. The circular repair relation is local. Defined here. -/
inductive Walk (n : ℤ) : List (C × ℤ) → List (C × C) → List (C × ℤ) → Prop
  | done (s) : Walk n s [] s
  | more {s k m tail t} (swap : Step n s k m) (rest : Walk n m tail t) : Walk n s (k::tail) t

private def clean (n : ℤ) (l : List (Tag C)) := (l.map (fun x => x.2%n)).Nodup
private def charge (w : C → C → ℕ) (l : List (C × C)) := (l.map (fun x => w x.1 x.2)).sum
private theorem innerEq (n : ℤ) (w : C → C → ℕ) (p : List (Tag C)) (x y : Tag C) (s) :
    ledger n w (p++x::y::s)+cross n w y x=ledger n w (p++y::x::s)+cross n w x y := by
  induction p with
  | nil => simp [ledger,cross]; omega
  | cons z p ih =>
    have eq : row n w z (p++x::y::s)=row n w z (p++y::x::s) := by simp [row]; ring
    change row n w z (p++x::y::s)+ledger n w (p++x::y::s)+_=
      row n w z (p++y::x::s)+ledger n w (p++y::x::s)+_
    omega

private theorem divFlip (n a b : ℤ) (pos : 0 < n) (ne : a % n ≠ b % n) :
    (a-b)/n= -((b-a)/n)-1 := by
  have no : ¬n ∣ b-a := fun h => ne (Int.modEq_iff_dvd.mpr h)
  rw [show a-b= -(b-a) by ring,Int.neg_ediv,ite_eq_right no,Int.sign_eq_one_of_pos pos]

private theorem rotate (n : ℤ) (pos : 0 < n) (w : C → C → ℕ) (sym : ∀ a b, w a b = w b a)
    (x : Tag C) (s : List (Tag C)) (distinct : ∀ y ∈ s, x.2 % n ≠ y.2 % n) :
    ledger n w (x::s)=ledger n w (s++[shifted x n]) := by
  have eq y (h : y∈s) : cross n w x y=cross n w y (shifted x n) := by
    dsimp [cross,shifted]; rw [sym x.1 y.1,show x.2+n-y.2=(x.2-y.2)+n*1 by ring,
      Int.add_mul_ediv_left _ _ pos.ne',divFlip _ _ _ pos (distinct y h)]; simp
  induction s with
  | nil => simp [ledger]
  | cons y s ih =>
    have old:=ih (fun z h => distinct z (by simp [h])) (fun z h => eq z (by simp [h]))
    have e:=eq y (by simp); dsimp [cross] at e
    simp only [List.cons_append,ledger,List.map_append,List.sum_append,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,add_zero] at old ⊢
    omega

private theorem opposite (n : ℤ) (pos : 0 < n) (w : C → C → ℕ) (sym : ∀ a b, w a b = w b a)
    (x y : Tag C) (ne : x.2 % n ≠ y.2 % n) (desc : y.2 < x.2) : cross n w x y = cross n w y x +
        w x.1 y.1 := by
  have d:=divFlip n x.2 y.2 pos ne
  have neg:=Int.ediv_neg_of_neg_of_pos (show y.2-x.2<0 by omega) pos
  have non:=Int.ediv_nonneg (show 0≤x.2-y.2 by omega) pos.le
  have h : ((y.2-x.2)/n).natAbs=((x.2-y.2)/n).natAbs+1 := by omega
  dsimp only [cross]; rw [h,sym y.1 x.1]; ring

private def down (n : ℤ) (s t : List (Tag C)) : Prop :=
  ledger n (fun _ _ => 1) t < ledger n (fun _ _ => 1) s

private theorem swing {n : ℤ} (pos : 0 < n) {s t : List (Tag C)} {k} (step : Step n s k t)
    (ok : clean n s) :
    clean n t ∧ (∀ w : C → C → ℕ,(∀ i j,w i j=w j i) →
      ledger n w s≤ledger n w t+w k.1 k.2) ∧
    (down n s t → ∀ w : C → C → ℕ,(∀ i j,w i j=w j i) → ledger n w s=ledger n w t+w k.1 k.2) := by
  have solve (x y : Tag C) (ne : x.2%n≠y.2%n) (before after : List (Tag C))
      (eq : ∀ w : C → C → ℕ,(∀ i j,w i j=w j i) →
          ledger n w before+cross n w y x=ledger n w after+cross n w x y) :
      (∀ w,(∀ i j,w i j=w j i) → ledger n w before≤ledger n w after+w x.1 y.1) ∧
      (ledger n (fun _ _ => 1) after<ledger n (fun _ _ => 1) before →
        ∀ w,(∀ i j,w i j=w j i) → ledger n w before=ledger n w after+w x.1 y.1) := by
    rcases lt_or_gt_of_ne (show x.2≠y.2 from fun e => ne (congrArg (·%n) e)) with up|desc
    · have incr (w) sym := opposite n pos w sym y x (Ne.symm ne) up
      constructor
      · intro w sym; have e:=eq w sym; have d:=incr w sym; rw [sym y.1 x.1] at d; omega
      · intro h; have e:=eq (fun _ _ => 1) (fun _ _ => rfl)
        have d:=incr (fun _ _ => 1) (fun _ _ => rfl); omega
    · have diff (w : C → C → ℕ) (sym : ∀ a b,
          w a b=w b a) : ledger n w before=ledger n w after+w x.1 y.1 := by
        have e:=eq w sym; have d:=opposite n pos w sym x y ne desc; omega
      exact ⟨fun w sym => (diff w sym).le,fun _ => diff⟩
  cases step with
  | inner p x y s =>
    have pm:=List.Perm.append_left p (List.Perm.swap x y s); have new:=pm.symm.map (fun z => z.2%n)
    have neu : clean n (p++y::x::s) := new.nodup_iff.mp ok
    have nxy : x.2%n≠y.2%n := by simpa [clean] using (by
      have l:=List.Nodup.of_append_right (show ((p.map (fun z => z.2%n))++(x.2%n)::(y.2%n)::s.map
          (fun z => z.2%n)).Nodup by simpa [clean] using ok)
      exact fun e => (List.nodup_cons.mp l).1 (by simp [e]))
    exact ⟨neu,solve x y nxy _ _ (fun w _ => innerEq n w p x y s)⟩
  | seam x y s =>
    let Y:=shifted y (-n); let X:=shifted x n
    have ex : ∀ z∈s++[y],x.2%n≠z.2%n := by
      intro z h e; have no:=(List.nodup_cons.mp ok).1; exact no (List.mem_map.mpr ⟨z,h,e.symm⟩)
    have ey : ∀ z∈s,y.2%n≠z.2%n := by
      intro z h e; have u : ((s++[y]).map (fun z => z.2%n)).Nodup := (List.nodup_cons.mp ok).2
      rw [List.map_append,List.nodup_append] at u
      exact u.2.2 _ (List.mem_map.mpr ⟨z,h,rfl⟩) _ (by simp) e.symm
    have xy:=ex y (by simp); have shiftX : X.2%n=x.2%n := by simp [X,shifted]
    have shiftY : Y.2%n=y.2%n := by simp [Y,shifted]
    have tail : (s.map (fun z => z.2%n)).Nodup := by
      have u : ((s++[y]).map (fun z => z.2%n)).Nodup := (List.nodup_cons.mp ok).2
      rw [List.map_append] at u; exact u.of_append_left
    have new : clean n (Y::s++[X]) := by
      change (Y.2%n :: (s++[X]).map (fun z => z.2%n)).Nodup
      rw [List.map_append,List.map_singleton,shiftX,shiftY,List.nodup_cons,List.nodup_append]
      refine ⟨?_,tail,by simp,?_⟩
      · simp only [List.mem_append,List.mem_map,List.mem_singleton]; grind
      · intro a ha b hb; obtain ⟨z,m,rfl⟩:=List.mem_map.mp ha; obtain rfl:=List.mem_singleton.mp hb
        exact Ne.symm (ex z (List.mem_append_left _ m))
    refine ⟨new,?_⟩
    have eq (w : C → C → ℕ) (sym : ∀ a b,w a b=w b a) : ledger n w
        (x::s++[y])+cross n w X y=ledger n w (Y::s++[X])+cross n w y X := by
      simp only [List.cons_append]
      rw [rotate n pos w sym x (s++[y]) ex,rotate n pos w sym Y (s++[X]) (by
        intro z h; rw [shiftY]; rcases List.mem_append.mp h with h|h
        · exact ey z h
        · obtain rfl:=List.mem_singleton.mp h; rw [shiftX]; exact Ne.symm xy)]
      have e:=innerEq n w s y X []; simpa [List.append_assoc,Y,X,shifted] using e
    exact solve y X (by rw [shiftX]; exact Ne.symm xy) _ _ eq


private def band (n : ℤ) (l : List (Tag C)) :=
  l.Pairwise (fun a b => 0 ≤ b.2-a.2 ∧ b.2-a.2<n)
private theorem quiet {n : ℤ} (w : C → C → ℕ) (l : List (Tag C)) (h : band n l) : ledger n w l=0 :=
    by
  induction l with
  | nil => rfl
  | cons x s ih =>
    obtain ⟨a,b⟩:=List.pairwise_cons.mp h
    change (s.map _).sum+ledger n w s=0; rw [ih b,add_zero,List.sum_eq_zero_iff]
    intro v m; obtain ⟨y,hy,rfl⟩:=List.mem_map.mp m
    rw [Int.ediv_eq_zero_of_lt (a y hy).1 (a y hy).2]; simp

private theorem next {n : ℤ} (pos : 0 < n) (l : List (Tag C)) (ok : clean n l) (busy : ¬band n l) :
    ∃ k t, Step n l k t ∧ down n l t := by
  by_contra! none
  have adj {x y : Tag C} {p s} (eq : l=p++x::y::s) : x.2≤y.2 := by
    subst l; by_contra! desc
    let W := fun (_ _ : C) => 1
    have c : ((p.map (fun z => z.2%n))++(x.2%n)::(y.2%n)::s.map (fun z => z.2%n)).Nodup := by
      simpa [clean] using ok
    have ne : x.2%n≠y.2%n := fun e => (List.nodup_cons.mp c.of_append_right).1 (by simp [e])
    have a:=innerEq n W p x y s; have b:=opposite n pos W (fun _ _ => rfl) x y ne desc
    apply none _ _ (.inner p x y s); change ledger n W _<ledger n W _; dsimp only [W] at *; omega
  let _ : Trans (fun a b : Tag C => a.2≤b.2) (fun a b : Tag C => a.2≤b.2)
      (fun a b : Tag C => a.2≤b.2) := ⟨le_trans⟩
  have sorted : l.Pairwise (fun a b => a.2≤b.2) :=
      (List.isChain_iff_forall_rel_of_append_cons_cons.mpr (fun _ _ _ _ h => adj h)).pairwise
  apply busy
  cases l with
  | nil => simp [band]
  | cons x s =>
    cases s using List.reverseRecOn with
    | nil => simp [band]
    | append_singleton s y _ =>
      let X:=shifted x n; let Y:=shifted y (-n); let W:=fun (_ _ : C) => 1
      have c : ((x.2%n)::(s.map (fun z => z.2%n))++[y.2%n]).Nodup := by simpa [clean] using ok
      have ex (z) (h : z∈s++[y]) : x.2%n≠z.2%n := by
        intro e; apply (List.nodup_cons.mp ok).1; exact List.mem_map.mpr ⟨z,h,e.symm⟩
      have ey (z) (h : z∈s++[X]) : Y.2%n≠z.2%n := by
        change (y.2+ -n)%n≠_
        rw [show (y.2 + -n) % n = y.2 % n by simp]; rcases List.mem_append.mp h with m|m
        · have dis := (List.nodup_append.mp (List.nodup_cons.mp c).2).2.2
          exact Ne.symm (dis _ (List.mem_map.mpr ⟨z,m,rfl⟩) _ (by simp))
        · obtain rfl:=List.mem_singleton.mp m; simpa [X,shifted] using Ne.symm (ex y (by simp))
      have mod : y.2%n≠X.2%n := by simpa [X,shifted] using Ne.symm (ex y (by simp))
      have lap : y.2<x.2+n := by
        by_contra! no; have lt : X.2<y.2 := lt_of_le_of_ne no (fun e => mod (congrArg (·%n) e.symm))
        have a:=innerEq n W s y X []; have b:=opposite n pos W (fun _ _ => rfl) y X mod lt
        have r1:=rotate n pos W (fun _ _ => rfl) x _ ex
        have r2:=rotate n pos W (fun _ _ => rfl) Y _ ey; have stop:=none _ _ (Step.seam x y s)
        apply stop; change ledger n W (Y::(s++[X]))<ledger n W (x::(s++[y])); rw [r1,r2]
        have ret : shifted Y n=y := by simp [Y,shifted]
        rw [ret]; simp only [List.append_assoc,List.singleton_append] at *
        change _<ledger n W (s++[y,X]); dsimp only [W] at *; omega
      have ends (a) (h : a∈x::(s++[y])) : x.2≤a.2 ∧ a.2≤y.2 := by
        have u:=List.pairwise_cons.mp sorted
        have fin:=List.pairwise_append.mp u.2
        rcases List.mem_cons.mp h with rfl|m
        · exact ⟨le_rfl,u.1 _ (by simp)⟩
        · refine ⟨u.1 _ m,?_⟩; rcases List.mem_append.mp m with ms|mend
          · exact fin.2.2 _ ms _ (by simp)
          · obtain rfl:=List.mem_singleton.mp mend; rfl
      rw [band,List.pairwise_iff_getElem]; intro i j hi hj ij
      have a:=ends _ (List.getElem_mem hi); have b:=ends _ (List.getElem_mem hj)
      have o:=List.pairwise_iff_getElem.mp sorted i j hi hj ij; omega

private theorem billBound {n : ℤ} (pos : 0 < n) {l p t} (h : Walk (C := C) n l p t) (ok : clean n l)
    (w : C → C → ℕ) (sym : ∀ i j, w i j = w j i) : ledger n w l ≤ charge w p + ledger n w t := by
  induction h with
  | done => simp [charge]
  | more st _ ih =>
    have a:=swing pos st ok; have b:=a.2.1 w sym; have c:=ih a.1
    simp only [charge,List.map_cons,List.sum_cons] at *; omega

/-- **One circular repair realizes every symmetric pair tariff's lower bound simultaneously.**
Assign occurrences lift targets on the integer line for a positive circumference. Distinct
occurrences in the lap have different destination residues. End in increasing target order
within one period. There is one sequence of allowed adjacent exchanges whose charge equals
the initial ledger for every symmetric nonnegative tariff, and no other sequence reaching
such an end has a lower charge. If equally named occurrences have no initial crossings,
the realizing repair never exchanges equal names. All bound comparisons keep the lift fixed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies named words. The simultaneous crossing realization is local. Proved here. -/
theorem repair (n : ℤ) (pos : 0 < n) (l : List (C × ℤ)) (ok : (l.map (fun x => x.2 % n)).Nodup) :
    ∃ p t,Walk n l p t ∧ t.Pairwise (fun a b => 0≤b.2-a.2 ∧ b.2-a.2<n) ∧
      ∀ w : C → C → ℕ,(∀ a b,w a b=w b a) → (p.map (fun k => w k.1 k.2)).sum=ledger n w l ∧
        ∀ q u,Walk n l q u → u.Pairwise (fun a b => 0≤b.2-a.2 ∧ b.2-a.2<n) →
          ledger n w l≤(q.map (fun k => w k.1 k.2)).sum := by
  let W:=fun (_ _ : C) => 1
  have build (s : List (Tag C)) (valid : clean n s) :
      ∃ p t,Walk n s p t ∧ band n t ∧ ∀ w : C → C → ℕ,(∀ a b,w a b=w b a) →
          charge w p=ledger n w s := by
    generalize e : ledger n W s=d; induction d using Nat.strong_induction_on generalizing s with
    | ind d ih =>
      by_cases done:band n s
      · exact ⟨[],s,.done _,done,fun w _ => (quiet w s done).symm⟩
      · obtain ⟨k,t,step,fall⟩:=next pos s valid done; have price:=swing pos step valid
        obtain ⟨p,u,path,stop,attain⟩:=ih (ledger n W t) (e ▸ fall) t price.1 rfl
        refine ⟨k::p,u,.more step path,stop,?_⟩; intro w sym
        change w k.1 k.2+charge w p=_; rw [attain w sym,price.2.2 fall w sym,add_comm]
  obtain ⟨p,t,path,stop,hit⟩:=build l ok
  refine ⟨p,t,path,stop,fun w sym => ⟨hit w sym,fun q u h good => ?_⟩⟩
  change ledger n w l≤charge w q
  have b:=billBound pos h ok w sym; simpa only [quiet w u good,add_zero] using b


private theorem sameWind {I : Type*} [Fintype I] {n : ℤ} (pos : 0 < n) (a b : I → ℤ)
    (res : ∀ i, a i % n = b i % n) (wa : ∀ i j, a i - a j < n) (wb : ∀ i j, b i - b j < n)
    (sum : (∑ i, a i / n) = ∑ i, b i / n) : a = b := by
  have gap (i) : a i / n < b i / n → n ≤ b i - a i := by
    intro e; have h := Int.emod_add_mul_ediv (a i) n; have k := Int.emod_add_mul_ediv (b i) n
    rw [res] at h; nlinarith only [h,k,mul_le_mul_of_nonneg_left (Int.add_one_le_iff.mpr e) pos.le]
  have reverse (j) : b j / n < a j / n → n ≤ a j - b j := by
    intro e; have h := Int.emod_add_mul_ediv (a j) n; have k := Int.emod_add_mul_ediv (b j) n
    rw [res] at h; nlinarith only [h,k,mul_le_mul_of_nonneg_left (Int.add_one_le_iff.mpr e) pos.le]
  have comp : (∀ i, a i / n ≤ b i / n) ∨ (∀ i, b i / n ≤ a i / n) := by
    by_contra! bad; obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := bad
    have u := reverse i hi; have v := gap j hj; have x := wa i j; have y := wb j i; omega
  funext i; have eq : a i / n = b i / n := by
    rcases comp with h|h
    · exact (Finset.sum_eq_sum_iff_of_le (fun j _ => h j)).mp sum i (Finset.mem_univ i)
    · exact ((Finset.sum_eq_sum_iff_of_le (fun j _ => h j)).mp sum.symm i (Finset.mem_univ i)).symm
  have u := Int.emod_add_mul_ediv (a i) n; rw [eq,res] at u
  exact u.symm.trans (Int.emod_add_mul_ediv (b i) n)

/-- **The signed seam quota selects one stable set of lifts for each nonempty letter class.**
Fix a positive circumference. List a letter's distinct target slots in increasing order in
the reference lap. For any integer quota there is a unique assignment of lifts to those slots
which stays within a strip narrower than a lap and whose summed whole turns equal the quota.
The quota may require negative turns or several complete laps.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word positions. The per-letter winding selection is local. Proved here. -/
theorem quota (n : ℤ) (pos : 0 < n) (m : ℕ) (many : 0 < m) (r : Fin m → ℤ)
    (ord : StrictMono r) (inside : ∀ i, 0 ≤ r i ∧ r i < n) (w : ℤ) :
    ∃! a : Fin m → ℤ, (∀ i, a i % n = r i) ∧
      (∀ i j, a i - a j < n) ∧ (∑ i, a i / n) = w := by
  let k := (w % m).toNat; let d := w / m
  let e := fun i : Fin m => if i.val < k then (1 : ℤ) else 0
  let a := fun i => r i + n*(d+e i)
  have mp : 0 < (m : ℤ) := by exact_mod_cast many
  have nz := Int.emod_nonneg w mp.ne'; have lt := Int.emod_lt_of_pos w mp
  have cast : (k : ℤ) = w % m := Int.toNat_of_nonneg nz
  have bound : k ≤ m := by omega
  have count : (∑ i, e i) = (k : ℤ) := by
    dsimp only [e]
    rw [Fin.sum_univ_eq_sum_range (fun j => if j<k then (1:ℤ) else 0),Finset.sum_boole]
    have eq : ((Finset.range m).filter (fun i => i<k)) = Finset.range k := by ext i; simp; omega
    rw [eq,Finset.card_range]
  have residues i : a i % n = r i := by simp [a,Int.emod_eq_of_lt (inside i).1 (inside i).2]
  have spread i j : a i - a j < n := by
    have u := inside i; have v := inside j
    dsimp only [a,e]; split_ifs with x y y <;> ring_nf <;> try omega
    have h : i < j := by change i.val < j.val; omega
    have z := ord h; omega
  have total : (∑ i, a i / n) = w := by
    have val i : a i / n = d+e i := by
      rw [show a i = r i + n*(d+e i) from rfl,Int.add_mul_ediv_left _ _ pos.ne']
      rw [Int.ediv_eq_zero_of_lt (inside i).1 (inside i).2,zero_add]
    simp only [val,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,count,cast,d]; linarith only [Int.emod_add_mul_ediv w m]
  refine ⟨a,⟨residues,spread,total⟩,?_⟩; rintro b ⟨rb,sb,tb⟩
  exact sameWind pos b a (fun i => (rb i).trans (residues i).symm) sb spread (tb.trans total.symm)


private def turns (n : ℤ) (g : C → ℤ) (s : List (C × ℤ)) := (s.map (fun x => g x.1*(x.2/n))).sum
private def flow (g : C → ℤ) (s : List (C × C)) := (s.map (fun k => g k.1-g k.2)).sum
private theorem actual {n : ℤ} (pos : 0 < n) {s p t} (h : Walk (C := C) n s p t) :
    ∃ e : List (C × C), e.Sublist p ∧ ∀ g, turns n g s = turns n g t + flow g e := by
  induction h with
  | done s => exact ⟨[],.slnil,by simp [flow]⟩
  | @more s k m p t edge path ih =>
    obtain ⟨e,sub,ok⟩ := ih; cases edge with
    | inner l x y r => refine ⟨e,.cons _ sub,?_⟩; intro g; specialize ok g; simp [turns] at *; omega
    | seam x y r =>
      refine ⟨(y.1,x.1)::e,.cons_cons _ sub,?_⟩; intro g; specialize ok g
      have hi : (x.2+n)/n=x.2/n+1 := by simpa using Int.add_mul_ediv_left x.2 1 pos.ne'
      have lo : (y.2-n)/n=y.2/n-1 := by
        rw [Int.sub_ediv_of_dvd _ (dvd_refl _),Int.ediv_self pos.ne']
      simp only [turns,flow,List.map_cons,List.map_append,List.sum_cons,List.sum_append,hi,lo] at *
      linarith only [ok]

/-- **Balanced class windings give a repair ending in the reference lap.**
Use distinct target residues on a positive circumference, with the lift fixed for every
occurrence. If the sum of all whole turns is zero, there is a repair ending in increasing
target order within one period, with every final target in $[0,n)$. Its charge equals the
initial ledger for every symmetric nonnegative tariff, and some sublist of its recorded
exchanges has signed letter flow equal to every initial letter-class winding: for every
$g:C\to\mathbb Z$, the sum of $g(a)\cdot(s/n)$ over the occurrences $(a,s)$ equals the sum of
$g(a)-g(b)$ over the exchanges $(a,b)$ of that sublist.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies words. The rooted winding feasibility and traffic law are local. Proved here. -/
theorem home (n : ℤ) (pos : 0 < n) (s : List (C × ℤ)) (ok : (s.map (fun x => x.2 % n)).Nodup) :
    (s.map (fun x => x.2/n)).sum = 0 → ∃ p t, ∃ e : List (C × C), Walk n s p t ∧ e.Sublist p ∧
      t.Pairwise (fun a b => 0 ≤ b.2-a.2 ∧ b.2-a.2 < n) ∧ (∀ x ∈ t, 0 ≤ x.2 ∧ x.2 < n) ∧
      (∀ g : C → ℤ, (s.map (fun x => g x.1*(x.2/n))).sum = (e.map (fun k => g k.1-g k.2)).sum) ∧
      ∀ w : C → C → ℕ, (∀ a b, w a b = w b a) → (p.map (fun k => w k.1 k.2)).sum=ledger n w s := by
  intro zero; obtain ⟨p,t,path,stop,hit⟩ := repair n pos s ok
  obtain ⟨e,sub,flux⟩ := actual pos path
  have z := flux (fun _ => 1); simp [turns,flow,zero] at z
  let a := fun i : Fin t.length => t[i.val].2; let b := fun i => a i % n
  have small : ∀ i j, a i-a j<n := by
    intro i j; rcases lt_trichotomy i j with lt|eq|lt
    · have u := List.pairwise_iff_getElem.mp stop _ _ i.isLt j.isLt lt
      dsimp only [a]; omega
    · subst j; simp [pos]
    · exact (List.pairwise_iff_getElem.mp stop _ _ j.isLt i.isLt lt).2
  have bound i : 0 ≤ b i ∧ b i < n := ⟨Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩
  have eq : a=b := sameWind pos a b (by simp [b]) small
    (fun i j => by have h:=bound i; have v:=bound j; omega) (by
      have l := Fin.sum_univ_fun_getElem t (fun x => x.2/n); change (∑ i,a i/n)=_ at l
      simp only [fun i => Int.ediv_eq_zero_of_lt (bound i).1 (bound i).2,Finset.sum_const_zero]
      exact l.trans z.symm)
  have range' (x) (m : x∈t) : 0 ≤ x.2 ∧ x.2<n := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m; have r := bound ⟨i,hi⟩
    rw [←eq] at r; exact r
  refine ⟨p,t,e,path,sub,stop,range',?_,fun w sym => (hit w sym).1⟩; intro g
  have nil : turns n g t=0 := by
    apply List.sum_eq_zero; intro x h; obtain ⟨v,m,rfl⟩ := List.mem_map.mp h
    rw [Int.ediv_eq_zero_of_lt (range' v m).1 (range' v m).2,mul_zero]
  have v := flux g; rw [nil,zero_add] at v; exact v

/-- **Balanced class windings are exactly the feasible rooted destination requests.**
Use distinct target residues on a positive circumference. A repair ending with every target
in $[0,n)$ exists exactly when the sum of all whole turns $s/n$ over the occurrences $(a,s)$
is zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies words. The rooted winding feasibility is local. Proved here. -/
theorem home_iff (n : ℤ) (pos : 0 < n) (s : List (C × ℤ))
    (ok : (s.map (fun x => x.2 % n)).Nodup) :
    (s.map (fun x => x.2/n)).sum = 0 ↔ ∃ p t, Walk n s p t ∧ ∀ x ∈ t, 0 ≤ x.2 ∧ x.2 < n := by
  constructor
  · intro zero; obtain ⟨p,t,_,path,_,_,range',_⟩ := home n pos s ok zero
    exact ⟨p,t,path,range'⟩
  · rintro ⟨p,t,path,range'⟩; obtain ⟨e,_,flux⟩ := actual pos path
    have z := flux (fun _ => 1)
    have nil : turns n (fun _ => 1) t = 0 := by
      apply List.sum_eq_zero; intro x h; obtain ⟨v,m,rfl⟩ := List.mem_map.mp h
      rw [Int.ediv_eq_zero_of_lt (range' v m).1 (range' v m).2,mul_zero]
    have f : flow (fun _ : C => (1 : ℤ)) e = 0 := by simp [flow]
    rw [nil,f,zero_add] at z; simpa [turns] using z

end RingWordTraffic
