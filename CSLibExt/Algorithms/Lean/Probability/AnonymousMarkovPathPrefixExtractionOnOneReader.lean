/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic

/-! # Prefix-consistent fair extraction with anonymous Markov input -/

@[expose] public section
namespace AnonymousPaths
open Finset Polynomial
private abbrev V := Fin 3
private abbrev Edge := V × V
private abbrev Tab := Edge → ℕ
private def rot (a : V) : V := a+1
private def dist (j a : V) : ℤ := if a ≤ j then 2-j.val+(a.val:ℤ) else (a.val:ℤ)-j.val-1
private theorem limits (j a : V) : 0 ≤ dist j a ∧ dist j a < 3 := by
  fin_cases j <;> fin_cases a <;> decide
private theorem delta (j a : V) : dist j (rot a)-dist j a = 1-(if a=j then 3 else 0) := by
  fin_cases j <;> fin_cases a <;> decide
private def endAt (a : V) (w : List V) := w.getLastD a
/-- **Consecutive visited states give the ordered directed edge trace.**
From a specified initial state on a three-state roster, take the finite sequence of visited
states and record each current and next state in order. The empty trace uses no edges.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite random
choices. The transition trace is local. Defined here. -/
def edges : Fin 3 → List (Fin 3) → List (Fin 3 × Fin 3)
  | _,[] => []
  | a,b::w => (a,b)::edges b w

/-- **A path census counts the directed transitions out of each named state.**
Start in state zero of a three-state homogeneous source. The supplied finite word lists
successive visited states, not including the initial state. Count every adjacent transition,
including loops and the initial transition from zero. All three states may be revisited.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite random
choices. The path census convention is local. Defined here. -/
def census (w : List (Fin 3)) (e : Fin 3 × Fin 3) := (edges 0 w).count e
private def off (e : Edge) := e.2 ≠ rot e.1
private instance (e : Edge) : Decidable (off e) := inferInstanceAs (Decidable (e.2 ≠ rot e.1))
private def others := univ.filter off
private def spill (j : V) (es : List Edge) :=
  ((es.filter (fun e => decide (off e))).map (fun e => dist j e.2-dist j e.1-1)).sum
private theorem telescope (a j : V) (w : List V) :
    dist j (endAt a w) - dist j a = (w.length:ℤ) - 3*((edges a w).count (j,rot j):ℤ) +
      spill j (edges a w) := by
  induction w generalizing a with
  | nil => simp [endAt,edges,spill]
  | cons b w ih =>
    have tail:=ih b; have endEq : endAt a (b::w)=endAt b w := by cases w <;> rfl
    have push (e : Edge) (es) :
        spill j (e::es)=(if off e then dist j e.2-dist j e.1-1 else 0)+spill j es := by
      by_cases h:off e <;> simp [spill,h]
    rw [endEq]; simp only [edges,List.count_cons,List.length_cons,Nat.cast_add,Nat.cast_one,push]
    by_cases hb : b=rot a
    · subst b; have h:=delta j a; by_cases aj:a=j <;> simp [off,aj,beq_iff_eq] at * <;> omega
    · have ne : (j,rot j) ≠ (a,b) := by rintro eq; cases eq; exact hb rfl
      simp [off,hb,beq_iff_eq,Ne.symm ne]; omega
private theorem recover {u v : List V} (len : u.length = v.length)
    (eq : ∀ e ∈ others, census u e = census v e) : census u = census v := by
  have perm : ((edges 0 u).filter (fun e => decide (off e))).Perm
      ((edges 0 v).filter (fun e => decide (off e))) := by
    apply List.perm_iff_count.mpr; intro e; by_cases h:off e
    · have hit : (fun a => decide (off a)) e=true := decide_eq_true h
      rw [List.count_filter (p:=fun x => decide (off x)) (a:=e) hit,
        List.count_filter (p:=fun x => decide (off x)) (a:=e) hit]
      exact eq e (by simp [others,h])
    · have no (w : List V) : e ∉ (edges 0 w).filter (fun a => decide (off a)) := by simp [h]
      rw [List.count_eq_zero.mpr (no u),List.count_eq_zero.mpr (no v)]
  funext e; by_cases mem:e∈others; · exact eq e mem
  have h : e.2=rot e.1 := by simpa [others,off] using mem
  obtain ⟨a,b⟩:=e; simp only at h; subst b
  have tu:=telescope 0 a u; have tv:=telescope 0 a v
  have same : spill a (edges 0 u)=spill a (edges 0 v) := (perm.map _).sum_eq
  rw [len,same] at tu; have x:=limits a (endAt 0 u); have y:=limits a (endAt 0 v)
  unfold census; omega
private def names : List Edge := [(0,0),(0,2),(1,0),(1,1),(2,1),(2,2)]
private theorem listed : names.toFinset=others := by decide
private theorem lengthEdges (a : V) (w : List V) : (edges a w).length=w.length := by
  induction w generalizing a with | nil => rfl | cons b w ih => simp [edges,ih]
private def code (n : ℕ) (c : Tab) := Nat.ofDigits (n+2) (names.map c)
private theorem keys {u v : List V} {n : ℕ} (a : u.length = n) (b : v.length = n)
    (same : code n (census u) = code n (census v)) : census u = census v := by
  have bound (w : List V) (h : w.length=n) (e : Edge) : census w e < n+2 := by
    have v:=List.count_le_length (a:=e) (l:=edges 0 w)
    rw [lengthEdges,h] at v; unfold census; omega
  have eq:=Nat.ofDigits_inj_of_len_eq (by omega : 1 < n+2) (by simp :
    (names.map (census u)).length=(names.map (census v)).length)
    (fun l h => by obtain ⟨e,_,rfl⟩:=List.mem_map.mp h; exact bound u a e)
    (fun l h => by obtain ⟨e,_,rfl⟩:=List.mem_map.mp h; exact bound v b e) same
  apply recover (a.trans b.symm); intro e mem
  exact List.map_inj_left.mp eq e (List.mem_toFinset.mp (listed ▸ mem))
private def charge (n : ℕ) (e : Edge) : ℕ := (n+2)^(names.idxOf e)
private theorem digits (n : ℕ) (c : Tab) : code n c=∑ e ∈ others,c e*charge n e := by
  let w:=names
  have aux (v : List Edge) (nd:v.Nodup) : Nat.ofDigits (n+2) (v.map c)=
      ∑ e ∈ v.toFinset, c e*(n+2)^v.idxOf e := by
    induction v with
    | nil => simp
    | cons x v ih =>
      obtain ⟨fresh,nd⟩:=List.nodup_cons.mp nd
      rw [List.map_cons,Nat.ofDigits_cons,ih nd,List.toFinset_cons,
        sum_insert (by simpa using fresh)]
      simp only [List.idxOf_cons_self,pow_zero,mul_one,Finset.mul_sum]; congr 1; apply sum_congr rfl
      intro j mem; have ne : x≠j := fun eq => fresh (eq.symm ▸ List.mem_toFinset.mp mem)
      rw [List.idxOf_cons_ne _ ne,pow_succ]; ring
  simpa only [w,listed,code,charge] using aux w (by decide)
private abbrev P := Polynomial ℚ
private noncomputable def entry (n : ℕ) (e : Edge) : P := if off e then X^charge n e else
  1-∑ b : V, if off (e.1,b) then X^charge n (e.1,b) else 0
private noncomputable def rest (n : ℕ) (c : Tab) : P := ∏ a : V, (entry n (a,rot a))^(c (a,rot a))
private theorem leading (n : ℕ) (c : Tab) : (rest n c).eval 0=1 := by
  have pos (e : Edge) : 0 < charge n e := by unfold charge; positivity
  have aux (a b : V) : (if off (a,b) then (X^charge n (a,b):P) else 0).eval 0=0 := by
    split_ifs <;> simp [(pos _).ne']
  simp [rest,entry,show ∀ a, ¬off (a,rot a) by intro a; exact not_ne_iff.mpr rfl,
    eval_prod,eval_pow,eval_finsetSum,aux]
private theorem law (n : ℕ) (x : ℚ) (hx : 0 < x) (small : x < 1 / 4) :
    (∀ e,0 < (entry n e).eval x) ∧ (∀ a, ∑ b : V,(entry n (a,b)).eval x=1) := by
  have small1 : x ≤ 1 := by linarith
  have minor e : 0 < (X^charge n e : P).eval x ∧ (X^charge n e : P).eval x ≤ x := by
    have pos : 0 < charge n e := by unfold charge; positivity
    simp only [eval_pow,eval_X]
    exact ⟨pow_pos hx _,by simpa using pow_le_pow_of_le_one hx.le small1 pos⟩
  constructor
  · intro e; unfold entry; split_ifs with h; · exact (minor _).1
    simp only [eval_sub,eval_one,eval_finsetSum]; have bound : ∀ b : V,
        (if off (e.1,b) then (X^charge n (e.1,b) : P) else 0).eval x ≤ x := by
      intro b; split_ifs; · exact (minor _).2
      simp [hx.le]
    have sum:=sum_le_sum (s:=univ) (fun b _ => bound b); simp at sum; linarith
  · intro a; have start (b : V) : (entry n (a,b)).eval x =
        (if off (a,b) then (X^charge n (a,b) : P).eval x else 0)+
        (if b=rot a then 1-∑ j : V,
          (if off (a,j) then (X^charge n (a,j):P) else 0).eval x else 0) := by
      by_cases h:b=rot a <;> simp [entry,off,h,eval_finsetSum]
    have ev (j : V) : (if off (a,j) then (X^charge n (a,j):P) else 0).eval x =
        (if off (a,j) then (X^charge n (a,j):P).eval x else 0) := by split_ifs <;> simp
    simp only [start,ev,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]; ring
private theorem weight (n : ℕ) (c : Tab) :
    (∏ e : Edge, (entry n e)^c e) = X^(code n c)*rest n c := by
  classical
  have both e : (entry n e)^c e = (if off e then X^(c e*charge n e) else 1)*
      (if off e then 1 else (entry n e)^c e) := by
    by_cases h:off e <;> simp [entry,h,←pow_mul,mul_comm]
  rw [prod_congr rfl (fun e _ => both e),prod_mul_distrib]; congr 1
  · rw [digits,←prod_filter]; exact prod_pow_eq_pow_sum ..
  · simp only [Fintype.prod_prod_type]; apply prod_congr rfl; intro a _
    rw [prod_eq_single (rot a) (by intro b _ ne; simp [off,ne]) (by simp)]; simp [off]

/-- **Fairness under all positive row laws balances each individual transition census.**
At one fixed horizon take a finite list-set of distinct three-state paths starting in zero,
and assign each a signed integer score. If its expected score is zero under every positive
homogeneous transition table with row sums one, the signed total is zero separately in each
observed census. In particular scores of positive one, negative one and zero test equal bit
masses for a possibly unresolved reader; no frequencies or endpoint are supplied to it.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies probability laws.
The census separation on a stochastic simplex is local. Proved here. -/
theorem separates (n : ℕ) (paths : Finset (List (Fin 3))) (duration : ∀ w ∈ paths, w.length = n)
    (s : List (Fin 3) → ℤ) (fair : ∀ K : Fin 3 × Fin 3 → ℚ, (∀ e,0 < K e) →
      (∀ a,∑ b : Fin 3,K (a,b)=1) → ∑ w ∈ paths,(s w:ℚ)*∏ e,K e^(census w e)=0) :
    ∀ t∈paths.image census, ∑ w ∈ paths.filter (fun w => census w=t),s w=0 := by
  classical
  let T:=paths.image census; let score:=fun t : Tab => ∑ w ∈ paths.filter (fun w => census w=t),s w
  let total:P:=∑ t ∈ T, C (score t:ℚ)*(X^(code n t)*rest n t)
  have poly : total=0 := by
    apply eq_of_infinite_eval_eq; apply (Set.Ioo_infinite (by norm_num : (0:ℚ) < 1/4)).mono
    intro x hx; obtain ⟨pos,row⟩:=law n x hx.1 hx.2
    have zero:=fair (fun e => (entry n e).eval x) pos row
    simp only [total,eval_finsetSum,eval_mul,eval_C,←weight,eval_prod,eval_pow,eval_zero]
    rw [←zero,←sum_fiberwise_of_maps_to (fun w hw => mem_image_of_mem census hw)
      (g:=census) (t:=T) (f:=fun w => (s w:ℚ)*∏ e,(entry n e).eval x^(census w e))]
    apply sum_congr rfl; intro t _; simp only [score,Int.cast_sum,sum_mul]; apply sum_congr rfl
    intro w mem; rw [(mem_filter.mp mem).2]
  intro t hit; change score t=0; by_contra bad
  let F:=T.filter (fun u => score u≠0); obtain ⟨j,jm,best⟩:=exists_min_image F (code n)
    (show F.Nonempty from ⟨t,mem_filter.mpr ⟨hit,bad⟩⟩)
  have coeff (u : Tab) (hu:u∈T) : (C (score u:ℚ)*(X^(code n u)*rest n u)).coeff (code n j)=
      if u=j then (score j:ℚ) else 0 := by
    rw [coeff_C_mul]; by_cases eq:u=j
    · subst u; have h:=coeff_X_pow_mul (rest n j) (code n j) 0
      rw [zero_add,coeff_zero_eq_eval_zero,leading] at h; simp [h]
    · rw [ite_eq_right eq]; by_cases sz:score u=0; · simp [sz]
      have lt : code n j < code n u := by
        apply lt_of_le_of_ne (best u (mem_filter.mpr ⟨hu,sz⟩)); intro same
        obtain ⟨a,ha,rfl⟩:=mem_image.mp (mem_filter.mp jm).1; obtain ⟨b,hb,rfl⟩:=mem_image.mp hu
        exact eq (keys (duration a ha) (duration b hb) same).symm
      rw [(X_pow_dvd_iff.mp (dvd_mul_right _ _) _ lt),mul_zero]
  have h:=congrArg (fun p : P => p.coeff (code n j)) poly
  change total.coeff (code n j)=0 at h
  simp only [total,finsetSum_coeff] at h; rw [sum_congr rfl coeff] at h
  simp only [sum_ite_eq', (mem_filter.mp jm).1,↓reduceIte] at h
  exact (mem_filter.mp jm).2 (by exact_mod_cast h)


private abbrev W := List V
private def rename : V ≃ V := Equiv.swap 1 2
private def tw (w : W) := w.map rename
private theorem twice (w : W) : tw (tw w)=w := by simp [tw,rename,List.map_map,Function.comp_def]
private theorem edgesEnd (a : V) (w : W) (b : V) : edges a (w++[b])=edges a w++[(endAt a w,b)] := by
  induction w generalizing a with
  | nil => rfl
  | cons c w ih => simp only [List.cons_append,edges,ih]; congr 3; cases w <;> rfl
private theorem relabel (a : V) (w : W) : edges (rename a) (tw w) =
    (edges a w).map (fun e => (rename e.1,rename e.2)) := by
  induction w generalizing a with | nil => rfl | cons b w ih => simp [tw,edges,←ih,tw]
private theorem mates {u v : W} (eq : census u = census v) : census (tw u) = census (tw v) := by
  have same := List.perm_iff_count.mpr (fun e => congrFun eq e)
  have perm := same.map (fun (e : Edge) => (rename e.1,rename e.2))
  rw [←relabel,←relabel,show rename 0=0 by decide] at perm
  exact funext (List.perm_iff_count.mp perm)
private theorem fixed {u v : W} (eq : census u = census v) (fix : tw u = u) : u = v := by
  have mu (x : V) (h : x∈u) : x=0 := by
    have h':=List.map_inj_left.mp (show u.map rename=u.map id by simpa [tw] using fix) x h
    fin_cases x <;> first | rfl | contradiction
  have snds (a : V) (w : W) : (edges a w).map Prod.snd=w := by
    induction w generalizing a with | nil => rfl | cons b w ih => simp [edges,ih]
  have perm := (List.perm_iff_count.mpr (fun e => congrFun eq e)).map Prod.snd
  rw [snds,snds] at perm
  apply (List.eq_replicate_of_mem mu).trans; rw [perm.length_eq]
  exact (List.eq_replicate_of_mem (fun x m => mu x (perm.mem_iff.mpr m))).symm
private def wordMap : W × V ↪ W := ⟨fun p => p.1++[p.2],by
  rintro ⟨a,i⟩ ⟨b,j⟩ eq; have h:=congrArg List.reverse eq
  have both : i=j ∧ a=b := by simpa using h
  exact Prod.ext both.2 both.1⟩

/-- **The possible observed paths at each clock consist of all state words of that duration.**
Starting from the empty word, extend each trace by any of the three possible next states.
The separately known initial zero is not counted in the duration.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies successive finite
draws. The path level is local. Defined here. -/
def level : ℕ → Finset (List (Fin 3))
  | 0 => {[]}
  | n+1 => ((level n) ×ˢ univ).image (fun p => p.1++[p.2])
private theorem inLevel (w : W) (n : ℕ) : w∈level n ↔ w.length=n := by
  induction n generalizing w with
  | zero => simp [level]
  | succ n ih =>
    simp only [level,mem_image,mem_product,mem_univ,and_true,Prod.exists,ih]
    constructor
    · rintro ⟨s,x,l,rfl⟩; simp [l]
    · intro h; cases w using List.reverseRecOn with
      | nil => simp at h
      | append_singleton w x _ => exact ⟨w,x,by simpa using h,rfl⟩
private def prob (K : Edge → ℚ) (w : W) := ∏ e, K e^census w e
private theorem extendProb (K : Edge → ℚ) (w : W) (b : V) :
    prob K (w++[b])=prob K w*K (endAt 0 w,b) := by
  simp only [prob,census,edgesEnd,List.count_append,pow_add,prod_mul_distrib]; congr 1
  rw [prod_eq_single (endAt 0 w,b) (by intro e _ ne; simp [Ne.symm ne]) (by simp)]; simp
private def Fair (n : ℕ) (s : W → ℤ) := ∀ K : Edge → ℚ, (∀ e,0 < K e) →
  (∀ a,∑ b : V,K (a,b)=1) → ∑ w ∈ level n,(s w:ℚ)*prob K w=0
private def inherit (s : W → ℤ) (w : W) := s w.dropLast
private theorem carries (n : ℕ) {s : W → ℤ} (fair : Fair n s) : Fair (n+1) (inherit s) := by
  intro K pos row; change ∑ w ∈ ((level n) ×ˢ univ).image wordMap,_=0
  rw [←Finset.map_eq_image wordMap,sum_map,sum_product]
  refine (sum_congr rfl ?_).trans (fair K pos row)
  intro w _; change (∑ b : V, (s (w++[b]).dropLast:ℚ)*prob K (w++[b]))=_
  simp only [List.dropLast_concat,extendProb,←mul_assoc,←mul_sum,row,mul_one]
private def orbit (w : W) : Finset W := {w,tw w}
private theorem inOrb (w x : W) : tw x∈orbit w ↔ x∈orbit w := by
  simp only [orbit,mem_insert,mem_singleton]; constructor
  · rintro (h|h); · right; exact (twice x).symm.trans (congrArg tw h)
    left; simpa [twice] using congrArg tw h
  · rintro (rfl|rfl); · exact Or.inr rfl
    exact Or.inl (twice _)
private theorem sameMass (K : Edge → ℚ) (u v : W) (eq : census u = census v) :
    ∑ w ∈ orbit u,prob K w=∑ w ∈ orbit v,prob K w := by
  by_cases same:u=v; · rw [same]
  have one : u≠tw u := fun h => same (fixed eq h.symm)
  have two : v≠tw v := fun h => same (fixed eq.symm h.symm).symm
  simp [orbit,one,two,prob,eq,mates eq]
private def Good (n : ℕ) (s : W → ℤ) :=
  Fair n s ∧ (∀ w,s (tw w)=s w) ∧ ∀ w, s w ∈ ({-1,0,1} : Finset ℤ)
private def separated (n : ℕ) (s : W → ℤ) := ∀ u∈level n,∀ v∈level n,
  census u=census v → s u=0 → s v=0 → v∈orbit u
private theorem finish (n : ℕ) (s : W → ℤ) (g : Good n s) :
    ∃ t : W → ℤ,Good n t ∧ separated n t ∧ ∀ w,s w≠0 → t w=s w := by
  classical
  generalize eq:((level n).filter (fun w => s w=0)).card=k
  induction k using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    by_cases done:separated n s; · exact ⟨s,g,done,fun _ _ => rfl⟩
    unfold separated at done; push Not at done
    obtain ⟨u,un,v,vn,same,uz,vz,other⟩:=done
    let edit:=fun w => if w∈orbit u then (1:ℤ) else if w∈orbit v then -1 else 0
    let t:=fun w => s w+edit w
    have zero {w x} (m : w∈orbit x) (z : s x=0) : s w=0 := by
      rcases (show w=x ∨ w=tw x by simpa [orbit] using m) with rfl|rfl; · exact z
      exact (g.2.1 _).trans z
    have keep w (non : s w≠0) : t w=s w := by
      simp [t,edit,show w∉orbit u from fun m => non (zero m uz),
        show w∉orbit v from fun m => non (zero m vz)]
    have subset {w} (wn : w∈level n) : orbit w ⊆ level n := by
      intro x m; rcases (show x=w ∨ x=tw w by simpa [orbit] using m) with rfl|rfl; · exact wn
      simpa [inLevel,tw] using wn
    have disj {w} (a : w∈orbit u) (b : w∈orbit v) : False := by
      rcases (show w=v ∨ w=tw v by simpa [orbit] using b) with rfl|rfl; · exact other a
      exact other ((inOrb ..).mp a)
    have valid : Good n t := by
      refine ⟨?_,fun w => by simp [t,edit,inOrb,g.2.1],?_⟩
      · intro K pos row; simp only [t,Int.cast_add,add_mul,sum_add_distrib,g.1 K pos row,zero_add]
        have form w : (edit w:ℚ)*prob K w = (if w∈orbit u then prob K w else 0)-
            (if w∈orbit v then prob K w else 0) := by
          by_cases a:w∈orbit u <;> by_cases b:w∈orbit v <;> simp_all [edit]
        rw [sum_congr rfl (fun w _ => form w),sum_sub_distrib,←sum_filter,←sum_filter,
          filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr (subset un),
          inter_eq_right.mpr (subset vn),sameMass K u v same,sub_self]
      · intro w; by_cases a:w∈orbit u; · simp [t,edit,a,zero a uz]
        by_cases b:w∈orbit v; · simp [t,edit,a,b,zero b vz]
        simpa [t,edit,a,b] using g.2.2 w
    have sub : ((level n).filter (fun w => t w=0)) ⊂ (level n).filter (fun w => s w=0) := by
      apply ssubset_iff_of_subset (fun w m => mem_filter.mpr ⟨(mem_filter.mp m).1,by
        by_contra nz; exact nz ((keep w nz).symm.trans (mem_filter.mp m).2)⟩) |>.mpr
      refine ⟨u,mem_filter.mpr ⟨un,uz⟩,?_⟩; simp [t,edit,uz,orbit]
    obtain ⟨r,rg,rs,preserve⟩:=ih _ (eq ▸ card_lt_card sub) t valid rfl
    exact ⟨r,rg,rs,fun w nz => (preserve w ((keep w nz) ▸ nz)).trans (keep w nz)⟩

/-- **One anonymous stopping reader exhausts fair orbit pairs simultaneously at every clock.**
The three-state source starts at zero; the other two names may be interchanged throughout
an input without affecting the output. One reader uses zero for undecided and either sign
for a released bit. Releases persist under every one-symbol extension. At each horizon its
two signed masses agree for every positive homogeneous stochastic table. In any named
transition census all still-undecided paths lie in at most one anonymous orbit: two
unrelated paths of that census never both remain available for pairing.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite random draws.
The simultaneous anonymous reader is local. Proved here. -/
theorem reader : ∃ f : List (Fin 3) → ℤ,
    (∀ w,f w ∈ ({-1,0,1} : Finset ℤ)) ∧ (∀ w,f (w.map (Equiv.swap 1 2))=f w) ∧
    (∀ w b,f w≠0 → f (w++[b])=f w) ∧ (∀ n,∀ K : Fin 3 × Fin 3 → ℚ, (∀ e,0 < K e) →
    (∀ a, ∑ b : Fin 3,K (a,b)=1) → ∑ w ∈ level n,(f w:ℚ)*∏ e,K e^(census w e)=0) ∧
    ∀ n,∀ u∈level n,∀ v∈level n,census u=census v → f u=0 → f v=0 →
      v=u ∨ v=u.map (Equiv.swap 1 2) := by
  classical
  have start : Good 0 (fun _ => 0) := ⟨fun K _ _ => by simp,fun _ => rfl,by simp⟩
  have next n (s : W → ℤ) (g : Good n s) : Good (n+1) (inherit s) := by
    refine ⟨carries n g.1,?_,fun w => g.2.2 _⟩
    intro w; cases w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w x _ => simpa [inherit,tw] using g.2.1 w
  let T n:={s : W → ℤ // Good n s ∧ separated n s}
  let S : (n : ℕ) → T n := Nat.rec (motive:=T)
    ⟨(finish 0 _ start).choose,(finish 0 _ start).choose_spec.1,(finish 0 _ start).choose_spec.2.1⟩
    (fun n p => let h:=finish (n+1) _ (next n p.val p.property.1)
                ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1⟩)
  let f:=fun w : W => (S w.length).val w
  have atN {n} {w : W} (wn : w∈level n) : f w=(S n).val w := by
    have len:= (inLevel w n).mp wn; subst n; rfl
  refine ⟨f,fun w => (S _).property.1.2.2 w,fun w => ?_,?_,?_,?_⟩
  · change (S (tw w).length).val (tw w)=(S w.length).val w
    rw [show (tw w).length=w.length by simp [tw]]; exact (S _).property.1.2.1 w
  · intro w b nz
    let h:=finish (w.length+1) _ (next w.length (S w.length).val (S w.length).property.1)
    have non : inherit (S w.length).val (w++[b])≠0 := by simpa [inherit] using nz
    have p:=h.choose_spec.2.2 _ non
    rw [atN (n:=w.length+1) ((inLevel ..).mpr (by simp))]; exact p.trans (by simp [inherit,f])
  · intro n K pos row
    exact (sum_congr rfl (fun w m => by rw [atN m]; rfl)).trans ((S n).property.1.1 K pos row)
  · intro n u un v vn same uz vz; rw [atN un] at uz; rw [atN vn] at vz
    simpa [orbit,tw,rename] using (S n).property.2 u un v vn same uz vz


/-- **All anonymous orbits meeting a named census contribute equally many paths to it.**
Take two distinct three-state words from the same transition census, starting in zero. Neither
is its own image under the swap of the other state names. Their two renamed images have the
same census, which is either the original one for both or a different one for both. Thus a
named census has one or two realizations of each pattern it contains, with no mixed sizes.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies state-labelled
draws. The uniform orbit size is local. Proved here. -/
theorem twinsInType {u v : List (Fin 3)} (same : census u = census v) (different : u ≠ v) :
    let flip:=fun w : List (Fin 3) => w.map (Equiv.swap 1 2)
    flip u ≠ u ∧ flip v ≠ v ∧ census (flip u) = census (flip v) :=
  ⟨fun fix => different (fixed same fix),fun fix => different (fixed same.symm fix).symm,mates same⟩

end AnonymousPaths
