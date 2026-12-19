/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Neighboring search menus with anonymous optimal guesses -/

@[expose] public section
namespace SearchRatio

private noncomputable def value (r : ℝ) (s : Bool) := if s then r else 1/r

/-- **The three-name readout is the mass of a best anonymous first guess.**
Use the central name as unit mass. Its two neighbors have relative masses
$A$ or $1/A$ and $B$ or $1/B$, respectively, as selected by the two flags;
true selects the larger ratio when $A,B>1$. Only the maximum conditional
mass in this three-name menu is read, not the maximizing name.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies named input queries.
The anonymous conditional menu is local. Defined here. -/
noncomputable def menu (A B : ℝ) (s : Bool × Bool) :=
  let a:=if s.1 then A else 1/A; let b:=if s.2 then B else 1/B
  max 1 (max a b)/(a+1+b)

private def exchange {I : Type*} (s t a b : I) := (s=a ∧ t=b) ∨ (s=b ∧ t=a)
private def peaks (s t : Bool × Bool) := exchange s t (true,true) (false,false)
private def slopes (s t : Bool × Bool) := exchange s t (true,false) (false,true)
private def leftOnly (s t : Bool × Bool) := exchange s t (true,true) (false,true)
private def rightOnly (s t : Bool × Bool) := exchange s t (true,true) (true,false)

private theorem codes (A B : ℝ) (b : 1 < B) (ba : B ≤ A) :
    menu A B (true,true)=A/(A+B+1) ∧ menu A B (true,false)=A*B/(A*B+B+1) ∧
    menu A B (false,true)=A*B/(A*B+A+1) ∧ menu A B (false,false)=A*B/(A*B+A+B) := by
  have a:=b.trans_le ba; have ap : 0<A := by linarith
  have bp : 0<B := by linarith
  have ia : 1/A<1 := (div_lt_one ap).mpr a; have ib : 1/B<1 := (div_lt_one bp).mpr b
  have ord : 1/A≤1/B := one_div_le_one_div_of_le bp ba
  simp only [menu,ite_true,Bool.false_eq_true,ite_false,max_eq_left ba,max_eq_right a.le,
    max_eq_left (le_trans ib.le a.le),max_eq_right (le_trans ia.le b.le),max_eq_right b.le,
    max_eq_right ord,max_eq_left ib.le]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

/-- **Only three ratio relations permit different signs to give the same triple reading.**
Order the two known neighboring mass ratios as $A≥B>1$, larger ratio on
the left. Two different pairs of up/down flags relative to the central mass
fit precisely in the following cases. Equal ratios allow exchanging the two
mixed flags. At $A=B^2$ both flags may reverse together between two ups and
two downs. At $A=B^2+B-1$ the left flag alone may reverse when the right
neighbor is above the center. Interchanging left and right covers the other
ordering. Each listed alternative is sufficient, not just necessary.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite search
inputs. The three ambiguity mechanisms are local. Proved here. -/
theorem exceptions (A B : ℝ) (b : 1 < B) (ba : B ≤ A) (s t : Bool × Bool) :
    menu A B s=menu A B t ↔ s=t ∨
      (A=B ∧ ((s=(true,false) ∧ t=(false,true)) ∨ (s=(false,true) ∧ t=(true,false)))) ∨
      (A=B^2 ∧ ((s=(true,true) ∧ t=(false,false)) ∨ (s=(false,false) ∧ t=(true,true)))) ∨
      (A=B^2+B-1 ∧ ((s=(true,true) ∧ t=(false,true)) ∨ (s=(false,true) ∧ t=(true,true)))) := by
  have ap : 0<A := by linarith
  have bp : 0<B := by linarith
  obtain ⟨hh,hl,lh,ll⟩:=codes A B b ba
  let H:=A/(A+B+1); let L:=A*B/(A*B+B+1); let R:=A*B/(A*B+A+1); let D:=A*B/(A*B+A+B)
  have a : 1<A := b.trans_le ba
  have hr : H=R ↔ A=B^2+B-1 := by
    dsimp [H,R]; rw [div_eq_div_iff (by positivity) (by positivity)]; constructor
    · intro h; have z : A*(A-(B^2+B-1))=0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left ap.ne')
    · rintro rfl; ring
  have hd : H=D ↔ A=B^2 := by
    dsimp [H,D]; rw [div_eq_div_iff (by positivity) (by positivity)]
    constructor
    · intro h; have z : A*(A-B^2)=0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left ap.ne')
    · rintro rfl; ring
  have lr : L=R ↔ A=B := by dsimp [L,R]; field_simp; constructor <;> intro h <;> linarith
  have dl : D<L := by
    dsimp [D,L]; apply div_lt_div_of_pos_left (mul_pos ap bp) (by positivity); linarith
  have dr : D<R := by
    dsimp [D,R]; apply div_lt_div_of_pos_left (mul_pos ap bp) (by positivity); linarith
  have hl' : H<L := by
    dsimp [H,L]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_pos ap (sub_pos.mpr b),mul_pos (mul_pos ap bp) (sub_pos.mpr b)]
  change menu A B (true,true)=H at hh; change menu A B (true,false)=L at hl
  change menu A B (false,true)=R at lh; change menu A B (false,false)=D at ll
  have nh:=hl'.ne; have nl:=dl.ne; have nr:=dr.ne
  have fliphr : R=H ↔ A=B^2+B-1 := eq_comm.trans hr
  have fliphd : D=H ↔ A=B^2 := eq_comm.trans hd
  have fliplr : R=L ↔ A=B := eq_comm.trans lr
  obtain ⟨u,v⟩:=s; obtain ⟨x,y⟩:=t
  cases u <;> cases v <;> cases x <;> cases y <;>
    simp [hh,hl,lh,ll,nh,Ne.symm nh,nl,Ne.symm nl,nr,Ne.symm nr,hr,hd,lr,fliphr,fliphd,fliplr]

private theorem sym (A B : ℝ) (s : Bool × Bool) : menu A B s=menu B A s.swap := by
  dsimp [menu]; rw [max_comm (if s.1 then A else 1/A)]; ring_nf

private theorem uniqueAlt (A B : ℝ) (ap : 1 < A) (bp : 1 < B) (s t r : Bool × Bool)
    (st : s ≠ t) (sr : s ≠ r)
    (h : menu A B s = menu A B t) (k : menu A B s = menu A B r) : t=r := by
  have ordered (a b : ℝ) (one : 1<b) (order : b ≤ a) (s t r : Bool × Bool)
      (ne : s≠t) (ne' : s≠r) (x : menu a b s=menu a b t) (y : menu a b s=menu a b r) : t=r := by
    have xb:=((exceptions a b one order s t).mp x).resolve_left ne
    have yb:=((exceptions a b one order s r).mp y).resolve_left ne'
    have big : b<b^2 := by nlinarith [mul_pos (sub_pos.mpr one) (by linarith : 0<b)]
    have bigger : b^2<b^2+b-1 := by linarith
    rcases xb with h|h|h <;> rcases yb with k|k|k <;> grind
  rcases le_total B A with ba|ab
  · exact ordered A B bp ba s t r st sr h k
  · have eq : t.swap=r.swap := ordered B A ap ab s.swap t.swap r.swap (by simpa) (by simpa)
        (by simpa only [←sym A B] using h) (by simpa only [←sym A B] using k)
    exact Prod.swap_injective eq

private def flip (s : Bool × Bool) (x y : Bool) := (xor s.1 x,xor s.2 y)

private theorem blocks (s : Bool × Bool) (F : Bool × Bool → ℝ)
    (thin : ∀ t r, t ≠ s → r ≠ s → F t = F s → F r = F s → t = r) (x y : Bool) :
    let eq:=fun u v => F (flip s u v)=F s
    eq x y ↔ (x=true → eq true false ∨ eq true true) ∧
      (y=true → eq false true ∨ eq true true) ∧ (eq true true → x=y) := by
  intro eq; have ne (x y : Bool) (h : x=true ∨ y=true) : flip s x y≠s := by
    obtain ⟨a,b⟩:=s; cases a <;> cases b <;> cases x <;> cases y <;> simp_all [flip]
  have one (u v w z : Bool) (a : u=true ∨ v=true) (b : w=true ∨ z=true)
      (e : eq u v) (f : eq w z) : (u,v)=(w,z) := by
    have d:=thin _ _ (ne _ _ a) (ne _ _ b) e f
    obtain ⟨j,k⟩:=s; cases j <;> cases k <;> simpa [flip] using d
  have id' : eq false false := by simp [eq,flip]
  cases x <;> cases y <;> simp_all <;> grind

/-- **All surviving path orientations are simultaneous switches with pins and neighbor links.**
A path has $n$ adjacent triples and $n+1$ edges. The pair readings fix each
edge's larger-to-smaller ratio, assumed strictly above one. Start from any
fitting reference signs along the forward path, true when mass increases.
At a triple a left or right edge can be changed only if either that single
flip or a double flip preserves its readout. When a double flip preserves
the reading, the two change flags must agree. These pins and links are both
necessary and sufficient for an entire flip pattern to preserve every
triple; hence unpinned connected components can be switched independently.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite search
inputs. The directory-wide orientation constraints are local. Proved here. -/
theorem switches (n : ℕ) (r : ℕ → ℝ) (large : ∀ i, 1 < r i) (s t : ℕ → Bool) :
    let ok:=fun i x y => menu (r i) (r (i+1)) (xor (!s i) x,xor (s (i+1)) y)=
      menu (r i) (r (i+1)) (!s i,s (i+1))
    (∀ i < n,ok i (t i) (t (i+1))) ↔ ∀ i < n,
      (t i=true → ok i true false ∨ ok i true true) ∧
      (t (i+1)=true → ok i false true ∨ ok i true true) ∧ (ok i true true → t i=t (i+1)) := by
  intro ok
  have e i := blocks (!s i,s (i+1)) (menu (r i) (r (i+1)))
    (fun x y hx hy a b => uniqueAlt _ _ (large i) (large _) _ x y hx.symm hy.symm a.symm b.symm)
    (t i) (t (i+1))
  constructor <;> intro h i hn <;> first | exact (e i).mp (h i hn) | exact (e i).mpr (h i hn)

private noncomputable def weight (r : ℕ → ℝ) (s : ℕ → Bool) : ℕ → ℝ
  | 0 => 1
  | k+1 => weight r s k*value (r k) (s k)

/-- **Every choice of edge orientations is realized by one normalized positive path prior.**
Supply a ratio strictly above one and an orientation for every path edge.
On the first $n+1$ sites there is a positive prior of total one with those
oriented successive ratios. Its conditional largest mass on each edge is
$r/(1+r)$ independently of orientation. Thus the pins and links for the
three-name readings govern actual possible priors, not only sign vectors.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite input
distributions. The path-prior realization is local. Proved here. -/
theorem realizes (n : ℕ) (r : ℕ → ℝ) (large : ∀ i, 1 < r i) (s : ℕ → Bool) :
    ∃ p : ℕ → ℝ,(∀ i,0<p i) ∧ (∑ i ∈ Finset.range (n+1),p i)=1 ∧
      ∀ i,p (i+1)/p i=(if s i then r i else 1/r i) ∧
        max (p i) (p (i+1))/(p i+p (i+1))=r i/(1+r i) := by
  let w:=weight r s; let Z:=∑ i ∈ Finset.range (n+1),w i
  have rp i : 0<r i := by linarith [large i]
  have wp i : 0<w i := by
    induction i with
    | zero => exact zero_lt_one
    | succ i ih => change 0<w i*value (r i) (s i); apply mul_pos ih
                   dsimp [value]; split_ifs <;> first | exact rp i | exact one_div_pos.mpr (rp i)
  have zp : 0<Z := Finset.sum_pos (fun i _ => wp i) (by simp)
  refine ⟨fun i => w i/Z,fun i => div_pos (wp i) zp,?_,?_⟩
  · rw [←Finset.sum_div]; exact div_self zp.ne'
  · intro i; change (w i*value (r i) (s i)/Z)/(w i/Z)=_ ∧
        max (w i/Z) (w i*value (r i) (s i)/Z)/(w i/Z+w i*value (r i) (s i)/Z)=_
    have pos:=wp i; have rate:=rp i; have h:=large i
    cases v : s i <;> simp only [value,Bool.false_eq_true,ite_true,ite_false]
    · rw [max_eq_left (by
        apply div_le_div_of_nonneg_right _ zp.le; apply mul_le_of_le_one_right pos.le
        exact (div_le_one rate).mpr h.le)]
      constructor <;> field_simp; ring
    · rw [max_eq_right (by
        apply div_le_div_of_nonneg_right _ zp.le; exact le_mul_of_one_le_right pos.le h.le)]
      constructor <;> field_simp

/-- **An oriented probe set resolves the directory exactly when it meets every unpinned component.**
Flags indicate changes from a fitting sign vector. Links are the pairs of
edges whose change flags must agree. A fixed edge is forbidden to change;
a probe reveals the reference orientation at its chosen edge. The reference
is the only admissible vector after probing exactly when every edge is
connected by links in either direction to a fixed or probed edge. In
particular one probe anywhere in each unpinned component suffices, and
omitting such a component leaves a different fit. Isolated edges are
components too, including when they have no local comparison on one side.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies named input
inspections. The orientation probe criterion is local. Proved here. -/
theorem probes {I : Type*} (link : I → I → Prop) (fixedEdge ask : I → Prop) :
    (∀ t : I → Bool,(∀ i j,link i j → t i=t j) → (∀ i,fixedEdge i → t i=false) →
      (∀ i,ask i → t i=false) → ∀ i,t i=false) ↔
      ∀ i,∃ j,Relation.EqvGen link i j ∧ (fixedEdge j ∨ ask j) := by
  classical
  constructor
  · intro resolves i; by_contra! missing
    let t:=fun x => decide (Relation.EqvGen link i x)
    have same x y (e : link x y) : t x=t y := by
      have path:=Relation.EqvGen.rel x y e
      have iff : Relation.EqvGen link i x ↔ Relation.EqvGen link i y :=
        ⟨fun h => .trans _ _ _ h path,fun h => .trans _ _ _ h (.symm _ _ path)⟩
      simp only [t,iff]
    have no x (fixed : fixedEdge x ∨ ask x) : t x=false := by
      simp only [t,decide_eq_false_iff_not]; intro h
      exact fixed.elim (missing x h).1 (missing x h).2
    have f:=resolves t same (fun x h => no x (.inl h)) (fun x h => no x (.inr h)) i
    have h:Relation.EqvGen link i i := .refl _; simp [t,h] at f
  · intro connected t same fixedEdge' ask' i
    have substPath {i j : I} (path : Relation.EqvGen link i j) : t i=t j := by
      induction path with
      | rel x y h => exact same x y h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jh => exact ih.trans jh
    obtain ⟨j,path,stop⟩:=connected i; rw [substPath path]; exact stop.elim (fixedEdge' j) (ask' j)

/-- **Normalized path masses with fixed oriented ratios are unique on the named roster.**
Two positive mass lists each have total one on indices zero through $n$.
If their successive ratios on the first $n$ edges agree, then their masses
at every named index through $n$ coincide. No statement is made about their
values beyond this roster.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite input
distributions. The normalized path criterion is local. Proved here. -/
theorem normalized (n : ℕ) (p q : ℕ → ℝ) (pp : ∀ i, 0 < p i) (qp : ∀ i, 0 < q i)
    (ps : ∑ i ∈ Finset.range (n + 1), p i = 1) (qs : ∑ i ∈ Finset.range (n + 1), q i = 1)
    (rat : ∀ i < n, p (i + 1) / p i = q (i + 1) / q i) : ∀ i ≤ n,p i=q i := by
  have e i (bound : i≤n) : p i*q 0=q i*p 0 := by
    induction i with
    | zero => ring
    | succ i ih =>
      have h:=(div_eq_div_iff (pp i).ne' (qp i).ne').mp (rat i (by omega))
      have m:=ih (by omega); apply mul_right_cancel₀ (qp i).ne'
      linear_combination q 0*h+q (i+1)*m
  have z:=Finset.sum_congr (s₁:=Finset.range (n+1)) rfl
    (fun i m => e i (by have:=Finset.mem_range.mp m; omega))
  rw [←Finset.sum_mul,←Finset.sum_mul,ps,qs,one_mul,one_mul] at z
  intro i bound; have h:=e i bound; rw [←z] at h; exact mul_right_cancel₀ (qp 0).ne' h

/-- **Adjacent pair success fixes the unoriented ratio and the triple success is the signed menu.**
Let $p,q,z$ be positive masses of three consecutive names. The left and
right ratios have magnitudes $A,B$ (above one for physical signs). The flags
say whether the corresponding
outside mass exceeds the central mass. If $p/q$ and $z/q$ equal the chosen
ratio or its reciprocal, the conditional largest mass on all three names
is the stated menu. On a neighboring pair a success share $u$ strictly
between one half and one gives larger-to-smaller ratio $u/(1-u)$; this
quantity does not identify which endpoint was the larger one.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite search menus.
The connection to positive named masses is local. Proved here. -/
theorem readings (p q z A B : ℝ) (pp : 0 < p) (qp : 0 < q) (zp : 0 < z)
    (s t : Bool) (a : p / q = if s then A else 1 / A) (b : z / q = if t then B else 1 / B) :
    max q (max p z)/(p+q+z)=menu A B (s,t) ∧
      (max p q/(p+q))/(1-max p q/(p+q))=max p q/min p q := by
  constructor
  · dsimp only [menu]; rw [←a,←b]
    have top : max 1 (max (p/q) (z/q))=max q (max p z)/q := by
      calc _ = max (q/q) (max (p/q) (z/q)) := by rw [div_self qp.ne']
           _ = _ := by rw [max_div_div_right qp.le p z,max_div_div_right qp.le q (max p z)]
    rw [top,show p/q+1+z/q=(p+q+z)/q by field_simp]; field_simp
  · rcases le_total p q with h|h
    · rw [max_eq_right h,min_eq_left h]; field_simp [pp.ne',qp.ne']; ring
    · rw [max_eq_left h,min_eq_right h]; field_simp [pp.ne',qp.ne']; ring

end SearchRatio
