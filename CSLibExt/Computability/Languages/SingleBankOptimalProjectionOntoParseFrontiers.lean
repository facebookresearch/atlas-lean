/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # Simultaneous quantile projection onto independently oriented frontiers -/

@[expose] public section
namespace FrontierTransport
open Finset

/-- **The cross-child loss compares an interleaving with a whole-child order.**
The external word has one binary origin mark per leaf, true for the right child. With the
left child first, a disagreement is a right mark preceding a left mark. With the right child
first it is a left mark preceding a right mark. `crosses false s` is the number of pairs of
positions of `s` where a `true` (right) mark precedes a `false` (left) mark, the disagreements
with the left-child-first order; `crosses true s` counts the pairs of positions where a `false`
mark precedes a `true` mark, the disagreements with the right-child-first order.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered child yields. The cross-child loss is local. Defined here. -/
def crosses (rev : Bool) : List Bool → ℕ
  | [] => 0
  | b::s => (if b ≠ rev then s.count rev else 0) + crosses rev s

private theorem complement (s : List Bool) : crosses false s + crosses true s = s.count false *
    s.count true := by
  induction s with
  | nil => simp [crosses]
  | cons b s ih => cases b <;> simp [crosses] at * <;> nlinarith

private theorem purify {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (C : Y → ℕ) (K : X → Y → ℚ) (pos : ∀ x y, 0 ≤ K x y) (row : ∀ x, ∑ y, K x y = 1)
    (col : ∀ y, ∑ x, K x y = (C y : ℚ)) : ∃ f : X → Y,
      (∀ y,(univ.filter (fun x => f x=y)).card=C y) ∧ ∀ x,0<K x (f x) := by
  classical
  let Z:=Σ y, Fin (C y)
  let N:=fun z : Z => univ.filter (fun x => 0<K x z.1)
  have count : Fintype.card Z=Fintype.card X := by
    have eq:=sum_congr (s₁:=univ) rfl (fun y _ => col y)
    rw [sum_comm] at eq; simp only [row,sum_const,card_univ,nsmul_eq_mul,mul_one] at eq
    simp only [Z,Fintype.card_sigma,Fintype.card_fin]; exact_mod_cast eq.symm
  have hall (S : Finset Z) : S.card≤(S.biUnion N).card := by
    let T := S.image Sigma.fst
    have split : S.card≤∑ y∈T,C y := by
      have eq:=sum_fiberwise_eq_sum_filter S T Sigma.fst (fun _ => 1 : Z → ℕ)
      have all : (S.filter (fun z => z.1∈T))=S := filter_eq_self.mpr
          (fun z m => mem_image_of_mem _ m)
      rw [all] at eq; simp only [sum_const,smul_eq_mul,mul_one] at eq
      rw [←eq]; apply sum_le_sum; intro y _; let A:=S.filter (fun z => z.1=y)
      let inject := fun z : A => (⟨z.val.2.val, by
        have h := z.val.2.isLt
        simpa [(mem_filter.mp z.property).2] using h⟩ : Fin (C y))
      have inj : Function.Injective inject := by
        rintro ⟨⟨a,i⟩,hi⟩ ⟨⟨b,j⟩,hj⟩ e; have ha:= (mem_filter.mp hi).2
        have hb:=(mem_filter.mp hj).2
        change a=y at ha; change b=y at hb; subst a; subst b; have v:=congrArg Fin.val e
        exact Subtype.ext (congrArg (Sigma.mk y) (Fin.ext v))
      change A.card≤C y
      simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective inject inj
    have le : (∑ y∈T,(C y:ℚ)) ≤ (S.biUnion N).card := by
      calc
        _ = ∑ x,∑ y∈T,K x y := by simp_rw [←col]; rw [sum_comm]
        _ ≤ ∑ x,if x∈S.biUnion N then (1:ℚ) else 0 := by
          apply sum_le_sum; intro x _; by_cases h:x∈S.biUnion N
          · rw [ite_eq_left h,←row]
            exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => pos x y)
          · rw [ite_eq_right h]; apply le_of_eq; apply sum_eq_zero; intro y hy
            obtain ⟨z,mem,rfl⟩:=mem_image.mp hy; apply le_antisymm _ (pos ..); by_contra! strictly
            exact h (mem_biUnion.mpr ⟨z,mem,mem_filter.mpr ⟨mem_univ _,strictly⟩⟩)
        _ = _ := by rw [sum_boole,filter_mem_eq_inter,univ_inter]
    exact split.trans (by exact_mod_cast le)
  obtain ⟨pick,inject,allowed⟩:=(all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  let e:=Equiv.ofBijective pick ((Fintype.bijective_iff_injective_and_card pick).mpr ⟨inject,count⟩)
  let f:=fun x => (e.symm x).1
  refine ⟨f,?_,?_⟩
  · intro y
    have eq : (univ.filter (fun x => f x=y))=univ.image (fun i : Fin (C y) => e ⟨y,i⟩) := by
      ext x; obtain ⟨⟨b,j⟩,rfl⟩:=e.surjective x
      simp only [mem_filter,mem_univ,true_and,mem_image,f,e.symm_apply_apply]
      constructor
      · rintro rfl; exact ⟨j,rfl⟩
      · rintro ⟨i,h⟩; exact (congrArg Sigma.fst (e.injective h)).symm
    rw [eq,card_image_of_injective _ (fun a b h => Fin.ext (congrArg (fun z : Z => z.2.val)
        (e.injective h))),card_univ,Fintype.card_fin]
  · intro x; obtain ⟨z,rfl⟩:=e.surjective x; change 0<K (e z) (e.symm (e z)).1
    rw [e.symm_apply_apply]; exact (mem_filter.mp (allowed z)).2

private def part (z : ℚ) (i : ℕ) := min z (i+1) - min z i
private theorem prop (z : ℚ) (i : ℕ) : 0≤part z i ∧ part z i≤1 := by
  dsimp only [part]; simp only [min_def]; split_ifs <;> constructor <;> linarith
private theorem mass (z : ℚ) (m : ℕ) (lo : 0 ≤ z) (hi : z ≤ m) : ∑ i : Fin m, part z i = z := by
  rw [Fin.sum_univ_eq_sum_range]; have eq (k) : ∑ i∈range k,part z i=min z (k:ℚ) := by
    induction k with
    | zero => simp [lo]
    | succ k ih => rw [sum_range_succ,ih]; dsimp [part]; push_cast; ring
  rw [eq,min_eq_left hi]

private theorem cheapest {X : Type*} [DecidableEq X] (A B : Finset X) (loss : X → ℤ)
    (eq : A.card = B.card) (sorted : ∀ x ∈ A \ B, ∀ y ∈ B \ A, loss x ≤ loss y) :
    (∑ x∈A,loss x)≤∑ x∈B,loss x := by
  have size:=card_sdiff_comm eq
  let f:=Fintype.equivOfCardEq (α:=↥(A\B)) (β:=↥(B\A)) (by simpa only [Fintype.card_coe] using size)
  have bound:=sum_le_sum (s:=univ) (fun x _ => sorted x.val x.property (f x).val (f x).property)
  rw [f.sum_comp (fun y => loss y.val)] at bound
  have ca:=sum_sdiff (inter_subset_left (s₁:=A) (s₂:=B)) (f:=loss)
  have cb:=sum_sdiff (inter_subset_right (s₁:=A) (s₂:=B)) (f:=loss)
  have a : A\(A∩B)=A\B := by ext; simp
  have b : B\(A∩B)=B\A := by ext; simp
  rw [a] at ca; rw [b] at cb
  rw [sum_coe_sort (A\B) loss,sum_coe_sort (B\A) loss] at bound; omega

/-- **One deterministic map of the full interleaving bank is optimal for every forkwise penalty.**
At each of finitely many forks take a finite tape of equally likely local interleavings,
listed by nondecreasing straight-orientation inversion count. The product of the two child
sizes is fixed on each tape. Local tickets vary independently on the full product bank.
The prescribed straight mass at each fork is between zero and its local ticket count, inclusive.
If every product orientation has an integral demanded count on the full bank, a deterministic
projection realizes the complete target law, not only its flip marginals. Simultaneously at each
fork it minimizes the sum of every nondecreasing integer penalty of the cross-child disagreements
against all projections with those same target counts. Local masses need not be integers.
Orientation `false` at a fork is the straight (left-child-first) one, scored by `crosses false`.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parse shapes. The joint frontier projection is local. Proved here. -/
theorem projection {I : Type*} [Fintype I] [DecidableEq I] (m : I → ℕ)
    (word : (i : I) → Fin (m i) → List Bool) (crossesMax : I → ℕ)
    (same : ∀ i j, (word i j).count false * (word i j).count true = crossesMax i)
    (order : ∀ i, Monotone (fun j => crosses false (word i j)))
    (z : I → ℚ) (lo : ∀ i, 0 ≤ z i) (hi : ∀ i, z i ≤ m i) (C : (I → Bool) → ℕ)
    (target : ∀ b, (C b : ℚ) = ∏ i, if b i then (m i : ℚ) - z i else z i) :
    ∃ F : ((i : I) → Fin (m i)) → (I → Bool),
      (∀ b,(univ.filter (fun x => F x=b)).card=C b) ∧
      ∀ V : ((i : I) → Fin (m i)) → (I → Bool),
        (∀ b,(univ.filter (fun x => V x=b)).card=C b) → ∀ i (h : ℕ → ℤ),Monotone h →
          (∑ x,h (crosses (F x i) (word i (x i)))) ≤ ∑ x,h (crosses (V x i) (word i (x i))) := by
  classical
  let X:=(i : I) → Fin (m i); let Y:=I → Bool
  let k:=fun i (j : Fin (m i)) (b : Bool) => if b then 1-part (z i) j.val else part (z i) j.val
  have pos i j b : 0≤k i j b := by
    cases b
    · exact (prop _ _).1
    · exact sub_nonneg.mpr (prop _ _).2
  have both i j : (∑ b : Bool,k i j b)=1 := by simp [k]
  have sum i (b : Bool) : (∑ j,k i j b)=if b then (m i:ℚ)-z i else z i := by
    cases b <;> simp [k,sum_sub_distrib,mass _ _ (lo i) (hi i)]
  let K:=fun (x : X) (b : Y) => ∏ i,k i (x i) (b i)
  have rows x : ∑ b,K x b=1 := by
    dsimp only [K]; rw [←Fintype.prod_sum (fun i (b : Bool) => k i (x i) b)]
    simp only [both,prod_const_one]
  have cols b : ∑ x,K x b=(C b:ℚ) := by
    dsimp only [K]; rw [←Fintype.prod_sum (fun i (j : Fin (m i)) => k i j (b i)),target]
    simp_rw [sum]
  obtain ⟨F,st,good⟩:=purify C K (fun x b => prod_nonneg (fun _ _ => pos ..)) rows cols
  refine ⟨F,st,?_⟩; intro V alt i h mono
  let U:=univ.filter (fun x : X => F x i=true); let T:=univ.filter (fun x : X => V x i=true)
  have count (q : X → Y) (ok : ∀ b,(univ.filter (fun x => q x=b)).card=C b) :
      (univ.filter (fun x => q x i=true)).card=∑ b∈univ.filter (fun b : Y => b i=true),C b := by
    have t:=sum_fiberwise_eq_sum_filter (univ : Finset X) (univ.filter (fun b : Y => b i=true)) q
        (fun _ => (1:ℕ))
    simpa [ok] using t.symm
  have eq : U.card=T.card := (count _ st).trans (count _ alt).symm
  let diff:=fun x : X => h (crosses true (word i (x i)))-h (crosses false (word i (x i)))
  have localPos (x : X) : 0<k i (x i) (F x i) := by
    apply lt_of_le_of_ne (pos ..); intro e
    have off : K x (F x)=0 := prod_eq_zero (mem_univ i) e.symm
    exact (good x).ne' off
  have cheap:=cheapest U T diff eq (by
    intro x hx y hy; have tx : F x i=true := (mem_filter.mp (mem_sdiff.mp hx).1).2
    have ty : F y i=false := by cases v:F y i; · rfl
                                exact False.elim ((mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ _,
                                    v⟩))
    have px:=localPos x; have py:=localPos y; rw [tx] at px; rw [ty] at py
    have le : y i≤x i := by
      change (y i).val≤(x i).val; dsimp only [k,part] at px py
      by_contra! bad; have sep : ((x i).val:ℚ)+1≤(y i).val := by exact_mod_cast bad
      simp only [Bool.false_eq_true,↓reduceIte] at px py; simp only [min_def] at px py
      split_ifs at * <;> linarith
    have a : crosses false (word i (y i))≤crosses false (word i (x i)) := order i le
    have b:=complement (word i (x i)); have c:=complement (word i (y i))
    rw [same] at b c
    have less:=mono (show crosses true (word i (x i))≤crosses true (word i (y i)) by omega)
    have more:=mono a; dsimp only [diff]; omega)
  have bill (q : X → Y) : (∑ x,h (crosses (q x i) (word i (x i))))=
      (∑ x : X,h (crosses false (word i (x i))))+∑ x∈univ.filter (fun x : X => q x i=true),
          diff x := by
    rw [sum_filter,←sum_add_distrib]; apply sum_congr rfl; intro x _; cases q x i <;> simp [diff]
  rw [bill,bill]; exact add_le_add_right cheap _


/-- **A finite binary tree shape.**
A shape is either a leaf or an ordered fork of a left shape and a right shape.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parse trees. The ordered hierarchy is local. Defined here. -/
inductive Shape
  | leaf
  | fork (left right : Shape)

/-- **Leaf addresses separate the two child alphabets of every fork.**
On a given finite hierarchy a singleton is the name type of a leaf; a tagged left or right
child address is the name type of a fork. The names carry no assumed external ordering.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered nodes. The leaf-address alphabet is local. Defined here. -/
def Name : Shape → Type
  | .leaf => Unit
  | .fork l r => Name l ⊕ Name r

/-- **A frontier ticket records a binary interleaving word at every internal node.**
On a finite ordered hierarchy each fork receives a word and two recursive tickets. False
requests the next left leaf and true requests the next right leaf. The leaf's ticket is
empty.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies child yields. The local ticket representation is local. Defined here. -/
def Ticket : Shape → Type
  | .leaf => Unit
  | .fork l r => List Bool × Ticket l × Ticket r

/-- **The straight frontier lists the tagged leaf addresses in the original child order.**
For a finite hierarchy, begin with its only address at each terminal node. At every fork,
concatenate the tagged addresses of the left child and the tagged addresses of the right.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies leaf order. The address list is local. Defined here. -/
def names : (t : Shape) → List (Name t)
  | .leaf => [()]
  | .fork l r => (names l).map Sum.inl ++ (names r).map Sum.inr
private def braid {A B : Type*} : List Bool → List A → List B → List (A ⊕ B)
  | false::m, a::as, bs => Sum.inl a :: braid m as bs
  | true::m, as, b::bs => Sum.inr b :: braid m as bs
  | _, _, _ => []
private def marks {A B : Type*} (w : List (A ⊕ B)) := w.map Sum.isRight
private def ls {A B : Type*} (w : List (A ⊕ B)) := w.filterMap Sum.getLeft?
private def rs {A B : Type*} (w : List (A ⊕ B)) := w.filterMap Sum.getRight?
private theorem fromBraid {A B : Type*} (m : List Bool) (x : List A) (y : List B)
    (l : m.count false = x.length) (r : m.count true = y.length) :
    marks (braid m x y) = m ∧ ls (braid m x y) = x ∧ rs (braid m x y) = y ∧
      (braid m x y).Perm (x.map Sum.inl ++ y.map Sum.inr) := by
  induction m generalizing x y with
  | nil => cases x <;> cases y <;> simp_all [braid,marks,ls,rs]
  | cons b m ih =>
    cases b with
    | false =>
      cases x with
      | nil => simp at l
      | cons a s =>
        obtain ⟨m',x',y',p⟩ := ih s y (by simpa using l) (by simpa using r)
        exact ⟨congrArg (false :: ·) m',congrArg (a :: ·) x',y',p.cons _⟩
    | true =>
      cases y with
      | nil => simp at r
      | cons b s =>
        obtain ⟨m',x',y',p⟩ := ih x s (by simpa using l) (by simpa using r)
        refine ⟨congrArg (true :: ·) m',x',congrArg (b :: ·) y',?_⟩
        exact (p.cons _).trans (List.perm_middle ..).symm
private theorem backBraid {A B : Type*} (w : List (A ⊕ B)) : braid (marks w) (ls w) (rs w) = w := by
  induction w with
  | nil => rfl
  | cons v w ih => cases v <;> exact congrArg (_ :: ·) ih

/-- **Extract interleaving tickets from an external leaf order.**
On a fixed ordered hierarchy, record each leaf's side at the root and pass the two stable
subsequences to the child nodes. This is defined even for incomplete or repeated inputs;
the permutation requirement is imposed only in the characterization of full orders.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies parse yields. The interleaving readout is local. Defined here. -/
def extract : (t : Shape) → List (Name t) → Ticket t
  | .leaf, _ => ()
  | .fork l r, w => (w.map Sum.isRight,extract l (w.filterMap Sum.getLeft?),
    extract r (w.filterMap Sum.getRight?))
private def play : (t : Shape) → Ticket t → List (Name t)
  | .leaf,_ => [()]
  | .fork l r,(m,a,b) => braid m (play l a) (play r b)
/-- **A local word must contain exactly the two required child counts at each fork.**
For a ticket on a finite hierarchy, the number of false and true marks at each fork must be
the lengths of its two straight child frontiers. The same conditions hold at every descendant.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies child yields. The ticket count condition is local. Defined here. -/
def fits : (t : Shape) → Ticket t → Prop
  | .leaf,_ => True
  | .fork l r,(m,a,b) => m.count false = (names l).length ∧ m.count true = (names r).length ∧
    fits l a ∧ fits r b
private theorem leftNames (l r : Shape) : ls (names (.fork l r)) = names l := by
  change List.filterMap Sum.getLeft? ((names l).map Sum.inl ++ (names r).map Sum.inr) = _
  rw [List.filterMap_append,List.filterMap_map,List.filterMap_map]; simp [Function.comp_def]
private theorem rightNames (l r : Shape) : rs (names (.fork l r)) = names r := by
  change List.filterMap Sum.getRight? ((names l).map Sum.inl ++ (names r).map Sum.inr) = _
  rw [List.filterMap_append,List.filterMap_map,List.filterMap_map]; simp [Function.comp_def]
private theorem inverse (t : Shape) (w : List (Name t)) (p : w.Perm (names t)) :
    play t (extract t w) = w := by
  induction t with
  | leaf => exact (List.perm_singleton.mp p).symm
  | fork l r il ir =>
    have a := p.filterMap Sum.getLeft?; have b := p.filterMap Sum.getRight?
    change (ls w).Perm (ls (names (.fork l r))) at a
    change (rs w).Perm (rs (names (.fork l r))) at b
    rw [leftNames] at a; rw [rightNames] at b
    change braid (marks w) (play l (extract l (ls w))) (play r (extract r (rs w))) = w
    rw [il _ a,ir _ b]; exact backBraid w

/-- **Every ticket with the correct child counts is one actual external permutation, uniquely.**
Fix a finite ordered hierarchy with distinct leaves named by their addresses. At every fork
choose a binary word containing exactly one mark per leaf on each side, with its side's
multiplicity. There is exactly one permutation of all leaf addresses displaying the complete
chosen ticket. In particular, choosing a whole left block followed by a whole right block
or conversely at every fork produces a physical oriented frontier on the same leaves.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered child yields. The physical ticket identification is local. Proved here. -/
theorem physical (t : Shape) (v : Ticket t) (ok : fits t v) :
    ∃! w : List (Name t), w.Perm (names t) ∧ extract t w = v := by
  have make (s : Shape) (a : Ticket s) (h : fits s a) :
      (play s a).Perm (names s) ∧ extract s (play s a) = a := by
    induction s with
    | leaf => cases a; exact ⟨.refl _,rfl⟩
    | fork l r il ir =>
      obtain ⟨m,x,y⟩ := a; obtain ⟨n,k,hx,hy⟩ := h
      obtain ⟨p,u⟩ := il x hx; obtain ⟨q,v⟩ := ir y hy
      obtain ⟨get,left,right,perm⟩ := fromBraid m (play l x) (play r y)
        (n.trans p.length_eq.symm) (k.trans q.length_eq.symm)
      refine ⟨perm.trans ((p.map Sum.inl).append (q.map Sum.inr)),?_⟩
      let w := braid m (play l x) (play r y)
      change (marks w,extract l (ls w),extract r (rs w)) = (m,x,y)
      change marks w = m at get; change ls w = _ at left; change rs w = _ at right
      rw [get,left,right,u,v]
  refine ⟨play t v,make t v ok,?_⟩
  rintro w ⟨p,rfl⟩; exact (inverse t w p).symm

end FrontierTransport
