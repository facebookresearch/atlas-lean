/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic

/-! # Two missing leaf widths in a complete ordered dyadic partition -/

@[expose] public section
namespace DepthSwap

/-- **The widths of leaves on a fixed finest grid are powers of two.**
An entry is the logarithm of the width in grid units, hence the grid depth minus
the leaf depth. The total is expressed in those same units.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
full binary parses. The width inventory convention is local. Defined here. -/
def mass : List Nat → ℤ
  | [] => 0 | p::s => 2^p+mass s

/-- **Every leaf cell starts at a multiple of its width in a dyadic parse layout.**
A complete partition additionally fills the prescribed power-of-two total.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary tree shapes. The aligned layout predicate is local. Defined here. -/
def aligned (a : ℤ) : List Nat → Prop
  | [] => True | p::s => (2:ℤ)^p ∣ a ∧ aligned (a+2^p) s

/-- **Two hidden leaf depths can only exchange, and wider intervening cells forbid it.**
Fix the observed prefix endpoint and all cells between and after the two holes.
For any valid reference layout, retaining the same total width forces any rival
to use the same missing pair in one of its two orders. A different order works
exactly when both new endpoints are width-aligned and every intervening cell
is no wider than the smaller exchanged cell. This criterion applies within a
complete layout without rerunning its parser for every trial pair.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
full binary parses. The two-hole ambiguity criterion is local. Proved here. -/
theorem holes (a : ℤ) (m t : List Nat) (p q : Nat) (reference : aligned a (p :: m ++ q :: t))
    (r s : Nat) : aligned a (r::m++s::t) ∧ mass (r::m++s::t)=mass (p::m++q::t) ↔
      (r=p ∧ s=q) ∨ (r=q ∧ s=p ∧ p≠q ∧ (2:ℤ)^q ∣ a ∧ (2:ℤ)^p ∣ a+2^q+mass m ∧
        ∀ h ∈ m,h≤min p q) := by
  have add (u v : List Nat) : mass (u++v)=mass u+mass v := by
    induction u <;> simp_all [mass,add_assoc]
  have cat (u v : List Nat) x : aligned x (u++v) ↔ aligned x u ∧ aligned (x+mass u) v := by
    induction u generalizing x <;> simp_all [aligned,mass,add_assoc,and_assoc]
  have shift (u : List Nat) x y (ok : aligned x u) : aligned y u ↔ ∀ j ∈ u,(2:ℤ)^j ∣ y-x := by
    induction u generalizing x y with
    | nil => simp [aligned]
    | cons h u ih => rw [aligned,ih _ _ ok.2]; simp only [List.mem_cons,forall_eq_or_imp]
                     have hd:=ok.1; have eq : y+2^h-(x+2^h)=y-x := by ring
                     rw [eq]; constructor
                     · rintro ⟨d,f⟩; exact ⟨dvd_sub d hd,f⟩
                     · rintro ⟨d,f⟩; exact ⟨by simpa using dvd_add d hd,f⟩
  have ord (x y : Nat) : (2:ℤ)^x < 2^y ↔ x<y := pow_lt_pow_iff_right₀ (by decide)
  have pair (i j k l : Nat) (ij : i≤j) (kl : k≤l) (eq : (2:ℤ)^i+2^j=2^k+2^l) : i=k ∧ j=l := by
    have cmp (x y z w : Nat) (u : x≤y) (v : y<w) : (2:ℤ)^x+2^y<2^z+2^w := by
      have m : (2:ℤ)^x≤2^y := by_contra (fun e => (not_lt_of_ge u) ((ord _ _).1 (lt_of_not_ge e)))
      have n : (2:ℤ)^(y+1)≤2^w := pow_le_pow_right₀ (by decide) v
      rw [pow_succ] at n; have pos : (0:ℤ)<2^z := by positivity
      omega
    have same : j=l  := by
      rcases lt_trichotomy j l with h|h|h
      · exact False.elim ((cmp _ _ _ _ ij h).ne eq)
      · exact h
      · exact False.elim ((cmp _ _ _ _ kl h).ne eq.symm)
    subst l; have e : (2:ℤ)^i=2^k := by omega
    exact ⟨by rcases lt_trichotomy i k with h|h|h <;> first | exact h | grind,rfl⟩
  have powers (h i j : Nat) (ij : i<j) : (2:ℤ)^h ∣ 2^j-2^i ↔ h ≤ i := by
    constructor
    · intro d; by_contra! gt
      have dv := dvd_trans (pow_dvd_pow (2:ℤ) (by omega : i+1 ≤ h)) d
      have di := dvd_sub (pow_dvd_pow (2:ℤ) (by omega : i+1 ≤ j)) dv
      have bad : (2:ℤ)^(i+1) ∣ 2^i := by convert di using 1; ring
      exact (not_le_of_gt ((ord _ _).2 (by omega : i < i+1))) (Int.le_of_dvd (by positivity) bad)
    · intro e; exact dvd_sub (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ e)
  have ref : (2:ℤ)^p ∣ a ∧ aligned (a+2^p) m ∧ (2:ℤ)^q ∣ a+2^p+mass m ∧
      aligned (a+2^p+mass m+2^q) t := by simpa [aligned,cat,and_assoc] using reference
  have swapped (ne : p≠q) : aligned a (q::m++p::t) ↔ (2:ℤ)^q ∣ a ∧
      (2:ℤ)^p ∣ a+2^q+mass m ∧ ∀ h ∈ m,h≤min p q := by
    simp only [aligned,cat,shift _ _ _ ref.2.1,mass,←add_assoc]
    rw [show a+2^q+mass m+2^p=a+2^p+mass m+2^q by ring]
    have delta h : (2:ℤ)^h ∣ a+2^q-(a+2^p) ↔ h≤min p q := by
      rw [show a+2^q-(a+2^p)=2^q-2^p by ring]; rcases lt_or_gt_of_ne ne with hq|hp
      · rw [min_eq_left hq.le,powers _ _ _ hq]
      · rw [min_eq_right hp.le,←powers _ _ _ hp]; exact dvd_sub_comm
    simp only [delta,ref.2.2.2,and_true]; tauto
  simp only [mass,add]; constructor
  · rintro ⟨ok,sum⟩; have e : (2:ℤ)^r+2^s=2^p+2^q := by linarith
    have perm : r=p ∧ s=q ∨ r=q ∧ s=p := by
      rcases le_total r s with rs|sr <;> rcases le_total p q with pq|qp
      · exact Or.inl (pair _ _ _ _ rs pq e)
      · exact Or.inr (pair _ _ _ _ rs qp (by linarith))
      · exact Or.inr (pair _ _ _ _ sr pq (by linarith)).symm
      · exact Or.inl (pair _ _ _ _ sr qp (by linarith)).symm
    rcases perm with v|⟨rfl,rfl⟩; · exact Or.inl v
    by_cases ne : s=r; · exact Or.inl ⟨ne.symm,ne⟩
    exact Or.inr ⟨rfl,rfl,ne,(swapped ne).1 ok⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl,ne,ok⟩)
    · exact ⟨reference,rfl⟩
    · exact ⟨(swapped ne).2 ok,by ring⟩

/-- **After one overlarge width is reported, no three sites can all repair the layout.**
The true width at the erroneous position is not given. If shrinking any one of
three separated entries could repair the same total, the outer repairs would
have to exchange one large and one small cell, with the still-large middle
entry strictly wider than the permitted intervening cells. By contrast, for a
width list short of its total, enlarging a unit cell at arbitrarily many distinct
even-aligned positions can give valid layouts of the same complete size.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
ordered parse leaves. The directional ambiguity bound is local. Proved here. -/
theorem oversize (start : ℤ) (m n t : List Nat) (a b c A B C : Nat) (shrink : A < a) :
    let layout := fun x y z => x :: (m ++ y :: (n ++ z :: t))
    ¬(aligned start (layout A b c) ∧ aligned start (layout a B c) ∧ aligned start (layout a b C) ∧
      mass (layout a B c)=mass (layout A b c) ∧ mass (layout a b C)=mass (layout A b c)) := by
  intro layout ⟨first,second,third,tot₂,tot₃⟩
  have mid := (holes start m (n++c::t) A b first a B).1 ⟨second,tot₂⟩
  have big : a=b := by rcases mid with v|v <;> omega
  let between := m++b::n
  have base : aligned start (A::between++c::t) := by
    simpa [between,layout,List.append_assoc] using first
  have endpair := (holes start between t A c base a C).1 (by
    simpa [between,layout,List.append_assoc] using And.intro third tot₃)
  rcases endpair with eq|⟨_,_,_,_,_,cap⟩; · omega
  have small := cap b (by simp [between]); omega

/-- **A deficient report can have arbitrarily many single-site enlargements.**
At a finest grid of size twice a power of two, take one fewer unit leaf than
needed. Widening a leaf at any even zero-based offset gives a complete aligned
partition. Distinct offsets give different corrected depth sequences.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered leaves. The unbounded enlargement family is local. Proved here. -/
theorem deficient (d : Nat) :
    let k := 2^d
    let w := fun j => List.replicate (2*j) 0 ++ 1::List.replicate (2*k-2-2*j) 0
    (∀ j<k,aligned 0 (w j) ∧ mass (w j)=2*k) ∧ ∀ i<k,∀ j<k,w i=w j → i=j := by
  intro k w
  have pref t (n : Nat) a : aligned a (List.replicate n 0++t) ↔ aligned (a+n) t := by
    induction n generalizing a with
    | zero => simp
    | succ n ih => simp [List.replicate_succ,aligned,ih,add_left_comm,add_comm]
  have size t (n : Nat) : mass (List.replicate n 0++t)=n+mass t := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ,mass,ih]; ring
  constructor
  · intro j jh; constructor
    · dsimp only [w]; rw [pref]; simp only [aligned,pow_one,zero_add,Nat.cast_mul,Nat.cast_ofNat]
      refine ⟨dvd_mul_right ..,?_⟩; simpa using (pref [] (2*k-2-2*j) ((2:ℤ)*j+2)).2 trivial
    · dsimp only [w]; rw [size]; simp only [mass,pow_one]
      have tail : mass (List.replicate (2*k-2-2*j) 0)=((2*k-2-2*j : Nat):ℤ) := by
        simpa [mass] using size [] (2*k-2-2*j)
      rw [tail]; push_cast; omega
  · intro i hi j hj eq; have first (a : Nat) : (w a).idxOf 1=2*a := by
      simp [w,List.idxOf_append]
    have same := congrArg (List.idxOf 1) eq; rw [first,first] at same; omega

end DepthSwap
