/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! # Word segmentations surviving a consecutive cut blackout -/

@[expose] public section
namespace BlackoutParse
open Finset

/-- **A quote assigns a price to the actual factor between two ordered cut positions.**
A missing dictionary entry means the phrase is unavailable. Starting position may
affect its price. Only strictly forward edges ending within the word are quoted.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, contiguous factors and cut positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
contiguous factors. Defined here. -/
def quote {A : Type*} (w : List A) (dictionary : Nat → List A → Option Nat) (i j : Nat) :=
  if i < j ∧ j≤w.length then dictionary i ((w.drop i).take (j-i)) else none

/-- **A parse visits increasing allowed cuts and pays for each intervening phrase.**
The empty parse at an allowed cut costs zero. Both endpoints of a nonempty parse
are visited and must be allowed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, contiguous factors and cut positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
cut positions. Defined here. -/
inductive Parse (q : Nat → Nat → Option Nat) (ok : Nat → Prop) : Nat → Nat → Nat → Prop where
  | stop {i} : ok i → Parse q ok i i 0
  | next {i j k x y} : ok i → i < j → q i j=some x → Parse q ok j k y → Parse q ok i k (x+y)

/-- **The spectrum lists the prices of all factorizations using at most the supplied phrase count.**
Coincident prices from different parses are recorded only once. Taking fuel at least
the endpoint difference covers every parse, independently of zero-price phrases.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, contiguous factors and cut positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
word factorizations. Defined here. -/
def bills (q : Nat → Nat → Option Nat) (i j : Nat) : Nat → Finset Nat
  | 0 => if i=j then {0} else ∅
  | n+1 => if i=j then {0} else (Ioc i j).biUnion (fun k => match q i k with
      | none => ∅ | some x => (bills q k j n).image (x+·))

private theorem ends {q ok i j c} (p : Parse q ok i j c) : i≤j ∧ ok i ∧ ok j := by
  induction p with | stop h => exact ⟨le_rfl,h,h⟩ | next h _ _ _ ih => exact ⟨by omega,h,ih.2.2⟩
private theorem join {q ok i j k a b} (p : Parse q ok i j a) (s : Parse q ok j k b) :
    Parse q ok i k (a+b) := by
  induction p with
  | stop => simpa using s
  | next h l e _ ih => simpa [Nat.add_assoc] using Parse.next h l e (ih s)
private theorem restrict {q i j c} (p : Parse q (fun _ => True) i j c) (ok : Nat → Prop)
    (h : ∀ k, i ≤ k → k ≤ j → ok k) : Parse q ok i j c := by
  induction p with
  | stop => exact .stop (h _ le_rfl le_rfl)
  | next _ lt e t ih =>
    have := ends t; exact .next (h _ le_rfl (by omega)) lt e (ih (fun k a b => h k (by omega) b))
private theorem forget {q ok i j c} (p : Parse q ok i j c) : Parse q (fun _ => True) i j c := by
  induction p with | stop => exact .stop trivial | next _ l e _ ih => exact .next trivial l e ih

private theorem spec (q i j n c) (fuel : j - i ≤ n) :
    c ∈ bills q i j n ↔ Parse q (fun _ => True) i j c := by
  induction n generalizing i c with
  | zero => rw [bills]; split_ifs with eq
            · subst j; simp only [mem_singleton]; constructor
              · rintro rfl; exact .stop trivial
              · intro p; cases p with | stop => rfl | next _ l _ t => have := ends t; omega
            · simp only [notMem_empty,false_iff]; intro p; have := ends p; omega
  | succ n ih => rw [bills]; split_ifs with eq
                 · subst j; simp only [mem_singleton]; constructor
                   · rintro rfl; exact .stop trivial
                   · intro p; cases p with | stop => rfl | next _ l _ t => have := ends t; omega
                 · rw [mem_biUnion]; constructor
                   · rintro ⟨k,km,h⟩; obtain ⟨lt,le⟩ := mem_Ioc.mp km
                     cases e : q i k with
                     | none => simp [e] at h
                     | some x => rw [e] at h; obtain ⟨y,ym,rfl⟩ := mem_image.mp h
                                 exact .next trivial lt e ((ih _ _ (by omega)).1 ym)
                   · intro p; cases p with
                     | stop => contradiction
                     | @next _ k _ x y _ lt e t =>
                       have := ends t; refine ⟨k,mem_Ioc.mpr ⟨lt,this.1⟩,?_⟩
                       rw [e]; exact mem_image.mpr ⟨y,(ih _ _ (by omega)).2 t,rfl⟩

/-- **Every surviving bill splits at a phrase bridging the entire interval of forbidden cuts.**
Place a closed blackout strictly between the two endpoints of a word. The cost
spectrum consists exactly of a pre-blackout prefix bill, a quoted phrase from before
the first forbidden cut to after the last, and an unrestricted suffix bill. Thus a
budget works exactly when one of these sums fits it. An empty candidate set means
that no surviving factorization exists at any price.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, contiguous factors and cut positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
contiguous word segments. Proved here. -/
theorem bridge {A : Type*} (w : List A) (dict : Nat → List A → Option Nat) (l r : Nat)
    (left : 0 < l) (order : l ≤ r) (right : r < w.length) :
    let n := w.length; let q := quote w dict; let ok := fun k => k < l ∨ r < k
    let candidates := (range l).biUnion (fun i => (Ioc r n).biUnion (fun j =>
      match q i j with
      | none => ∅
      | some x => (bills q 0 i i).biUnion (fun a => (bills q j n (n-j)).image (fun b => a+x+b))))
    (∀ c,c ∈ candidates ↔ Parse q ok 0 n c) ∧
      (∀ budget,(∃ c≤budget,Parse q ok 0 n c) ↔ ∃ c ∈ candidates,c≤budget) ∧
      ∀ h : candidates.Nonempty,IsLeast {c | Parse q ok 0 n c} (candidates.min' h) := by
  intro n q ok candidates
  have cross (i j c) (p : Parse q ok i j c) (start : i < l) (finish : r < j) :
      ∃ a b x y z,a < l ∧ r < b ∧ b≤j ∧ Parse q (fun _ => True) i a x ∧
        q a b=some y ∧ Parse q (fun _ => True) b j z ∧ c=x+y+z := by
    induction p with
    | stop => omega
    | @next i j k u v allowed lt e t ih =>
      obtain ⟨jk,jok,_⟩ := ends t; rcases jok with low|hi
      · obtain ⟨a,b,x,y,z,al,br,bn,pre,hit,post,eq⟩ := ih low finish
        exact ⟨a,b,u+x,y,z,al,br,bn,.next trivial lt e pre,hit,post,by omega⟩
      · exact ⟨i,j,0,u,v,start,hi,jk,.stop trivial,e,forget t,by omega⟩
  have iff' (c) : c ∈ candidates ↔ Parse q ok 0 n c := by
    change c ∈ (range l).biUnion _ ↔ _; simp only [mem_biUnion,mem_range,mem_Ioc]; constructor
    · rintro ⟨i,il,j,⟨jr,jn⟩,m⟩; cases hit : q i j with
      | none => simp [hit] at m
      | some y =>
        rw [hit] at m
        obtain ⟨x,xm,z,zm,rfl⟩ := (by simpa [mem_biUnion,mem_image] using m :
          ∃ x ∈ bills q 0 i i,∃ z ∈ bills q j n (n-j),x+y+z=c)
        have a := (spec _ _ _ _ _ (by omega)).1 xm; have b := (spec _ _ _ _ _ le_rfl).1 zm
        rw [Nat.add_assoc]; exact join (restrict a ok (fun _ _ h => Or.inl (by omega)))
          (.next (Or.inl il) (by omega) hit (restrict b ok (fun _ h _ => Or.inr (by omega))))
    · intro p; obtain ⟨i,j,x,y,z,il,jr,jn,a,hit,b,rfl⟩ := cross _ _ _ p left right
      refine ⟨i,il,j,⟨jr,jn⟩,?_⟩; rw [hit]; apply mem_biUnion.mpr
      exact ⟨x,(spec _ _ _ _ _ (by omega)).2 a,mem_image.mpr ⟨z,(spec _ _ _ _ _ le_rfl).2 b,rfl⟩⟩
  refine ⟨iff',fun b => ⟨fun ⟨c,h,p⟩ => ⟨c,(iff' _).2 p,h⟩,fun ⟨c,m,h⟩ => ⟨c,h,(iff' _).1 m⟩⟩,?_⟩
  intro h; exact ⟨(iff' _).1 (min'_mem _ h),fun c p => min'_le _ c ((iff' _).2 p)⟩

end BlackoutParse
