/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Operations
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
# Recovery of aligned flanks from unordered burst splices

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines Hamming distance as a fraction of differing
coordinates. The set-valued contiguous-deletion model and its orientation test are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.UnorderedBurstSpliceSupport

/-- **Word obtained by cutting between two aligned flank arrays.** Before position
$k$ take the left array and afterwards the right. For a fixed-width burst deletion
these arrays are the length-$n$ prefix and the prefix shifted by the burst width.
Repeated outputs are not counted; the experiment supplies only their support.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan uses coordinate disagreement to compare words. This
ordered-flank model of an uncounted burst-deletion support is defined here. -/
def splice {A : Type*} {n : ℕ} (a b : Fin n → A) (k : ℕ) (i : Fin n) := if i.val<k then a i else b i

private theorem corner {A : Type*} {n : ℕ} {a b : Fin n → A} {i j : Fin n} (ord : i < j)
    (u v : A) : (∃ k : ℕ,splice a b k i=u ∧ splice a b k j=v) ↔
      (b i=u ∧ b j=v) ∨ (a i=u ∧ b j=v) ∨ (a i=u ∧ a j=v) := by
  constructor
  · rintro ⟨k,hi,hj⟩; dsimp only [splice] at hi hj; split_ifs at hi hj <;> grind [Fin.lt_def]
  · rintro (⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩)
    · exact ⟨0,by simpa [splice] using hi,by simpa [splice] using hj⟩
    · exact ⟨j.val,by simpa [splice,ord] using hi,by simpa [splice] using hj⟩
    · exact ⟨n,by simpa [splice,i.isLt] using hi,by simpa [splice,j.isLt] using hj⟩

/-- **The support orients both flanks once two coordinates can change.** Compare
all cuts, including both endpoints, but attach neither multiplicities nor locations
to the resulting words. Equal supports require identical flanks in order, except
that a globally exchanged pair also works if its flanks differ at most once.
The alphabet need not be binary, and nothing is assumed about equal symbols at
unrelated coordinates or long constant runs in either flank.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines ordinary distance on words. This oriented recovery
from unlabelled cut outputs does not use a distance or a multiplicity register. -/
theorem recover {A : Type*} {n : ℕ} (a b c d : Fin n → A) :
    Set.range (splice a b)=Set.range (splice c d) ↔ (a=c ∧ b=d) ∨
      (a=d ∧ b=c ∧ ∀ i j,a i≠b i → a j≠b j → i=j) := by
  classical
  have left (u v : Fin n → A) : splice u v n=u := funext fun i ↦ ite_eq_left i.isLt
  have right (u v : Fin n → A) : splice u v 0=v := funext fun i ↦ ite_eq_right (Nat.not_lt_zero _)
  have tiny {u v : Fin n → A} (one : ∀ i j,u i≠v i → u j≠v j → i=j) :
      Set.range (splice u v)={u,v} := by
    ext w; constructor
    · rintro ⟨k,rfl⟩; by_cases eq : splice u v k=u
      · simp [eq]
      · obtain ⟨i,hi⟩ := Function.ne_iff.mp eq; have nz : u i≠v i := by dsimp [splice] at hi; grind
        have after : k ≤ i.val := by dsimp [splice] at hi; grind
        have same : splice u v k=v := by
          funext j; by_cases atI : i=j
          · subst j; exact ite_eq_right (not_lt.mpr after)
          · have e : u j=v j := by by_contra h; exact atI (one i j nz h)
            simp [splice,e]
        simp [same]
    · intro h; rcases Set.mem_insert_iff.mp h with eq|h
      · exact ⟨n,(left u v).trans eq.symm⟩
      · exact ⟨0,(right u v).trans (Set.mem_singleton_iff.mp h).symm⟩
  constructor
  · intro obs
    have twin i : (a i=c i ∧ b i=d i) ∨ (a i=d i ∧ b i=c i) := by
      have seen (u v : Fin n → A) (s : A) : (∃ w∈Set.range (splice u v),w i=s) ↔ u i=s ∨ v i=s := by
        constructor
        · rintro ⟨_,⟨k,rfl⟩,h⟩; dsimp only [splice] at h; split at h <;> grind
        · rintro (h|h)
          · exact ⟨u,⟨n,left u v⟩,h⟩
          · exact ⟨v,⟨0,right u v⟩,h⟩
      have eq s : (a i=s ∨ b i=s) ↔ c i=s ∨ d i=s := by rw [←seen,←seen,obs]
      have x := eq (a i); have y := eq (b i); have u := eq (c i); have v := eq (d i); grind
    have ordered i j (ord : i<j) (ni : a i≠b i) (nj : a j≠b j) :
        a i=c i ∧ b i=d i ∧ a j=c j ∧ b j=d j := by
      have eq u v : (∃ k,splice a b k i=u ∧ splice a b k j=v) ↔
          ∃ k,splice c d k i=u ∧ splice c d k j=v := by
        have convert (l r : Fin n → A) : (∃ k,splice l r k i=u ∧ splice l r k j=v) ↔
            ∃ w∈Set.range (splice l r),w i=u ∧ w j=v := by
          constructor
          · rintro ⟨k,h,g⟩; exact ⟨_,⟨k,rfl⟩,h,g⟩
          · rintro ⟨_,⟨k,rfl⟩,h,g⟩; exact ⟨k,h,g⟩
        rw [convert,convert,obs]
      simp only [corner ord] at eq
      have nod := eq (b i) (a j); have first := twin i; have second := twin j; grind
    by_cases one : ∀ i j,a i≠b i → a j≠b j → i=j
    · rw [tiny one] at obs; have mem : c∈({a,b} : Set (Fin n → A)) := obs ▸ ⟨n,left c d⟩
      rcases Set.mem_insert_iff.mp mem with h|h
      · left
        exact ⟨h.symm,funext fun i ↦ by have e := congrFun h i; rcases twin i with l|l <;> grind⟩
      · have e := Set.mem_singleton_iff.mp h; right
        exact ⟨funext fun i ↦ by
          have f := congrFun e i; rcases twin i with l|l <;> grind,e.symm,one⟩
    · push Not at one; obtain ⟨s,t,hs,ht,ne⟩ := one
      have each i : a i=c i ∧ b i=d i := by
        by_cases h : a i=b i
        · rcases twin i with z|z <;> grind
        · obtain ⟨j,nj,e⟩ : ∃ j,a j≠b j ∧ i≠j := by by_cases eq : i=s <;> grind
          rcases lt_or_gt_of_ne e with l|l
          · exact ⟨(ordered i j l h nj).1,(ordered i j l h nj).2.1⟩
          · exact (ordered j i l nj h).2.2
      exact .inl ⟨funext fun i ↦ (each i).1,funext fun i ↦ (each i).2⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl,one⟩)
    · rfl
    · rw [tiny one,tiny (fun i j h k ↦ one i j (Ne.symm h) (Ne.symm k)),Set.pair_comm]

end MathlibExt.InformationTheory.UnorderedBurstSpliceSupport
