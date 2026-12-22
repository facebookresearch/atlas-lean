/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Infix
import Mathlib.Tactic

/-! # Boundary information for finite-order factor spectra -/

@[expose] public section
namespace FactorDeck
open Finset

/-- **A factor count counts starts, so the empty pattern occurs at every gap.**
Overlapping occurrences at different positions are counted separately.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, contiguous factors and suffixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
factors and suffixes. Defined here. -/
def hits {A : Type*} [DecidableEq A] (p : List A) : List A → Nat
  | [] => if p=[] then 1 else 0
  | a::w => (if p <+: a::w then 1 else 0)+hits p w

/-- **A spectrum level compares all patterns of one fixed length.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, contiguous factors and suffixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
contiguous factors. Defined here. -/
def Level {A : Type*} [DecidableEq A] (u v : List A) (n : Nat) :=
  ∀ p : List A,p.length=n → hits p u=hits p v

private theorem boundary {A : Type*} [Fintype A] [DecidableEq A] (p w : List A) :
    hits p w=(if p <:+ w then 1 else 0)+∑ a : A,hits (p++[a]) w := by
  have partition (s : List A) : (if p <+: s then 1 else 0 : Nat)=
      (if p=s then 1 else 0)+(∑ a : A,if p++[a] <+: s then 1 else 0) := by
    by_cases pre : p <+: s
    · obtain ⟨t,rfl⟩ := pre; cases t with
      | nil =>
        have no (a : A) : ¬p++[a] <+: p := fun h => by have := h.length_le; simp at this
        simp [no]
      | cons b t => simp
    · have no (a : A) : ¬p++[a] <+: s := fun h => pre ((List.prefix_append p [a]).trans h)
      have diff : p≠s := fun eq => pre (eq ▸ List.prefix_refl _); simp [pre,no,diff]
  induction w with
  | nil => by_cases e : p=[] <;> simp [hits,e]
  | cons b w ih =>
    simp only [hits,sum_add_distrib]; rw [partition,ih]
    have eq : (p <:+ b::w) ↔ p=b::w ∨ p <:+ w := by rw [List.suffix_cons_iff]
    have terminal : (if p <:+ b::w then 1 else 0 : Nat)=
        (if p=b::w then 1 else 0)+(if p <:+ w then 1 else 0) := by
      by_cases h : p=b::w
      · subst p; have no : ¬b::w <:+ w := fun m => by have := m.length_le; simp at this
        simp [no]
      · simp only [eq,h,false_or,ite_false,zero_add]
    rw [terminal]; omega

/-- **One top factor level and a suffix of one fewer letters determine all smaller levels.**
Let both words over a finite alphabet have length at least $k+1$. Equal counts of
all length-$(k+1)$ factors extend to every level through $k+1$ exactly when the final
$k$ letters agree. Equality at the top two levels is already sufficient. At each level
the count is the sum over one-letter right extensions plus the possible terminal
occurrence. The empty factor convention includes the case $k=0$.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, contiguous factors and suffixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
contiguous factors and suffixes. Proved here. -/
theorem truncated {A : Type*} [Fintype A] [DecidableEq A] (u v : List A) (k : Nat)
    (hu : k + 1 ≤ u.length) (hv : k + 1 ≤ v.length) :
    (∀ p : List A,hits p u=(if p <:+ u then 1 else 0)+∑ a : A,hits (p++[a]) u) ∧
    (Level u v (k+1) → ((∀ j≤k+1,Level u v j) ↔ Level u v k) ∧
      (Level u v k ↔ u.drop (u.length-k)=v.drop (v.length-k))) := by
  constructor
  · exact fun _ => boundary ..
  · intro top
    have step {j} (h : Level u v (j+1)) (p : List A) (sz : p.length=j) :
        (hits p u=hits p v ↔ (p <:+ u ↔ p <:+ v)) := by
      rw [boundary p u,boundary p v]; have e := sum_congr (s₁:=univ) rfl
        (fun a _ => h (p++[a]) (by simp [sz])); rw [e]; split_ifs <;> simp_all
    let U := u.drop (u.length-k); let V := v.drop (v.length-k)
    have lenU : U.length=k := by dsimp [U]; simp; omega
    have lenV : V.length=k := by dsimp [V]; simp; omega
    have su : U <:+ u := List.drop_suffix ..; have sv : V <:+ v := List.drop_suffix ..
    have tail {p w : List A} {i} (m : p <:+ w) (le : i≤p.length) :
        p.drop (p.length-i)=w.drop (w.length-i) := by
      obtain ⟨s,rfl⟩ := m; rw [List.length_append,List.drop_append]
      have z : s.drop (s.length+p.length-i)=[] := List.drop_eq_nil_iff.mpr (by omega)
      rw [z,List.nil_append]; congr 1; omega
    have sameTail (lev : Level u v k) : U=V := by
      have mv := (step top U lenU).1 (lev U lenU) |>.1 su
      have e := tail mv (le_refl U.length); simpa [lenU,U,V] using e
    have suffixes (eq : U=V) (p : List A) (le : p.length≤k) : p <:+ u ↔ p <:+ v := by
      have cut {w : List A} (lim : k≤w.length) : p <:+ w ↔ p <:+ w.drop (w.length-k) := by
        constructor
        · intro m; obtain ⟨a,rfl⟩ := m; refine ⟨a.drop (a.length+p.length-k),?_⟩
          rw [List.length_append,List.drop_append_of_le_length (by omega)]
        · exact fun m => m.trans (List.drop_suffix ..)
      exact (cut (by omega : k≤u.length)).trans (by
        rw [show u.drop (u.length-k)=v.drop (v.length-k) from eq]
        exact (cut (by omega)).symm)
    have all' (eq : U=V) (j) (le : j≤k+1) : Level u v j := by
      induction d : k+1-j using Nat.strong_induction_on generalizing j with | ind d ih =>
        by_cases last : j=k+1; · exact last ▸ top
        intro p sz; have up := ih (k+1-(j+1)) (by omega) (j+1) (by omega) rfl
        exact (step up p sz).2 (suffixes eq p (by omega))
    exact ⟨⟨fun h => h k (by omega),fun h => all' (sameTail h)⟩,
      ⟨sameTail,fun h => all' h k (by omega)⟩⟩

end FactorDeck
