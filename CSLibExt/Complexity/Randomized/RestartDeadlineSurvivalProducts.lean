/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Survival products under a hard restart deadline -/

@[expose] public section
namespace DeadlineRestart
open Finset

/-- **The table minimizes deadline failure, with idling always available.**
The first argument after the failure profile is a bound on the number of attempts;
the second is the available time. A failed cutoff consumes its full duration and
leaves a fresh independent call.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machine transitions, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives probabilistic
computations. Defined here. -/
def best (menu : Finset Nat) (failure : Nat → Rat) : Nat → Nat → Rat
  | 0,_ => 1
  | k+1,b =>
    let S := (menu.filter (· ≤ b)).image (fun d => failure d*best menu failure k (b-d))
    (insert 1 S).min' (insert_nonempty ..)

/-- **The best hard-deadline success probability is one minus a minimum survival product.**
Cutoffs from a finite menu spend positive integral time and each has a failure chance
between zero and one. A schedule fits if the sum of its cutoffs is within budget.
The minimum product is attained, and mixing schedules cannot lower it. If every
cutoff of duration $d$ has failure chance at least $z^d$ for $0\le z\le1$, then
$z^b$ is a lower bound at budget $b$. A cutoff attaining the rate bound makes it
sharp at every multiple of its duration, including the zero budget.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machine transitions, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives random transitions. The
restart model is specified here. Proved here. -/
theorem deadline (M : Finset Nat) (f : Nat → Rat) (pos : ∀ d ∈ M, 0 < d)
    (prob : ∀ d ∈ M, f d ∈ Set.Icc 0 1) :
    let ok := fun (b : Nat) (s : List Nat) => (∀ d ∈ s,d ∈ M) ∧ s.sum≤b
    let risk := fun s : List Nat => (s.map f).prod
    let v := fun b => best M f b b
    (∀ b,IsLeast {x | ∃ s,ok b s ∧ risk s=x} (v b)) ∧
    (∀ {I : Type} (A : Finset I) (p : I → Rat) (s : I → List Nat) b,
      (∀ i ∈ A,0≤p i ∧ ok b (s i)) → (∑ i ∈ A,p i)=1 → v b≤∑ i ∈ A,p i*risk (s i)) ∧
    ∀ z ∈ Set.Icc (0:Rat) 1,(∀ d ∈ M,z^d≤f d) → (∀ b,z^b≤v b) ∧
      ∀ d ∈ M,f d=z^d → ∀ j,v (j*d)=z^(j*d) := by
  classical
  intro ok risk v
  have dyn (k b) : IsLeast {x | ∃ s : List Nat,s.length≤k ∧ ok b s ∧ risk s=x} (best M f k b) := by
    induction k generalizing b with
    | zero => refine ⟨⟨[],by simp,⟨by simp,by simp⟩,rfl⟩,?_⟩; rintro _ ⟨s,le,_,rfl⟩
              have e : s=[] := by simpa using le
              subst s; exact le_rfl
    | succ k ih =>
      let S := (M.filter (· ≤ b)).image (fun d => f d*best M f k (b-d))
      have attainable {x : Rat} (h : x ∈ insert 1 S) :
          ∃ s : List Nat,s.length≤k+1 ∧ ok b s ∧ risk s=x := by
        rcases mem_insert.mp h with rfl|m; · exact ⟨[],by simp,⟨by simp,by simp⟩,rfl⟩
        obtain ⟨d,dm,rfl⟩ := mem_image.mp m; obtain ⟨inM,lim⟩ := mem_filter.mp dm
        obtain ⟨s,sl,⟨valid,tm⟩,eq⟩ := (ih (b-d)).1
        exact ⟨d::s,by simp; omega,⟨by simpa using And.intro inM valid,by simp; omega⟩,
          by change f d*risk s=_; rw [eq]⟩
      refine ⟨attainable (min'_mem _ _),?_⟩; rintro _ ⟨s,le,good,rfl⟩; cases s with
      | nil => exact min'_le _ 1 (mem_insert_self ..)
      | cons d s => obtain ⟨al,tm⟩ := good; have dm := al d (by simp)
                    simp only [List.sum_cons] at tm
                    have sl : s.length≤k := Nat.succ_le_succ_iff.mp le
                    have ls : ok (b-d) s := ⟨fun x xm => al x (by simp [xm]),by omega⟩
                    have lb := (ih (b-d)).2 ⟨s,sl,ls,rfl⟩
                    apply le_trans (min'_le (insert 1 S) _ (mem_insert_of_mem (mem_image_of_mem _
                      (mem_filter.mpr ⟨dm,by omega⟩))))
                    exact mul_le_mul_of_nonneg_left lb (prob _ dm).1
  have length {s : List Nat} (h : ∀ d ∈ s,d ∈ M) : s.length≤s.sum := by
    induction s with
    | nil => rfl
    | cons d s ih => have z := pos d (h d (by simp)); have t := ih (fun x m => h x (by simp [m]))
                     simp; omega
  have opt (b) : IsLeast {x | ∃ s,ok b s ∧ risk s=x} (v b) := by
    obtain ⟨s,_,good,eq⟩ := (dyn b b).1
    exact ⟨⟨s,good,eq⟩,fun _ ⟨t,h,e⟩ => (dyn b b).2 ⟨t,(length h.1).trans h.2,h,e⟩⟩
  refine ⟨opt,?_,?_⟩
  · intro I A p s b data norm; calc
      v b = (∑ i ∈ A,p i)*v b := by rw [norm,one_mul]
      _ = ∑ i ∈ A,p i*v b := sum_mul ..
      _ ≤ _ := sum_le_sum (fun i im =>
        mul_le_mul_of_nonneg_left ((opt b).2 ⟨_,(data i im).2,rfl⟩) (data i im).1)
  · intro z zz rate
    have one (s : List Nat) (h : ∀ d ∈ s,d ∈ M) : z^s.sum≤risk s := by
      induction s with
      | nil => simp [risk]
      | cons d s ih => have dm := h d (by simp); rw [List.sum_cons,pow_add]
                       exact mul_le_mul (rate _ dm) (ih (fun x m => h x (by simp [m])))
                         (pow_nonneg zz.1 _) (prob _ dm).1
    have lower (b) : z^b≤v b := by
      obtain ⟨s,⟨mem,le⟩,e⟩ := (opt b).1; rw [←e]
      exact (pow_le_pow_of_le_one zz.1 zz.2 le).trans (one s mem)
    refine ⟨lower,?_⟩; intro d dm eq j; apply le_antisymm _ (lower _)
    have good : ok (j*d) (List.replicate j d) := ⟨by simp [dm],by simp [List.sum_replicate]⟩
    have e := (opt (j*d)).2 ⟨_,good,rfl⟩; simpa [risk,eq,pow_mul,Nat.mul_comm] using e

end DeadlineRestart
