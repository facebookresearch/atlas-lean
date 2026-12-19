/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace InformationTheory

private def ticks (x : ℕ → ℤ) (i : ℕ) := ∑ j ∈ Finset.range i,x j
private def bit (x : ℤ) := x=0 ∨ x=1
private def level (h t : ℤ) : ℤ := if h≤t then 1 else 0
private def liftCuts (T : Finset ℤ) (v : ℤ) := ∑ h ∈ T,level h v

private theorem step_cut (u v : ℤ) (h : u - 1 ≤ v ∧ v ≤ u + 1) (T : Finset ℤ) :
    liftCuts T v-liftCuts T u=if max u v∈T then v-u else 0 := by
  classical
  have next (t : ℤ) : liftCuts T (t+1)-liftCuts T t=if t+1∈T then 1 else 0 := by
    dsimp [liftCuts]; rw [← Finset.sum_sub_distrib]
    have one (s : ℤ) : level s (t+1)-level s t=if s=t+1 then 1 else 0 := by
      dsimp [level]; split_ifs <;> omega
    simp_rw [one]; simp
  rcases lt_trichotomy u v with lt|eq|gt
  · have E : v=u+1 := by omega
    rw [max_eq_right lt.le,E,next]; simp
  · subst v; simp
  · have E : u=v+1 := by omega
    rw [max_eq_left gt.le,E]; have e := next v; split_ifs at * <;> omega

private theorem prefix_shift (x y K : ℕ → ℤ) (n : ℕ)
    (step : ∀ i < n, y i = x i + K (i + 1) - K i) (j : ℕ) (hj : j ≤ n) :
    ticks y j=ticks x j+K j-K 0 := by
  induction j with
  | zero => simp [ticks]
  | succ k ih =>
    have h : k<n := by omega
    change (∑ i ∈ Finset.range (k+1),y i)=(_ : ℤ)
    simp only [ticks,Finset.sum_range_succ] at ih ⊢; rw [ih h.le,step k h]; ring

/-- **Two-color certificates for interval-count rivals at a marked cell.**
Fix a binary tape of length `n`, any menu of intervals specified by their prefix endpoints, a
marked cell, natural-number edit prices and a natural-number budget. A rival is a binary tape of
length `n` with the same number of ones as the reference on every audited interval; its price is
the total price of the cells where it differs from the reference. A rival that flips the marked
cell and fits the budget exists exactly when the prefix endpoints can be colored zero or one so
that every audited interval has equal endpoint colors. Across a color change the reference bit
must allow the signed unit increment; the marked cell must change color, and the total price of
the color changes must fit the budget.

Moreover, compare any rival with the reference. At each cell label their edit by the higher of
the prefix-count differences immediately before and after it. Keeping the rival bits just at a
chosen finite set of such levels, and the reference bits elsewhere, again gives a rival: every
audited interval reading is preserved.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, §23.3.1, Remark 23.2(1), p. 451, for the zero-error ambiguity criterion.
Proved here: layerwise splicing of interval-count rivals and a priced marked-cell certificate.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem binary_window_level_switch_distance (n i₀ : ℕ) (inside : i₀ < n) (x : ℕ → ℤ)
    (binary : ∀ i < n, x i = 0 ∨ x i = 1) (E : ℕ → ℕ → Prop) (c : ℕ → ℕ) (B : ℕ) :
    let P := fun (f : ℕ → ℤ) k => ∑ i ∈ Finset.range k,f i
    let fits := fun y => (∀ i<n,y i=0 ∨ y i=1) ∧ ∀ l r,l≤r → r≤n → E l r →
      P y r-P y l=P x r-P x l
    let cost := fun y => ∑ i ∈ Finset.range n,if x i=(y i : ℤ) then 0 else c i
    (∀ y,fits y → ∀ T : Finset ℤ,
      fits (fun i => if max (P y i-P x i) (P y (i+1)-P x (i+1))∈T then y i else x i)) ∧
    ((∃ y,fits y ∧ y i₀≠x i₀ ∧ cost y≤B) ↔ ∃ k : ℕ → ℤ,(∀ j≤n,k j=0 ∨ k j=1) ∧
      (∀ l r,l≤r → r≤n → E l r → k l=k r) ∧ (∀ i<n,x i+k (i+1)-k i∈({0,1} : Set ℤ)) ∧
      k i₀≠k (i₀+1) ∧ (∑ i ∈ Finset.range n,if k i=k (i+1) then 0 else c i)≤B) := by
  classical
  let fits := fun (y : ℕ → ℤ) => (∀ i<n,bit (y i)) ∧ ∀ l r,l≤r → r≤n → E l r →
    ticks y r-ticks y l=ticks x r-ticks x l
  let D := fun (y : ℕ → ℤ) j => ticks y j-ticks x j
  have diff (y : ℕ → ℤ) (i : ℕ) : D y (i+1)-D y i=y i-x i := by
    simp only [D,ticks,Finset.sum_range_succ]; ring
  have bounds (y : ℕ → ℤ) (f : fits y) (i : ℕ) (hi : i<n) :
      D y i-1≤D y (i+1) ∧ D y (i+1)≤D y i+1 := by
    have d := diff y i; rcases binary i hi with e|e <;> rcases f.1 i hi with j|j <;> omega
  have splice (y : ℕ → ℤ) (f : fits y) (T : Finset ℤ) :
      fits (fun i => if max (D y i) (D y (i+1))∈T then y i else x i) := by
    let K := fun j => liftCuts T (D y j)
    let v := fun i => if max (D y i) (D y (i+1))∈T then y i else x i
    have change' (i : ℕ) (hi : i<n) : v i=x i+K (i+1)-K i := by
      have sc := step_cut _ _ (bounds y f i hi) T; rw [diff] at sc
      dsimp [v,K]; split_ifs at * <;> omega
    refine ⟨fun i hi => by dsimp only; split_ifs <;> first | exact f.1 i hi | exact binary i hi,?_⟩
    intro l r lr rn ed; have m := f.2 l r lr rn ed
    have k : D y r=D y l := by dsimp [D]; omega
    change ticks v r-ticks v l=_; rw [prefix_shift x v K n change' r rn,
      prefix_shift x v K n change' l (lr.trans rn)]; dsimp only [K]; rw [k]; ring
  refine ⟨splice,⟨?_,?_⟩⟩
  · rintro ⟨y,fy,ne,price⟩; change fits y at fy
    let a := max (D y i₀) (D y (i₀+1)); let k := fun j => level a (D y j)
    have sc (i : ℕ) (hi : i<n) : k (i+1)-k i=if max (D y i) (D y (i+1))=a then y i-x i else 0 := by
      simpa [k,liftCuts,diff] using step_cut _ _ (bounds y fy i hi) {a}
    refine ⟨k,fun j _ => by dsimp [k,level]; split_ifs <;> simp,?_,?_,?_,?_⟩
    · intro l r lr rn ed; have e := fy.2 l r lr rn ed
      exact congrArg (level a) (by dsimp [D]; omega)
    · intro i hi; have s := sc i hi; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      split_ifs at s <;> rcases fy.1 i hi with u|u <;> rcases binary i hi with v|v <;> omega
    · have e := sc i₀ inside; simp only [a,ite_true] at e; omega
    · refine le_trans (Finset.sum_le_sum fun i hi => ?_) price
      have s := sc i (Finset.mem_range.mp hi); split_ifs at * <;> omega
  · rintro ⟨k,_,edges,bits,mark,price⟩; let y := fun i => x i+k (i+1)-k i
    have calc' := prefix_shift x y k n (fun _ _ => rfl)
    refine ⟨y,⟨fun i hi => by simpa [y] using bits i hi,?_⟩,by dsimp [y]; omega,?_⟩
    · intro l r lr rn ed; change ticks y r-ticks y l=_; rw [calc' r rn,calc' l (lr.trans rn),
        edges l r lr rn ed]; dsimp [ticks]; ring
    · convert price using 1; apply Finset.sum_congr rfl; intro i _; dsimp [y]; split_ifs <;> omega

end InformationTheory
