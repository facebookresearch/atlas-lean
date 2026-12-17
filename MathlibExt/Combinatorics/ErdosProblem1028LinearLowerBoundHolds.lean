/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1028.lean` (google-deepmind/formal-conjectures, commit
62f56e8e4dab933a720f649721875c478b0ecf1c):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Lattice.Nat
public import MathlibExt.Combinatorics.ErdosProblem1028ThetaGrowthHolds
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Asymptotics.Defs


/-!
# Erdős Problem 1028: the linear lower bound

States the eventual linear lower bound `linearLowerBound` on `H` (defined, with `imbalance`, in
`MathlibExt.Combinatorics.ErdosProblem1028ThetaGrowthHolds`) and proves it using signed degrees.
If every subset of a set `S` has imbalance at most `m`, the absolute signed degrees sum to at
most `4 m`, and each is at least `1` when `|S|` is even, so `|S| ≤ 4 m`; for odd `|S|` the
equality case `|S| = 4 m + 1` forces every degree to vanish, which is impossible when `m ≥ 2`.

Source: Erdos Problems #1028 (T. F. Bloom), accessed 2026-11-26,
https://www.erdosproblems.com/1028; formal-conjectures ErdosProblems/1028.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1028.lean.
-/

@[expose] public section

open Filter

namespace MathlibExt.Combinatorics.ErdosProblem1028Wanted

/-- **Linear lower bound on the minimal largest imbalance of a two-colouring, as a statement.**
For $n \ge 1$, let $H(n)$ be the minimum, over all colourings $f$ of the pairs $x < y$ of
$\{1,\dots,n\}$ with values $f(x,y) \in \{-1, 1\}$, of the largest imbalance
$\bigl|\sum_{x,y \in X,\ x<y} f(x,y)\bigr|$ of a subset $X \subseteq \{1,\dots,n\}$.
The statement is that $H(n) \ge n/4$ for all sufficiently large $n$. -/
def linearLowerBound : Prop :=
  ∀ᶠ n : ℕ in atTop, (n : ℝ) / 4 ≤ (H n : ℝ)

private def weight (f : ℕ → ℕ → ℤ) (x y : ℕ) : ℤ :=
  if x < y then f x y else if y < x then f y x else 0

private def degree (f : ℕ → ℕ → ℤ) (S : Finset ℕ) (x : ℕ) : ℤ :=
  ∑ y ∈ S, weight f x y

private def total (f : ℕ → ℕ → ℤ) (S : Finset ℕ) : ℤ :=
  ∑ x ∈ S, degree f S x

private lemma weight_self (f : ℕ → ℕ → ℤ) (x : ℕ) : weight f x x = 0 := by
  simp [weight]

private lemma weight_symm (f : ℕ → ℕ → ℤ) (x y : ℕ) :
    weight f x y = weight f y x := by
  unfold weight
  split_ifs <;> omega

private lemma weight_sign (f : ℕ → ℕ → ℤ)
    (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (x y : ℕ) (hxy : x ≠ y) :
    weight f x y = 1 ∨ weight f x y = -1 := by
  unfold weight
  split_ifs with h h' <;> first | exact hf _ _ | omega

private lemma degree_erase (f : ℕ → ℕ → ℤ) (S : Finset ℕ) (x y : ℕ)
    (hy : y ∈ S) : degree f (S.erase y) x = degree f S x - weight f x y := by
  exact Finset.sum_erase_eq_sub hy

private lemma degree_insert (f : ℕ → ℕ → ℤ) (S : Finset ℕ) (x y : ℕ)
    (hy : y ∉ S) : degree f (insert y S) x = weight f x y + degree f S x := by
  exact Finset.sum_insert hy

private lemma total_insert (f : ℕ → ℕ → ℤ) (S : Finset ℕ) (x : ℕ)
    (hx : x ∉ S) : total f (insert x S) = total f S + 2 * degree f S x := by
  simp only [total, Finset.sum_insert hx, degree_insert f S _ x hx, weight_self,
    zero_add, Finset.sum_add_distrib]
  have hs : ∑ y ∈ S, weight f y x = degree f S x := by
    apply Finset.sum_congr rfl
    intro y _
    exact weight_symm f y x
  rw [hs]
  ring

private lemma total_erase (f : ℕ → ℕ → ℤ) (S : Finset ℕ) (x : ℕ)
    (hx : x ∈ S) : total f (S.erase x) = total f S - 2 * degree f S x := by
  have h := total_insert f (S.erase x) x (Finset.notMem_erase x S)
  rw [Finset.insert_erase hx, degree_erase f S x x hx, weight_self, sub_zero] at h
  omega

private lemma total_eq (f : ℕ → ℕ → ℤ) (S : Finset ℕ) :
    total f S = 2 * ∑ x ∈ S, ∑ y ∈ S.filter (fun y => x < y), f x y := by
  have hw (x y : ℕ) : weight f x y =
      (if x < y then f x y else 0) + (if y < x then f y x else 0) := by
    unfold weight
    split_ifs <;> omega
  simp only [total, degree, hw, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => if y < x then f y x else 0)]
  simp only [← Finset.sum_filter]
  ring

private lemma total_bound (f : ℕ → ℕ → ℤ) (S : Finset ℕ) (m : ℕ)
    (hm : ∀ X ⊆ S, imbalance f X ≤ (m : ℤ)) (X : Finset ℕ) (hX : X ⊆ S) :
    -(2 * (m : ℤ)) ≤ total f X ∧ total f X ≤ 2 * (m : ℤ) := by
  have h := abs_le.mp (hm X hX)
  rw [total_eq]
  omega

private lemma degree_split (f : ℕ → ℕ → ℤ) (S P : Finset ℕ) (hP : P ⊆ S)
    (x : ℕ) : degree f S x = degree f P x + degree f (S \ P) x := by
  have h := Finset.sum_sdiff (f := fun y => weight f x y) hP
  dsimp only [degree]
  omega

private lemma degree_difference (f : ℕ → ℕ → ℤ) (S P : Finset ℕ) (hP : P ⊆ S) :
    (∑ x ∈ P, degree f S x) - (∑ x ∈ S \ P, degree f S x) =
      total f P - total f (S \ P) := by
  simp only [degree_split f S P hP, Finset.sum_add_distrib]
  have hcross : (∑ x ∈ P, degree f (S \ P) x) =
      ∑ x ∈ S \ P, degree f P x := by
    simp only [degree]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    exact weight_symm f y x
  rw [hcross]
  simp only [total]
  ring

private lemma absolute_degrees (f : ℕ → ℕ → ℤ) (S : Finset ℕ) :
    (∑ x ∈ S, |degree f S x|) =
      total f (S.filter (fun x => 0 ≤ degree f S x)) -
        total f (S \ S.filter (fun x => 0 ≤ degree f S x)) := by
  classical
  let P := S.filter (fun x => 0 ≤ degree f S x)
  rw [← degree_difference f S P (Finset.filter_subset _ _)]
  rw [← Finset.sum_sdiff (f := fun x => |degree f S x|)
    (Finset.filter_subset (fun x => 0 ≤ degree f S x) S)]
  have hp : (∑ x ∈ P, |degree f S x|) = ∑ x ∈ P, degree f S x := by
    apply Finset.sum_congr rfl
    intro x hx
    exact abs_of_nonneg (Finset.mem_filter.mp hx).2
  have hn : (∑ x ∈ S \ P, |degree f S x|) = -(∑ x ∈ S \ P, degree f S x) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    have h := Finset.mem_sdiff.mp hx
    have hd : degree f S x < 0 := by
      simpa only [P, Finset.mem_filter, h.1, true_and, not_le] using h.2
    exact abs_of_neg hd
  rw [hp, hn]
  omega

private lemma absolute_degrees_bound (f : ℕ → ℕ → ℤ) (S : Finset ℕ) (m : ℕ)
    (hm : ∀ X ⊆ S, imbalance f X ≤ (m : ℤ)) :
    (∑ x ∈ S, |degree f S x|) ≤ 4 * (m : ℤ) := by
  rw [absolute_degrees]
  have hp := total_bound f S m hm (S.filter (fun x => 0 ≤ degree f S x))
    (Finset.filter_subset _ _)
  have hn := total_bound f S m hm (S \ S.filter (fun x => 0 ≤ degree f S x))
    Finset.sdiff_subset
  omega

private lemma degree_mod (f : ℕ → ℕ → ℤ)
    (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (S : Finset ℕ) (x : ℕ)
    (hx : x ∈ S) : degree f S x % 2 = ((S.card : ℤ) - 1) % 2 := by
  have he := degree_erase f S x x hx
  rw [weight_self, sub_zero] at he
  rw [← he, degree, Finset.sum_int_mod]
  have hs : (∑ y ∈ S.erase x, weight f x y % 2) = ((S.erase x).card : ℤ) := by
    calc
      _ = ∑ y ∈ S.erase x, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro y hy
        have hsign := weight_sign f hf x y (by
          have := (Finset.mem_erase.mp hy).1
          omega)
        rcases hsign with h | h <;> rw [h] <;> decide
      _ = _ := by simp
  rw [hs]
  have hc := Finset.card_erase_add_one hx
  have hc' : ((S.erase x).card : ℤ) = (S.card : ℤ) - 1 := by omega
  rw [hc']

private lemma degree_abs_pos (f : ℕ → ℕ → ℤ)
    (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (S : Finset ℕ)
    (heven : (S.card : ℤ) % 2 = 0) (x : ℕ) (hx : x ∈ S) :
    1 ≤ |degree f S x| := by
  have hp := degree_mod f hf S x hx
  have h₁ := le_abs_self (degree f S x)
  have h₂ := neg_le_abs (degree f S x)
  omega

private lemma even_card_le (f : ℕ → ℕ → ℤ)
    (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (S : Finset ℕ) (m : ℕ)
    (hm : ∀ X ⊆ S, imbalance f X ≤ (m : ℤ))
    (heven : (S.card : ℤ) % 2 = 0) : (S.card : ℤ) ≤ 4 * (m : ℤ) := by
  have hl : (S.card : ℤ) ≤ ∑ x ∈ S, |degree f S x| := by
    calc
      _ = ∑ _x ∈ S, (1 : ℤ) := by simp
      _ ≤ _ := Finset.sum_le_sum (degree_abs_pos f hf S heven)
  have hu := absolute_degrees_bound f S m hm
  omega

private lemma saturated_degrees (f : ℕ → ℕ → ℤ)
    (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (S : Finset ℕ) (m : ℕ)
    (hm : ∀ X ⊆ S, imbalance f X ≤ (m : ℤ)) (hc : S.card = 4 * m) :
    ∀ x ∈ S, |degree f S x| = 1 := by
  have heven : (S.card : ℤ) % 2 = 0 := by simp [hc]; omega
  have hl := degree_abs_pos f hf S heven
  have hu := absolute_degrees_bound f S m hm
  have heq : (∑ _x ∈ S, (1 : ℤ)) = ∑ x ∈ S, |degree f S x| := by
    have hle := Finset.sum_le_sum hl
    have hc' : (S.card : ℤ) = 4 * (m : ℤ) := by exact_mod_cast hc
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hle ⊢
    omega
  have h := (Finset.sum_eq_sum_iff_of_le hl).mp heq
  intro x hx
  exact (h x hx).symm

private lemma saturated_partition (f : ℕ → ℕ → ℤ)
    (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (S : Finset ℕ) (m : ℕ)
    (hm : ∀ X ⊆ S, imbalance f X ≤ (m : ℤ)) (hc : S.card = 4 * m) :
    total f (S.filter (fun x => 0 ≤ degree f S x)) = 2 * (m : ℤ) ∧
      total f (S \ S.filter (fun x => 0 ≤ degree f S x)) = -(2 * (m : ℤ)) := by
  have hd := saturated_degrees f hf S m hm hc
  have hsum : (∑ x ∈ S, |degree f S x|) = 4 * (m : ℤ) := by
    calc
      _ = ∑ _x ∈ S, (1 : ℤ) := Finset.sum_congr rfl hd
      _ = (S.card : ℤ) := by simp
      _ = _ := by exact_mod_cast hc
  rw [absolute_degrees] at hsum
  have hp := total_bound f S m hm (S.filter (fun x => 0 ≤ degree f S x))
    (Finset.filter_subset _ _)
  have hn := total_bound f S m hm (S \ S.filter (fun x => 0 ≤ degree f S x))
    Finset.sdiff_subset
  omega

private lemma degree_constant (f : ℕ → ℕ → ℤ) (S : Finset ℕ) (x : ℕ)
    (c : ℤ) (hx : x ∈ S) (hw : ∀ y ∈ S, x ≠ y → weight f x y = c) :
    degree f S x = ((S.card : ℤ) - 1) * c := by
  have he := degree_erase f S x x hx
  rw [weight_self, sub_zero] at he
  rw [← he, degree]
  have hs : (∑ y ∈ S.erase x, weight f x y) = ((S.erase x).card : ℤ) * c := by
    calc
      _ = ∑ _y ∈ S.erase x, c := by
        apply Finset.sum_congr rfl
        intro y hy
        exact hw y (Finset.mem_of_mem_erase hy) (by
          have := (Finset.mem_erase.mp hy).1
          omega)
      _ = _ := by simp
  rw [hs]
  have hc := Finset.card_erase_add_one hx
  have hc' : ((S.erase x).card : ℤ) = (S.card : ℤ) - 1 := by omega
  rw [hc']

private lemma odd_saturation_zero (f : ℕ → ℕ → ℤ)
    (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (S : Finset ℕ) (m : ℕ)
    (hm : ∀ X ⊆ S, imbalance f X ≤ (m : ℤ)) (hc : S.card = 4 * m + 1)
    (hm₂ : 2 ≤ m) : ∀ x ∈ S, degree f S x = 0 := by
  have hdel (v : ℕ) (hv : v ∈ S) (x : ℕ) (hx : x ∈ S) (hxv : x ≠ v) :
      |degree f S x - weight f x v| = 1 := by
    have he : (S.erase v).card = 4 * m := by
      have := Finset.card_erase_add_one hv
      omega
    have hd := saturated_degrees f hf (S.erase v) m
      (fun X hX => hm X (hX.trans (Finset.erase_subset _ _))) he x
      (Finset.mem_erase.mpr ⟨hxv, hx⟩)
    simpa only [degree_erase f S x v hv] using hd
  intro x hx
  have hne : (S.erase x).Nonempty := by
    apply Finset.card_pos.mp
    have := Finset.card_erase_add_one hx
    omega
  obtain ⟨y, hy⟩ := hne
  have hxy : x ≠ y := by have := (Finset.mem_erase.mp hy).1; omega
  have h := abs_le.mp (le_of_eq (hdel y (Finset.mem_of_mem_erase hy) x hx hxy))
  have hw := weight_sign f hf x y hxy
  have hp := degree_mod f hf S x hx
  have hc' : (S.card : ℤ) = 4 * (m : ℤ) + 1 := by exact_mod_cast hc
  have hb : -2 ≤ degree f S x ∧ degree f S x ≤ 2 := by rcases hw with hw | hw <;> omega
  have heven : degree f S x % 2 = 0 := by rw [hc'] at hp; omega
  by_contra hz
  by_cases hpos : 0 < degree f S x
  · have hd : degree f S x = 2 := by omega
    have hall (v : ℕ) (hv : v ∈ S) (hxv : x ≠ v) : weight f x v = 1 := by
      have h := abs_le.mp (le_of_eq (hdel v hv x hx hxv))
      have hw := weight_sign f hf x v hxv
      rcases hw with hw | hw <;> omega
    have hs := degree_constant f S x 1 hx hall
    omega
  · have hd : degree f S x = -2 := by omega
    have hall (v : ℕ) (hv : v ∈ S) (hxv : x ≠ v) : weight f x v = -1 := by
      have h := abs_le.mp (le_of_eq (hdel v hv x hx hxv))
      have hw := weight_sign f hf x v hxv
      rcases hw with hw | hw <;> omega
    have hs := degree_constant f S x (-1) hx hall
    omega

private lemma positive_extremum_degrees (f : ℕ → ℕ → ℤ)
    (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (S P : Finset ℕ) (m : ℕ)
    (hm : ∀ X ⊆ S, imbalance f X ≤ (m : ℤ)) (hP : P ⊆ S)
    (hc : P.card = 2 * m) (ht : total f P = 2 * (m : ℤ)) :
    ∀ x ∈ P, degree f P x = 1 := by
  have hl (x : ℕ) (hx : x ∈ P) : 1 ≤ degree f P x := by
    have hb := (total_bound f S m hm (P.erase x)
      ((Finset.erase_subset _ _).trans hP)).2
    rw [total_erase f P x hx, ht] at hb
    have hp := degree_mod f hf P x hx
    have hc' : (P.card : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hc
    omega
  have heq : (∑ _x ∈ P, (1 : ℤ)) = ∑ x ∈ P, degree f P x := by
    calc
      _ = (P.card : ℤ) := by simp
      _ = 2 * (m : ℤ) := by exact_mod_cast hc
      _ = _ := ht.symm
  have h := (Finset.sum_eq_sum_iff_of_le hl).mp heq
  intro x hx
  exact (h x hx).symm

private lemma odd_saturation_impossible (f : ℕ → ℕ → ℤ)
    (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (S : Finset ℕ) (m : ℕ)
    (hm : ∀ X ⊆ S, imbalance f X ≤ (m : ℤ)) (hc : S.card = 4 * m + 1)
    (hm₂ : 2 ≤ m) : False := by
  classical
  have hzero := odd_saturation_zero f hf S m hm hc hm₂
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  let E := S.erase v
  let P := E.filter (fun x => 0 ≤ degree f E x)
  let N := E \ P
  have hES : E ⊆ S := Finset.erase_subset _ _
  have hPE : P ⊆ E := Finset.filter_subset _ _
  have hPS : P ⊆ S := hPE.trans hES
  have hNS : N ⊆ S := Finset.sdiff_subset.trans hES
  have hE : E.card = 4 * m := by
    change (S.erase v).card = 4 * m
    have := Finset.card_erase_add_one hv
    omega
  have hbound : ∀ X ⊆ E, imbalance f X ≤ (m : ℤ) := fun X hX => hm X (hX.trans hES)
  have hpart := saturated_partition f hf E m hbound hE
  change total f P = 2 * (m : ℤ) ∧ total f N = -(2 * (m : ℤ)) at hpart
  obtain ⟨hTP, hTN⟩ := hpart
  have hsignP (x : ℕ) (hx : x ∈ P) : weight f x v = -1 := by
    have hxE := hPE hx
    have hxv : x ≠ v := (Finset.mem_erase.mp hxE).1
    have hd := degree_erase f S x v hv
    change degree f E x = degree f S x - weight f x v at hd
    have hz := hzero x (hPS hx)
    have hp := (Finset.mem_filter.mp hx).2
    have hw := weight_sign f hf x v hxv
    rcases hw with hw | hw <;> omega
  have hsignN (x : ℕ) (hx : x ∈ N) : weight f x v = 1 := by
    have hxE := (Finset.mem_sdiff.mp hx).1
    have hxv : x ≠ v := (Finset.mem_erase.mp hxE).1
    have hd := degree_erase f S x v hv
    change degree f E x = degree f S x - weight f x v at hd
    have hz := hzero x (hNS hx)
    have hp : ¬ 0 ≤ degree f E x := by
      intro h
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxE, h⟩)
    have hw := weight_sign f hf x v hxv
    rcases hw with hw | hw <;> omega
  have hPv : degree f P v = -(P.card : ℤ) := by
    calc
      _ = ∑ _x ∈ P, (-1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [weight_symm f v x, hsignP x hx]
      _ = _ := by simp
  have hNv : degree f N v = (N.card : ℤ) := by
    calc
      _ = ∑ _x ∈ N, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [weight_symm f v x, hsignN x hx]
      _ = _ := by simp
  have hvzero : degree f E v = 0 := by
    rw [degree_erase f S v v hv, weight_self, hzero v hv]
    rfl
  have hsplit := degree_split f E P hPE v
  change degree f E v = degree f P v + degree f N v at hsplit
  rw [hvzero, hPv, hNv] at hsplit
  have hcards := Finset.sum_sdiff (f := fun _x => (1 : ℤ)) hPE
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hcards
  change (N.card : ℤ) + (P.card : ℤ) = (E.card : ℤ) at hcards
  have hE' : (E.card : ℤ) = 4 * (m : ℤ) := by exact_mod_cast hE
  have hPc : P.card = 2 * m := by omega
  have hpos := positive_extremum_degrees f hf S P m hm hPS hPc hTP
  have hNzero (x : ℕ) (hx : x ∈ P) : degree f N x = 0 := by
    have hd := degree_erase f S x v hv
    change degree f E x = degree f S x - weight f x v at hd
    have hz := hzero x (hPS hx)
    have hs := hsignP x hx
    have hp := hpos x hx
    have hsp := degree_split f E P hPE x
    change degree f E x = degree f P x + degree f N x at hsp
    omega
  have hcomplete (x : ℕ) (hx : x ∈ P) (y : ℕ) (hy : y ∈ P)
      (hxy : x ≠ y) : weight f x y = 1 := by
    rcases weight_sign f hf x y hxy with h | h
    · exact h
    · have hxN : x ∉ N := fun h => (Finset.mem_sdiff.mp h).2 hx
      have hyN : y ∉ N := fun h => (Finset.mem_sdiff.mp h).2 hy
      have hxI : x ∉ insert y N := by simpa only [Finset.mem_insert, not_or] using ⟨hxy, hxN⟩
      have hI : insert x (insert y N) ⊆ S :=
        Finset.insert_subset_iff.mpr ⟨hPS hx, Finset.insert_subset_iff.mpr ⟨hPS hy, hNS⟩⟩
      have ht := total_insert f (insert y N) x hxI
      rw [total_insert f N y hyN, degree_insert f N x y hyN,
        hNzero x hx, hNzero y hy, h, hTN] at ht
      have hb := (total_bound f S m hm (insert x (insert y N)) hI).1
      omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  have hd := degree_constant f P x 1 hx (hcomplete x hx)
  have hp := hpos x hx
  omega

private lemma large_card_le (f : ℕ → ℕ → ℤ)
    (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (S : Finset ℕ) (m : ℕ)
    (hm : ∀ X ⊆ S, imbalance f X ≤ (m : ℤ)) (hS : 6 ≤ S.card) :
    (S.card : ℤ) ≤ 4 * (m : ℤ) := by
  by_cases heven : (S.card : ℤ) % 2 = 0
  · exact even_card_le f hf S m hm heven
  · obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have he := Finset.card_erase_add_one hv
    have he' : ((S.erase v).card : ℤ) + 1 = (S.card : ℤ) := by exact_mod_cast he
    have hEeven : ((S.erase v).card : ℤ) % 2 = 0 := by omega
    have hle := even_card_le f hf (S.erase v) m
      (fun X hX => hm X (hX.trans (Finset.erase_subset _ _))) hEeven
    by_contra h
    have hc : S.card = 4 * m + 1 := by omega
    have hm₂ : 2 ≤ m := by omega
    exact odd_saturation_impossible f hf S m hm hc hm₂

private lemma admissible_nonempty (S : Finset ℕ) :
    {m : ℕ | ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
      ∀ X ⊆ S, imbalance f X ≤ (m : ℤ)}.Nonempty := by
  refine ⟨S.card * S.card, (fun _ _ => 1), (fun _ _ => Or.inl rfl), ?_⟩
  intro X hX
  have hnonneg : 0 ≤ ∑ x ∈ X, ((X.filter (fun y => x < y)).card : ℤ) :=
    Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _)
  simp only [imbalance, Finset.sum_const, nsmul_eq_mul, mul_one, abs_of_nonneg hnonneg]
  calc
    _ ≤ ∑ _x ∈ X, (X.card : ℤ) := by
      apply Finset.sum_le_sum
      intro x _
      exact_mod_cast Finset.card_filter_le X (fun y => x < y)
    _ = (X.card : ℤ) * (X.card : ℤ) := by simp
    _ ≤ (S.card : ℤ) * (S.card : ℤ) :=
      mul_self_le_mul_self (Int.natCast_nonneg _) (by exact_mod_cast Finset.card_le_card hX)
    _ = _ := by simp

/--
For $n \ge 1$, a colouring of the pairs of $\{1,\dots,n\}$ is a function $f$ giving each pair
$x < y$ a value $f(x,y) \in \{-1, 1\}$; the imbalance of a set $X \subseteq \{1,\dots,n\}$ under $f$
is $\bigl|\sum_{x,y \in X,\ x<y} f(x,y)\bigr|$. Let $H(n)$ be the minimum, over all colourings $f$,
of the largest imbalance of a subset $X \subseteq \{1,\dots,n\}$. Then $n/4 \le H(n)$ for all
sufficiently large $n$.

Source: this follows from the lower bound $c\,n^{3/2} \le H(n)$ for all sufficiently large $n$ of P.
Erdős and J. Spencer, Imbalances in k-colorations, Networks 1 (1971/72), no. 4, 379–385,
doi:10.1002/net.3230010407, Section 1 and its Theorem (the case k = 2); T. F. Bloom, Erdős Problems,
Problem #1028, https://www.erdosproblems.com/1028; formal-conjectures ErdosProblems/1028.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1028.lean.
-/
public theorem linearLowerBound_holds : linearLowerBound := by
  filter_upwards [eventually_ge_atTop 6] with n hn
  have hmem := Nat.sInf_mem (admissible_nonempty (Finset.Icc 1 n))
  change ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
    ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (H n : ℤ) at hmem
  obtain ⟨f, hf, hm⟩ := hmem
  have hc : (Finset.Icc 1 n).card = n := by simp
  have hle := large_card_le f hf (Finset.Icc 1 n) (H n) hm (by omega)
  rw [hc] at hle
  have hreal : (n : ℝ) ≤ 4 * (H n : ℝ) := by exact_mod_cast hle
  linarith

end MathlibExt.Combinatorics.ErdosProblem1028Wanted
