/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ImprovedExpanderDistance
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum

/-! # Four-bit repetition code with the six pair checks -/

open Finset Cslib.CodingTheory

namespace ImprovedExpanderDistanceTest

private abbrev V := Fin 4 ⊕ Fin 6
private def L : Finset V := univ.map Function.Embedding.inl
private def R : Finset V := univ.map Function.Embedding.inr
private def endpoints : Fin 6 → Fin 4 × Fin 4 := ![(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]
private def incident : V → V → Prop
  | .inl x, .inr e => x = (endpoints e).1 ∨ x = (endpoints e).2
  | _, _ => False
private instance : DecidableRel incident := by
  rintro (x | x) (y | y) <;> unfold incident <;> infer_instance
private def G := SimpleGraph.fromRel incident
private instance : DecidableRel G.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (incident u v ∨ incident v u)))

private lemma bip : G.IsBipartiteWith (L : Set V) (R : Set V) := by
  constructor
  · rw [Set.disjoint_left]
    exact fun {v} => (by decide : ∀ v : V, v ∈ L → v ∉ R) v
  · exact fun {x y} => (by decide : ∀ x y, G.Adj x y → x ∈ L ∧ y ∈ R ∨ x ∈ R ∧ y ∈ L) x y

private lemma deg : ∀ x ∈ L, G.degree x = 3 := by decide +kernel
private abbrev nbr (T : Finset V) := R.filter fun v ↦ 0 < (T.bipartiteBelow G.Adj v).card

-- Expansion only through size two gives distance four, not merely distance at least three.
example : 4 ≤ (expanderCode G L R).minDist := by
  have counts : ∀ T ∈ L.powerset, T.card ≤ 2 → 5*T.card ≤ 2*(nbr T).card := by decide +kernel
  have h := expanderCode_minDist_ge_two_mul G L R bip (c := 3) (by decide) deg (k := 2)
    (ε := 1/6) (by norm_num) (fun T hTL _ ht ↦ by
      have h : 5*(T.card : ℝ) ≤ 2*(nbr T).card := by exact_mod_cast counts T (mem_powerset.mpr hTL) ht
      change (3 : ℝ) * (1 - 1/6) * T.card ≤ (nbr T).card
      linarith)
  norm_num at h
  have hr : ⌈(10/3 : ℝ)⌉₊ = 4 := (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)
  simpa only [hr, Nat.cast_ofNat] using h

-- At threshold three with ε=1/3 the real lower bound equals four. Equality is possible.
example : (expanderCode G L R).minDist = 4 := by
  have counts : ∀ T ∈ L.powerset, T.card ≤ 3 → 2*T.card ≤ (nbr T).card := by decide +kernel
  apply le_antisymm
  · let x : ↥L → ZMod 2 := fun _ ↦ 1
    have hx : x ∈ expanderCode G L R := by rw [mem_expanderCode_iff]; decide +kernel
    have h₀ : x ≠ 0 := by decide +kernel
    have hw : hammingNorm x = 4 := by decide +kernel
    rw [LinearCode.minDist_eq_minWeight]
    simpa only [hw, Nat.cast_ofNat] using LinearCode.minWeight_le hx h₀
  · have h := expanderCode_minDist_ge_two_mul G L R bip (c := 3) (by decide) deg (k := 3)
      (ε := 1/3) (by norm_num) (fun T hTL _ ht ↦ by
        have h : 2*(T.card : ℝ) ≤ (nbr T).card := by exact_mod_cast counts T (mem_powerset.mpr hTL) ht
        change (3 : ℝ) * (1 - 1/3) * T.card ≤ (nbr T).card
        linarith)
    norm_num at h
    exact h

end ImprovedExpanderDistanceTest
