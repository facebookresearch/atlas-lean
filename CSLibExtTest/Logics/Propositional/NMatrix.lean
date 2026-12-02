/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Propositional.NMatrix

/-! # Tests for nondeterministic logical matrices -/

namespace Cslib.Logic.NMatrix

private inductive Symbol : ℕ → Type
  | top : Symbol 0
  | loose : Symbol 1
  | agree : Symbol 2

private def matrix : NMatrix Symbol Bool where
  values_nonempty := ⟨false⟩
  designated := {true}
  outputs := fun s xs => match s with
    | .top => {true}
    | .loose => Set.univ
    | .agree => {xs 0 == xs 1}
  outputs_nonempty := by
    intro n s xs
    cases s with
    | top => exact ⟨true, rfl⟩
    | loose => exact ⟨true, trivial⟩
    | agree => exact ⟨xs 0 == xs 1, rfl⟩

private abbrev F := Formula Symbol ℕ

private def looseFormula : F := .func Symbol.loose fun _ => .var 0
private def repeatFormula : F := .func Symbol.agree fun _ => looseFormula
private def topFormula : F := .func Symbol.top Fin.elim0

-- Each occurrence of `looseFormula` may be assigned either value, but not independently.
example : matrix.Entails ∅ repeatFormula := by
  intro f hf _
  have h := hf Symbol.agree (fun _ => looseFormula)
  simpa [matrix, repeatFormula] using h

-- Nullary connectives have an empty argument tuple, not a variable argument.
example : matrix.Entails ∅ topFormula := by
  intro f hf _
  exact hf Symbol.top Fin.elim0

example : matrix.HasTheorem ℕ := ⟨repeatFormula, by
  intro f hf _
  simpa [matrix, repeatFormula] using hf Symbol.agree (fun _ => looseFormula)⟩

example (x : ℕ → Bool) : ∃ f : F → Bool, matrix.IsValuation f ∧ ∀ i, f (.var i) = x i :=
  matrix.exists_valuation x

example : ¬ matrix.Entails ∅ (.var 0 : F) := by
  intro h
  obtain ⟨f, hf, hv⟩ := matrix.exists_valuation (fun _ : ℕ => false)
  have hn := h f hf (by simp)
  rw [hv] at hn
  exact Bool.noConfusion (Set.mem_singleton_iff.mp hn)

example : ¬ matrix.Deterministic := by
  intro h
  obtain ⟨b, hb⟩ := h Symbol.loose (fun _ => false)
  have h₁ : true ∈ ({b} : Set Bool) := by rw [← hb]; trivial
  have h₂ : false ∈ ({b} : Set Bool) := by rw [← hb]; trivial
  exact Bool.noConfusion ((Set.mem_singleton_iff.mp h₁).trans (Set.mem_singleton_iff.mp h₂).symm)

private inductive Binary : ℕ → Type
  | connective : Binary 2

private def binaryMatrix (op : Bool → Bool → Bool) : NMatrix Binary Bool where
  values_nonempty := ⟨false⟩
  designated := {true}
  outputs s xs := match s with
    | .connective => {op (xs 0) (xs 1)}
  outputs_nonempty := by
    intro n s xs
    cases s
    exact ⟨op (xs 0) (xs 1), rfl⟩

private theorem binary_app {α : Type*} {op : Bool → Bool → Bool} {f : Formula Binary α → Bool}
    (hf : (binaryMatrix op).IsValuation f) (xs : Fin 2 → Formula Binary α) :
    f (.func Binary.connective xs) = op (f (xs 0)) (f (xs 1)) :=
  Set.mem_singleton_iff.mp (hf Binary.connective xs)

private theorem unit_value {op : Bool → Bool → Bool} (h : ∀ b, op b b = b)
    {f : Formula Binary Unit → Bool} (hf : (binaryMatrix op).IsValuation f)
    (q : Formula Binary Unit) : f q = f (.var ()) := by
  induction q with
  | var i => cases i; rfl
  | func s xs ih =>
    cases s
    rw [binary_app hf, ih 0, ih 1, h]

private theorem unit_entails_iff {op : Bool → Bool → Bool} (h : ∀ b, op b b = b)
    (Γ : Set (Formula Binary Unit)) (q : Formula Binary Unit) :
    (binaryMatrix op).Entails Γ q ↔ Γ.Nonempty := by
  constructor
  · intro hn
    by_contra hΓ
    obtain ⟨f, hf, hv⟩ := (binaryMatrix op).exists_valuation (fun _ : Unit => false)
    have hd := hn f hf (fun p hp => (hΓ ⟨p, hp⟩).elim)
    rw [unit_value h hf q, hv ()] at hd
    exact Bool.false_ne_true (Set.mem_singleton_iff.mp hd)
  · rintro ⟨p, hp⟩ f hf hΓ
    rw [unit_value h hf q, ← unit_value h hf p]
    exact hΓ p hp

private def conjunction : NMatrix Binary Bool := binaryMatrix (· && ·)
private def disjunction : NMatrix Binary Bool := binaryMatrix (· || ·)

-- With one variable, both connectives are idempotent and every formula has that variable's value.
example : conjunction.Equivalent disjunction Unit := by
  intro Γ q
  exact (unit_entails_iff (op := (· && ·)) (by intro b; cases b <;> rfl) Γ q).trans
    (unit_entails_iff (op := (· || ·)) (by intro b; cases b <;> rfl) Γ q).symm

private def distinctArgs : Fin 2 → Formula Binary ℕ := fun i => .var i.val
private def combined : Formula Binary ℕ := .func Binary.connective distinctArgs

-- With countably many variables, conjunction entails its first input but disjunction does not.
example : ¬ conjunction.Equivalent disjunction ℕ := by
  intro he
  have hc : conjunction.Entails {combined} (.var 0) := by
    intro f hf hΓ
    have hd := hΓ combined (by simp)
    change f combined = true at hd
    have h := binary_app (op := (· && ·)) hf distinctArgs
    change f combined = (f (.var 0) && f (.var 1)) at h
    rw [h] at hd
    have hfirst : f (.var 0) = true := by
      cases hv0 : f (.var 0) with
      | false => simp [hv0] at hd
      | true => rfl
    exact Set.mem_singleton_iff.mpr hfirst
  have hd := (he {combined} (.var 0)).mp hc
  obtain ⟨f, hf, hv⟩ := disjunction.exists_valuation (fun i : ℕ => i != 0)
  have h := binary_app (op := (· || ·)) hf distinctArgs
  change f combined = (f (.var 0) || f (.var 1)) at h
  rw [hv 0, hv 1] at h
  have hΓ : ∀ p ∈ ({combined} : Set (Formula Binary ℕ)), f p ∈ disjunction.designated := by
    intro p hp
    rw [Set.mem_singleton_iff.mp hp]
    exact Set.mem_singleton_iff.mpr h
  have hn := hd f hf hΓ
  rw [hv 0] at hn
  exact Bool.false_ne_true (Set.mem_singleton_iff.mp hn)

-- A signature with only a binary connective cannot make a formula without a variable.
example : ¬ conjunction.HasTheorem Empty := by
  rintro ⟨q, hq⟩
  clear hq
  induction q with
  | var i => exact i.elim
  | func s xs ih => cases s; exact ih 0

end Cslib.Logic.NMatrix
