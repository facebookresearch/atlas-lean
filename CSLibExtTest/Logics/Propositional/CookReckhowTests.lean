/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.CookReckhowProperties

/-! # Tests for Cook–Reckhow proof systems -/

namespace Cslib.Complexity

open MetaMathlibExt (BitstringEncoding)
open Cslib.Logic.LegacyPL (Proposition)

private def copies : CookReckhowSystem Bool (Set.univ : Set (List Bool)) where
  prove := id
  polyTime := isPolyTime_id
  range_eq := Set.range_id

-- On the empty word and on a nonempty word, the proof is exactly the output.
example : copies.prove [] = [] := rfl
example : copies.prove [true, false] = [true, false] := rfl

-- The length bound `X` works with equality, including on the empty word.
example : copies.PolynomiallyBounded := by
  apply (copies.polynomiallyBounded_iff_image).mpr
  refine ⟨Polynomial.X, Set.eq_univ_of_forall fun y ↦ ?_⟩
  exact ⟨y, by simp [copies], rfl⟩

-- The empty word is still an input, so the empty language is impossible.
example : ¬ Nonempty (CookReckhowSystem Bool (∅ : Set (List Bool))) := by
  rintro ⟨P⟩
  exact Set.notMem_empty _ (P.mem_iff_exists_proof.mpr ⟨[], rfl⟩)

-- A constant proof map covers exactly a singleton language. Even its length-one
-- conclusion has a length-zero proof.
private def singletonSystem (Γ : Type) [Fintype Γ] [BitstringEncoding Γ] :
    CookReckhowSystem Γ ({[true]} : Set (List Bool)) where
  prove := fun _ ↦ [true]
  polyTime := isPolyTime_const _
  range_eq := Set.range_const

example : (singletonSystem Bool).prove [] = [true] := rfl

example : ¬ ∃ x, (singletonSystem Bool).prove x = [false] := by
  rintro ⟨x, hx⟩
  have heq : [true] = [false] := hx
  cases heq

private theorem singleton_bounded (Γ : Type) [Fintype Γ] [BitstringEncoding Γ] :
    (singletonSystem Γ).PolynomiallyBounded := by
  apply (CookReckhowSystem.polynomiallyBounded_iff_image _).mpr
  refine ⟨0, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact Set.mem_singleton _
  · intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact ⟨[], Nat.zero_le _, rfl⟩

-- Independent reflexivity test, with an explicitly chosen identity translator.
example : copies.PSimulates copies :=
  CookReckhowSystem.pSimulates_iff.mpr ⟨id, isPolyTime_id, fun _ ↦ rfl⟩

-- For the all-words language, copying can simulate any other system: doing the
-- other system's computation itself is a translator. The source alphabet is arbitrary.
example {Γ : Type} [Fintype Γ] [BitstringEncoding Γ]
    (P : CookReckhowSystem Γ (Set.univ : Set (List Bool))) : copies.PSimulates P :=
  CookReckhowSystem.pSimulates_iff.mpr ⟨P.prove, P.polyTime, fun _ ↦ rfl⟩

-- Choose and compose different translators across three proof alphabets. All three
-- systems conclude `[true]`, and the final translated proof can be the empty word.
private theorem simulates_pair : (singletonSystem (Bool × Bool)).PSimulates (singletonSystem Bool) :=
  CookReckhowSystem.pSimulates_iff.mpr
    ⟨fun _ ↦ [(false, true)], isPolyTime_const _, fun _ ↦ rfl⟩

private theorem simulates_triple :
    (singletonSystem (Bool × Bool × Bool)).PSimulates (singletonSystem (Bool × Bool)) :=
  CookReckhowSystem.pSimulates_iff.mpr ⟨fun _ ↦ [], isPolyTime_const _, fun _ ↦ rfl⟩

example : (singletonSystem (Bool × Bool × Bool)).PSimulates (singletonSystem Bool) :=
  CookReckhowSystem.pSimulates_iff.mpr ⟨fun _ ↦ [], isPolyTime_const _, fun _ ↦ rfl⟩

-- The public transitivity and bound-transfer theorems give the same conclusion
-- as the direct bound `0` for the final system.
example : (singletonSystem (Bool × Bool × Bool)).PolynomiallyBounded := singleton_bounded _

example : (singletonSystem (Bool × Bool × Bool)).PolynomiallyBounded :=
  (simulates_triple.trans simulates_pair).polynomiallyBounded (singleton_bounded Bool)

private abbrev Formula := Proposition (WithBot ℕ)
private def atom : Formula := .atom (some 0)

-- A tautology is accepted, but a satisfiable atom is not: all-false refutes it.
example (e : Computability.Encoding Formula Bool) :
    e.encode (.imp atom atom) ∈ tautologyLanguage e := by
  refine mem_tautologyLanguage_iff.mpr ⟨_, e.decode_encode _, rfl, fun v _ ↦ ?_⟩
  have heval : (Proposition.imp atom atom).evalBool v = (!atom.evalBool v || atom.evalBool v) :=
    Proposition.evalBool_imp (A := atom) (B := atom) (v := v)
  rw [heval]
  cases atom.evalBool v <;> rfl

-- Falsum is not another free atom: every valuation makes `⊥ → atom` true.
example (e : Computability.Encoding Formula Bool) :
    e.encode (.imp (.atom (⊥ : WithBot ℕ)) atom) ∈ tautologyLanguage e := by
  refine mem_tautologyLanguage_iff.mpr ⟨_, e.decode_encode _, rfl, fun v hv ↦ ?_⟩
  have hbot : (Proposition.atom (⊥ : WithBot ℕ)).evalBool v = false :=
    (Proposition.evalBool_atom (v := v) ⊥).trans hv
  have heval : (Proposition.imp (.atom (⊥ : WithBot ℕ)) atom).evalBool v =
      (!(Proposition.atom (⊥ : WithBot ℕ)).evalBool v || atom.evalBool v) :=
    Proposition.evalBool_imp (A := .atom ⊥) (B := atom) (v := v)
  simp only [heval, hbot, Bool.not_false, Bool.true_or]

example (e : Computability.Encoding Formula Bool) : e.encode atom ∉ tautologyLanguage e := by
  intro h
  obtain ⟨φ, _, hφ, hv⟩ := mem_tautologyLanguage_iff.mp h
  have hEq : φ = atom := e.encode_injective hφ
  subst φ
  have h0 : atom.evalBool (fun _ ↦ false) = false :=
    Proposition.evalBool_atom (v := fun _ : WithBot ℕ ↦ false) (some 0)
  cases h0.symm.trans (hv (fun _ ↦ false) rfl)

-- This test encoding permits an alias for `atom → atom`. The alias is not a
-- canonical code, and the empty word is malformed even for this permissive decoder.
private def withAlias (e : Computability.Encoding Formula Bool) :
    Computability.Encoding Formula Bool where
  encode φ := true :: e.encode φ
  decode
    | true :: w => e.decode w
    | [false] => some (.imp atom atom)
    | _ => none
  decode_encode := e.decode_encode

private theorem empty_not_tautologyLanguage (e : Computability.Encoding Formula Bool) :
    [] ∉ tautologyLanguage (withAlias e) := by
  intro h
  obtain ⟨φ, hd, _, _⟩ := mem_tautologyLanguage_iff.mp h
  have heq : none = some φ := hd
  cases heq

-- The decoder rejects `[]`, so no proof in the specialized system can conclude it.
example (e : Computability.Encoding Formula Bool)
    (P : PropositionalProofSystem Bool (withAlias e)) (x : List Bool) :
    P.toCookReckhowSystem.prove x ≠ [] := by
  intro hx
  have hmem : [] ∈ tautologyLanguage (withAlias e) :=
    P.toCookReckhowSystem.mem_iff_exists_proof.mpr ⟨x, hx⟩
  exact empty_not_tautologyLanguage e hmem

example (e : Computability.Encoding Formula Bool) : [false] ∉ tautologyLanguage (withAlias e) := by
  intro h
  obtain ⟨φ, _, he, _⟩ := mem_tautologyLanguage_iff.mp h
  have heq : true :: e.encode φ = [false] := he
  cases heq

end Cslib.Complexity
