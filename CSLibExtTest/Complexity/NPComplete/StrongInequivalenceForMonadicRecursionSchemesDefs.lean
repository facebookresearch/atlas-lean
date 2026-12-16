/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemesDefs

namespace MetaMathlibExt.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemes

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : StrongInequivalenceForMonadicRecursionSchemesInstance) :
    strongInequivalenceForMonadicRecursionSchemesDec (bitEncode i) = true ↔
      WellFormed i ∧ StrongInequivalenceForMonadicRecursionSchemesFeasible i := by
  simp [strongInequivalenceForMonadicRecursionSchemesDec, bitDecode_bitEncode]

/-- The scheme `G₀(x) = if P₀(x) then x else x`. -/
private abbrev idS : RecursionScheme := [(0, [], [])]

/-- The scheme `G₀(x) = if P₀(x) then f₀(x) else f₀(x)`. -/
private abbrev fS : RecursionScheme := [(0, [(false, 0)], [(false, 0)])]

/-- `idS` defines the identity. -/
private theorem idS_defines {D : Type} (F : ℕ → D → D) (P : ℕ → D → Bool) (x v : D) :
    DefinesValue idS F P 0 x v ↔ v = x := by
  constructor
  · intro h
    cases h with
    | defined _ j α β _ _ y _ hS hw hb =>
      cases hw
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hS
      obtain ⟨-, rfl, rfl⟩ := hS
      rw [ite_self] at hb
      cases hb
      rfl
  · intro hv
    rw [hv]
    exact .defined 0 0 [] [] [] x x x rfl (.nil x) (by rw [ite_self]; exact .nil x)

/-- `fS` defines `f₀`. -/
private theorem fS_defines {D : Type} (F : ℕ → D → D) (P : ℕ → D → Bool) (x : D) :
    DefinesValue fS F P 0 x (F 0 x) :=
  .defined 0 0 _ _ [] x x _ rfl (.nil x) (by rw [ite_self]; exact .base 0 [] x x (.nil x))

/-- With `f₀ = succ`, `idS` defines `0` and `fS` defines `1` on input `0`. -/
private theorem id_f_feasible :
    StrongInequivalenceForMonadicRecursionSchemesFeasible (1, 1, 1, 0, idS, fS) :=
  ⟨ℕ, fun _ => Nat.succ, fun _ _ => true, 0,
    Or.inl ⟨0, 1, (idS_defines _ _ _ _).2 rfl, fS_defines _ _ 0, by decide⟩⟩

/-- Two copies of `idS` define the same value on every interpretation. -/
private theorem id_id_infeasible :
    ¬ StrongInequivalenceForMonadicRecursionSchemesFeasible (1, 1, 1, 0, idS, idS) := by
  rintro ⟨D, F, P, x, ⟨v, w, hv, hw, hne⟩ | ⟨-, hn⟩ | ⟨hn, -⟩⟩
  · exact hne (((idS_defines F P x v).1 hv).trans ((idS_defines F P x w).1 hw).symm)
  · exact hn ⟨x, (idS_defines F P x x).2 rfl⟩
  · exact hn ⟨x, (idS_defines F P x x).2 rfl⟩

/-- A word is applied right to left: `f₁ f₀` on `x` is `f₁(f₀(x))`. -/
example : Computes idS (fun k x => 10 * x + k + 1) (fun _ _ => true) [(false, 1), (false, 0)] 0
    12 :=
  .base 1 _ 0 1 (.base 0 [] 0 0 (.nil 0))

/-- The identity and `f₀` are strongly inequivalent, and the decision problem accepts them. -/
example : strongInequivalenceForMonadicRecursionSchemesDec (bitEncode ((1, 1, 1, 0, idS, fS) :
    StrongInequivalenceForMonadicRecursionSchemesInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed IsScheme IsLinearWord; decide, id_f_feasible⟩

/-- The decision problem rejects the well-formed pair of identical schemes. -/
example : WellFormed ((1, 1, 1, 0, idS, idS) :
      StrongInequivalenceForMonadicRecursionSchemesInstance) ∧
    strongInequivalenceForMonadicRecursionSchemesDec (bitEncode ((1, 1, 1, 0, idS, idS) :
      StrongInequivalenceForMonadicRecursionSchemesInstance)) = false :=
  ⟨by unfold WellFormed IsScheme IsLinearWord; decide,
    by simp [strongInequivalenceForMonadicRecursionSchemesDec, bitDecode_bitEncode,
      id_id_infeasible]⟩

/-- A body calling `G₀` twice is not linear; under `P₀ = true` the scheme still defines `f₀`,
so the pair is inequivalent, but it is malformed. -/
example : StrongInequivalenceForMonadicRecursionSchemesFeasible
      (1, 1, 1, 0, idS, [(0, [(false, 0)], [(true, 0), (true, 0)])]) ∧
    ¬ WellFormed ((1, 1, 1, 0, idS, [(0, [(false, 0)], [(true, 0), (true, 0)])]) :
      StrongInequivalenceForMonadicRecursionSchemesInstance) := by
  refine ⟨⟨ℕ, fun _ => Nat.succ, fun _ _ => true, 0, Or.inl ⟨0, 1,
    (idS_defines _ _ _ _).2 rfl, ?_, by decide⟩⟩, ?_⟩
  · exact .defined 0 0 _ _ [] 0 0 1 rfl (.nil 0) (.base 0 [] 0 0 (.nil 0))
  unfold WellFormed IsScheme IsLinearWord; decide

/-- Malformed: the start symbol beyond the defined symbols. -/
example : ¬ WellFormed ((1, 1, 1, 1, idS, idS) :
    StrongInequivalenceForMonadicRecursionSchemesInstance) := by
  unfold WellFormed IsScheme IsLinearWord; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : strongInequivalenceForMonadicRecursionSchemesDec [true] = false := by
  have h : bitDecode (α := StrongInequivalenceForMonadicRecursionSchemesInstance) [true] = none :=
    rfl
  simp [strongInequivalenceForMonadicRecursionSchemesDec, h]

end MetaMathlibExt.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemes
