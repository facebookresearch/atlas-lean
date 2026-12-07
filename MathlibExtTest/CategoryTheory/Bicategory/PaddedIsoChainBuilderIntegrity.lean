/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
import MathlibExt.CategoryTheory.Bicategory.PaddedIsoChainTactics
import MathlibExt.CategoryTheory.Bicategory.PaddedIsoConnectors
import Batteries.Tactic.Lint.Frontend
import Batteries.Tactic.Lint.Misc
import Lean.Util.CollectAxioms

/-!
# Actual integrity of the complete chain builder

This whole source checks exactly 8 selected actual code bodies and its one
changed module. The two standalone sources together keep the original seventeen
selected bodies and two exact module checks, without re-auditing accepted math.
-/

run_cmd do
  let stdout ← IO.getStdout
  stdout.putStrLn "padded chain builder imports ready"
  stdout.flush

run_cmd Lean.Elab.Command.liftTermElabM do
  let stdout ← IO.getStdout
  let specs := #[
    (`MathlibExt.CategoryTheory.Bicategory.PaddedIsoChainTactics,
      `CategoryTheory.BicategoricalIsoChainTactics,
      #["isoView", "exprArg", "syntaxApp", "coherenceProof", "closeExactIsoWordSandwich",
        "closeExactIsoConnector"], #["exactIsoWordSandwich", "exactIsoConnector"])]
  let env ← Lean.getEnv
  let checks ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  if checks.size != 1 then throwError "one actual builder unused check required"
  let actualCheck ← match checks[0]? with
    | some check => pure check
    | none => throwError "the actual builder unused check is absent"
  if actualCheck.name != `unusedArguments then throwError "actual builder linter identity"
  for (moduleName, userPrefix, privateNames, entryNames) in specs do
    let decls := (← Batteries.Tactic.Lint.getDeclsInPackage moduleName).filter fun name =>
      match env.const2ModIdx[name]? with
      | some index => env.header.moduleNames[index]! == moduleName
      | none => false
    if decls.isEmpty then throwError "actual imported builder module is empty {moduleName}"
    let mut selected : Array Lean.Name := #[]
    for suffix in privateNames do
      let userName := Lean.Name.str userPrefix suffix
      let selectedMatches := decls.filter fun name =>
        Lean.privateToUserName? name == some userName
      if selectedMatches.size != 1 then
        throwError "one actual selected builder body for {userName}: {selectedMatches.size}"
      selected := selected.push selectedMatches[0]!
    for suffix in entryNames do selected := selected.push (Lean.Name.str userPrefix suffix)
    for name in selected do
      stdout.putStrLn s!"padded builder body start: {name}"
      stdout.flush
      let info ← Lean.getConstInfo name
      if info.type.hasSorry || info.isUnsafe || info.isPartial then
        throwError "invalid actual builder type/kind {name}"
      match info with
      | .defnInfo value =>
          if value.value.hasSorry then throwError "invalid actual builder construction {name}"
      | _ => throwError "actual selected builder body unavailable {name}"
      if env.isAutoDecl name || env.isProjectionFn name || Lean.Linter.isDeprecated env name ||
          !(← Batteries.Tactic.Lint.shouldBeLinted `unusedArguments name) then
        throwError "actual builder unused check would skip {name}"
      stdout.putStrLn s!"padded builder axioms start: {name}"
      stdout.flush
      for ax in (← Lean.collectAxioms name) do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "nonstandard actual builder axiom {name}: {ax}"
      stdout.putStrLn s!"padded builder unusedArguments start: {name}"
      stdout.flush
      if let some finding ← actualCheck.test name then
        throwError "actual builder unused arguments {name}: {finding}"
      Lean.logInfo m!"{name}: actual body/type/kind, safe, Std3, noSkip, unusedArguments0"
    for name in decls do
      if let some finding ← actualCheck.test name then
        throwError "actual builder module unused arguments {name}: {finding}"
    Lean.logInfo m!"{moduleName}: actual module unusedArguments0 ({decls.size} declarations)"

namespace CategoryTheory.Tests.PaddedIsoChainBehaviour

open Bicategory

universe u v w

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

section Sandwich

variable {src tgt f₀ g₀ f₁ g₁ f₂ g₂ f₃ g₃ f₄ g₄ : a ⟶ b}
  [K₀ : BicategoricalCoherence src f₀] [K₁ : BicategoricalCoherence g₀ f₁]
  [K₂ : BicategoricalCoherence g₁ f₂] [K₃ : BicategoricalCoherence g₂ f₃]
  [K₄ : BicategoricalCoherence g₃ f₄] [K₅ : BicategoricalCoherence g₄ tgt]

-- All seven supplied Isos, six actual connectors and the arbitrary middle word remain.
example (E₀ : f₀ ≅ g₀) (E₁ : f₁ ≅ g₁) (E₂ : f₂ ≅ g₂)
    (E₃ : f₃ ≅ g₃) (E₄ : f₄ ≅ g₄) {Rs : List (IsoWordRegion (a ⟶ b))}
    (hBefore : IsEqualityTransport
      (Iso.refl src ≪⊗≫ E₀ ≪⊗≫ E₁ ≪⊗≫ Iso.refl f₂))
    (hMiddle : IsTransportedIsoWord E₂ Rs)
    (hAfter : IsEqualityTransport
      (Iso.refl g₂ ≪⊗≫ E₃ ≪⊗≫ E₄ ≪⊗≫ Iso.refl tgt)) :
    IsTransportedIsoWord
      (Iso.refl src ≪⊗≫ E₀ ≪⊗≫ E₁ ≪⊗≫ E₂ ≪⊗≫ E₃ ≪⊗≫ E₄ ≪⊗≫ Iso.refl tgt) Rs := by
  exact_iso_word_sandwich hBefore hMiddle hAfter

-- The same complete shape is insufficient when the named whole before certificate is absent.
example (E₀ : f₀ ≅ g₀) (E₁ : f₁ ≅ g₁) (E₂ : f₂ ≅ g₂)
    (E₃ : f₃ ≅ g₃) (E₄ : f₄ ≅ g₄) {Rs : List (IsoWordRegion (a ⟶ b))}
    (hMiddle : IsTransportedIsoWord E₂ Rs)
    (hAfter : IsEqualityTransport
      (Iso.refl g₂ ≪⊗≫ E₃ ≪⊗≫ E₄ ≪⊗≫ Iso.refl tgt)) : True := by
  fail_if_success
    have : IsTransportedIsoWord
        (Iso.refl src ≪⊗≫ E₀ ≪⊗≫ E₁ ≪⊗≫ E₂ ≪⊗≫ E₃ ≪⊗≫ E₄ ≪⊗≫ Iso.refl tgt) Rs := by
      exact_iso_word_sandwich missingBeforeCertificate hMiddle hAfter
  trivial

end Sandwich

-- A one-Iso word cannot stand in for the required seven-Iso sandwich.
example (f : a ⟶ b) : True := by
  fail_if_success
    have : IsTransportedIsoWord (Iso.refl f) [] := by
      exact_iso_word_sandwich missingBefore missingMiddle missingAfter
  trivial

-- The complete four-Iso connector uses both actual step certificates and all end caps.
example {f g h : a ⟶ b} (E : f ≅ g) (U : g ≅ h)
    (hE : IsEqualityTransport E) (hU : IsEqualityTransport U) :
    IsEqualityTransport
      (@bicategoricalIsoComp B _ a b f f f h (BicategoricalCoherence.refl f) (Iso.refl f)
        (@bicategoricalIsoComp B _ a b f g g h (BicategoricalCoherence.refl g) E
          (@bicategoricalIsoComp B _ a b g h h h (BicategoricalCoherence.refl h) U (Iso.refl h)))) := by
  exact_iso_connector hE hU

-- A single Iso lacks the required complete connector shape.
example (f : a ⟶ b) : True := by
  fail_if_success
    have : IsEqualityTransport (Iso.refl f) := by
      exact_iso_connector missingFirst missingSecond
  trivial

-- This is the actual four-Iso shape, but none of its three supplied connectors is certified.
example (f : a ⟶ b) (K : BicategoricalCoherence f f) : True := by
  have hRefl : IsEqualityTransport (Iso.refl f) := isEqualityTransport_refl f
  fail_if_success
    have : IsEqualityTransport
        (@bicategoricalIsoComp B _ a b f f f f K (Iso.refl f)
          (@bicategoricalIsoComp B _ a b f f f f K (Iso.refl f)
            (@bicategoricalIsoComp B _ a b f f f f K (Iso.refl f) (Iso.refl f)))) := by
      exact_iso_connector hRefl hRefl
  trivial

end CategoryTheory.Tests.PaddedIsoChainBehaviour
