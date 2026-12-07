/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
import MathlibExt.CategoryTheory.Bicategory.PaddedIsoWordTactics
import MathlibExt.CategoryTheory.Bicategory.PaddedIsoWords
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.WhiskeredIsoWords
import Batteries.Tactic.Lint.Frontend
import Batteries.Tactic.Lint.Misc
import Lean.Util.CollectAxioms

/-!
# Actual integrity of the complete word builder

This whole source checks exactly 18 selected actual code bodies and its one
changed module. The two standalone sources together keep twenty-six
selected bodies and two exact module checks, without re-auditing accepted math.
-/

run_cmd do
  let stdout ← IO.getStdout
  stdout.putStrLn "padded word builder imports ready"
  stdout.flush

run_cmd Lean.Elab.Command.liftTermElabM do
  let stdout ← IO.getStdout
  let specs := #[
    (`MathlibExt.CategoryTheory.Bicategory.PaddedIsoWordTactics,
      `CategoryTheory.BicategoricalIsoWordTactics,
      #["isoView", "exprArg", "syntaxApp", "coherenceProof", "coherenceProof?", "equalityIso", "wordApp",
        "wordProof", "closePaddedIsoWord", "boundaryTransport", "isoHead",
        "actualWhiskeredWord", "exactPaddedIsoWordProof", "closeExactPaddedIsoWord",
        "closeExactCompositePaddedIsoWord"],
      #["paddedIsoWord", "exactPaddedRightWord", "exactCompositePaddedLeftWord"])]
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

namespace CategoryTheory.Tests.PaddedIsoWordBehaviour

open Bicategory

universe u v w

section Category

variable {C : Type u} [Category.{v} C]

-- The ordinary trans branch must retain both arbitrary certified words.
example {a b c : C} (E : a ≅ b) (U : b ≅ c)
    {Rs Ss : List (IsoWordRegion C)}
    (hE : IsTransportedIsoWord E Rs) (hU : IsTransportedIsoWord U Ss) :
    IsTransportedIsoWord (E ≪≫ U) (Rs ++ Ss) := by
  padded_iso_word

-- A composite can remain one complete region when two-region decomposition misses.
example {a b c : C} (E : a ≅ b) (U : b ≅ c) :
    IsTransportedIsoWord (E ≪≫ U) [isoWordRegionOf (E ≪≫ U)] := by
  padded_iso_word

-- The reflexive constructor is recognized as an empty whole word.
example (a : C) : IsTransportedIsoWord (Iso.refl a) [] := by
  padded_iso_word

-- A preceding certificate for the same Iso with a different word cannot hide the requested one.
example (a : C)
    (hSingle : IsTransportedIsoWord (Iso.refl a) [isoWordRegionOf (Iso.refl a)])
    (hEmpty : IsTransportedIsoWord (Iso.refl a) []) :
    IsTransportedIsoWord (Iso.refl a) [] := by
  padded_iso_word

-- A target with the wrong expression head must be rejected.
example : True := by
  fail_if_success padded_iso_word
  trivial

end Category

section Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

-- This exercises the actual bicategorical constructor and its full reflexive connector.
example {f g h : a ⟶ b} (E : f ≅ g) (U : g ≅ h)
    {Rs Ss : List (IsoWordRegion (a ⟶ b))}
    (hE : IsTransportedIsoWord E Rs) (hU : IsTransportedIsoWord U Ss) :
    IsTransportedIsoWord
      (@bicategoricalIsoComp B _ a b f g g h (BicategoricalCoherence.refl g) E U)
      (Rs ++ Ss) := by
  padded_iso_word

-- The bicategorical composite also retains its complete singleton region after a miss.
example {f g h : a ⟶ b} (E : f ≅ g) (U : g ≅ h) :
    IsTransportedIsoWord
      (@bicategoricalIsoComp B _ a b f g g h (BicategoricalCoherence.refl g) E U)
      [isoWordRegionOf
        (@bicategoricalIsoComp B _ a b f g g h (BicategoricalCoherence.refl g) E U)] := by
  padded_iso_word

-- Missing strictness during associator probing leaves the actual whole associator as one region.
example {c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    IsTransportedIsoWord (α_ f g h) [isoWordRegionOf (α_ f g h)] := by
  padded_iso_word

-- A correctly shaped word with an uncertified actual connector must fail.
-- The failed subgoal is discarded; no output-law hypothesis is used to finish it.
example (f : a ⟶ b) (K : BicategoricalCoherence f f) : True := by
  fail_if_success
    have : IsTransportedIsoWord
        (@bicategoricalIsoComp B _ a b f f f f K (Iso.refl f) (Iso.refl f)) [] := by
      padded_iso_word
  trivial

-- An opaque connector wrapper is a missed decomposition even when the bicategory is strict.
private def wrappedRefl (f : a ⟶ b) : BicategoricalCoherence f f :=
  BicategoricalCoherence.refl f

example [Bicategory.Strict B] {f g h : a ⟶ b} (E : f ≅ g) (U : g ≅ h) :
    IsTransportedIsoWord
      (@bicategoricalIsoComp B _ a b f g g h (wrappedRefl g) E U)
      [isoWordRegionOf (@bicategoricalIsoComp B _ a b f g g h (wrappedRefl g) E U)] := by
  padded_iso_word

-- Every recognized recursive connector also treats an opaque inner wrapper as a miss.
example [Bicategory.Strict B] {f g h : a ⟶ b} (E : f ≅ g ≫ 𝟙 b) (U : g ≅ h) :
    IsTransportedIsoWord
      (@bicategoricalIsoComp B _ a b f (g ≫ 𝟙 b) g h
        (@BicategoricalCoherence.right B _ a b g g (wrappedRefl g)) E U)
      [isoWordRegionOf (@bicategoricalIsoComp B _ a b f (g ≫ 𝟙 b) g h
        (@BicategoricalCoherence.right B _ a b g g (wrappedRefl g)) E U)] := by
  padded_iso_word

end Bicategory

end CategoryTheory.Tests.PaddedIsoWordBehaviour

namespace CategoryTheory.ExactPaddedIsoWordBehaviour

open Bicategory

noncomputable section

universe u v w

variable {B : Type u} [Bicategory.{w, v} B]

/-- A test callback assembled from the canonical word lemmas, retaining all supplied Isos. -/
private theorem paddedWordSchema {a b : B}
    {src f₀ g₀ f₁ g₁ f₂ g₂ tgt : a ⟶ b}
    [K₀ : BicategoricalCoherence g₀ f₁] [K₁ : BicategoricalCoherence g₁ f₂]
    (Esrc : src ≅ f₀) (E₀ : f₀ ≅ g₀) (M : f₁ ≅ g₁) (E₂ : f₂ ≅ g₂) (Etgt : g₂ ≅ tgt)
    {Rs : List (IsoWordRegion (a ⟶ b))}
    (hEsrc : IsEqualityTransport Esrc) (hK₀ : IsEqualityTransport K₀.iso)
    (hE₀ : IsEqualityTransport E₀) (hM : IsTransportedIsoWord M Rs)
    (hK₁ : IsEqualityTransport K₁.iso) (hE₂ : IsEqualityTransport E₂)
    (hEtgt : IsEqualityTransport Etgt) :
    IsTransportedIsoWord (Esrc ≪≫ (E₀ ≪⊗≫ M ≪⊗≫ E₂) ≪≫ Etgt) Rs := by
  apply isTransportedIsoWord_sandwich Esrc _ Etgt hEsrc ?_ hEtgt
  simpa only [List.nil_append, List.append_nil] using
    isTransportedIsoWord_bicategoricalIsoComp E₀ (M ≪⊗≫ E₂) hK₀
      (isTransportedIsoWord_empty E₀ hE₀)
      (isTransportedIsoWord_bicategoricalIsoComp M E₂ hK₁ hM
        (isTransportedIsoWord_empty E₂ hE₂))

-- An empty middle word remains empty after a real right action and all four outside Isos.
example {a b c : B} (f : a ⟶ b) (r : b ⟶ c) :
    IsTransportedIsoWord
      (eqToIso (rfl : f ≫ r = f ≫ r) ≪≫
        (Iso.refl (f ≫ r) ≪⊗≫ whiskerRightIso (Iso.refl f) r ≪⊗≫ Iso.refl (f ≫ r)) ≪≫
          eqToIso (rfl : f ≫ r = f ≫ r)) [] := by
  have hI := isTransportedIsoWord_empty (Iso.refl f) (isEqualityTransport_refl f)
  exact_padded_right_word hI paddedWordSchema

-- The two outer equalities may have independent, nondefinitional source and target receivers.
example {a b c : B} {f g : a ⟶ b} (I : f ≅ g) (r : b ⟶ c)
    (src tgt : a ⟶ c) (hsrc : src = f ≫ r) (htgt : g ≫ r = tgt) :
    IsTransportedIsoWord
      (eqToIso hsrc ≪≫
        (Iso.refl (f ≫ r) ≪⊗≫ whiskerRightIso I r ≪⊗≫ Iso.refl (g ≫ r)) ≪≫ eqToIso htgt)
      [isoWordRegionOf (whiskerRightIso I r)] := by
  have hI := isTransportedIsoWord_single I
  exact_padded_right_word hI paddedWordSchema

-- A composite middle word retains the order and both complete mapped Isos.
example {a b c : B} {f g k : a ⟶ b} (I : f ≅ g) (J : g ≅ k) (r : b ⟶ c) :
    IsTransportedIsoWord
      (eqToIso (rfl : f ≫ r = f ≫ r) ≪≫
        (Iso.refl (f ≫ r) ≪⊗≫ whiskerRightIso (I ≪≫ J) r ≪⊗≫ Iso.refl (k ≫ r)) ≪≫
          eqToIso (rfl : k ≫ r = k ≫ r))
      [isoWordRegionOf (whiskerRightIso I r), isoWordRegionOf (whiskerRightIso J r)] := by
  have hI := isTransportedIsoWord_trans I J
    (isTransportedIsoWord_single I) (isTransportedIsoWord_single J)
  exact_padded_right_word hI paddedWordSchema

-- A valid unpadded word is outside the exact entry's required shape.
example {a b c : B} {f g : a ⟶ b} (I : f ≅ g) (r : b ⟶ c) :
    IsTransportedIsoWord (whiskerRightIso I r) [isoWordRegionOf (whiskerRightIso I r)] := by
  have hI := isTransportedIsoWord_single I
  fail_if_success exact_padded_right_word hI paddedWordSchema
  exact isTransportedIsoWord_whiskerRight I r hI

-- The first word precedes the left-whiskered middle word, through both actual equality bookends.
example {a b c : B} (l : a ⟶ b) {g h : b ⟶ c} (I : g ≅ h)
    (src tgt : a ⟶ c) (hsrc : src = l ≫ g) (htgt : l ≫ h = tgt)
    {z : a ⟶ c} (E : z ≅ src) :
    IsTransportedIsoWord
      (E ≪≫ (eqToIso hsrc ≪≫
        (Iso.refl (l ≫ g) ≪⊗≫ whiskerLeftIso l I ≪⊗≫ Iso.refl (l ≫ h)) ≪≫ eqToIso htgt))
      [isoWordRegionOf E, isoWordRegionOf (whiskerLeftIso l I)] := by
  have hFirst := isTransportedIsoWord_single E
  have hI := isTransportedIsoWord_single I
  exact_composite_padded_left_word hFirst hI paddedWordSchema

-- Equal endpoint types do not make a certificate for another whole first Iso interchangeable.
example {a b c : B} (l : a ⟶ b) {g h : b ⟶ c} (I : g ≅ h)
    {z : a ⟶ c} (E U : z ≅ l ≫ g) :
    IsTransportedIsoWord
      (E ≪≫ (eqToIso (rfl : l ≫ g = l ≫ g) ≪≫
        (Iso.refl (l ≫ g) ≪⊗≫ whiskerLeftIso l I ≪⊗≫ Iso.refl (l ≫ h)) ≪≫
          eqToIso (rfl : l ≫ h = l ≫ h)))
      [isoWordRegionOf E, isoWordRegionOf (whiskerLeftIso l I)] := by
  have hFirst := isTransportedIsoWord_single E
  have hOther := isTransportedIsoWord_single U
  have hI := isTransportedIsoWord_single I
  fail_if_success exact_composite_padded_left_word hOther hI paddedWordSchema
  exact_composite_padded_left_word hFirst hI paddedWordSchema

end

end CategoryTheory.ExactPaddedIsoWordBehaviour


namespace CategoryTheory.Tests.PaddedIsoWordBehaviour

open Bicategory

universe u v w

section RecursiveCertificateAmbiguity

variable {C : Type u} [Category.{v} C]

-- The first empty certificate cannot hide a later nonempty prefix certificate under two trans nodes.
example {a b c : C} (E : a ≅ b) (U : b ≅ c) :
    IsTransportedIsoWord ((Iso.refl a ≪≫ E) ≪≫ U)
      [isoWordRegionOf (Iso.refl a), isoWordRegionOf E, isoWordRegionOf U] := by
  have hEmpty := isTransportedIsoWord_empty (Iso.refl a) (isEqualityTransport_refl a)
  have hSingle := isTransportedIsoWord_single (Iso.refl a)
  have hE := isTransportedIsoWord_single E
  have hU := isTransportedIsoWord_single U
  padded_iso_word

-- Reversing the certificate order also preserves the requested empty prefix and both later regions.
example {a b c : C} (E : a ≅ b) (U : b ≅ c) :
    IsTransportedIsoWord ((Iso.refl a ≪≫ E) ≪≫ U)
      [isoWordRegionOf E, isoWordRegionOf U] := by
  have hSingle := isTransportedIsoWord_single (Iso.refl a)
  have hEmpty := isTransportedIsoWord_empty (Iso.refl a) (isEqualityTransport_refl a)
  have hE := isTransportedIsoWord_single E
  have hU := isTransportedIsoWord_single U
  padded_iso_word

-- Backtracking never substitutes another whole Iso region with the same endpoint types.
example {a b : C} (E V : a ≅ b) : True := by
  have hEmpty := isTransportedIsoWord_empty (Iso.refl a) (isEqualityTransport_refl a)
  have hSingle := isTransportedIsoWord_single (Iso.refl a)
  have hE := isTransportedIsoWord_single E
  fail_if_success
    have : IsTransportedIsoWord (Iso.refl a ≪≫ E) [isoWordRegionOf V] := by
      padded_iso_word
  trivial

end RecursiveCertificateAmbiguity

section RecursiveBicategoricalCertificateAmbiguity

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

-- The same nested choice retains the complete supplied reflexive connector of the bicategorical branch.
example {f g h : a ⟶ b} (E : f ≅ g) (U : g ≅ h) :
    IsTransportedIsoWord
      (@bicategoricalIsoComp B _ a b f g g h (BicategoricalCoherence.refl g) (Iso.refl f ≪≫ E) U)
      [isoWordRegionOf (Iso.refl f), isoWordRegionOf E, isoWordRegionOf U] := by
  have hEmpty := isTransportedIsoWord_empty (Iso.refl f) (isEqualityTransport_refl f)
  have hSingle := isTransportedIsoWord_single (Iso.refl f)
  have hE := isTransportedIsoWord_single E
  have hU := isTransportedIsoWord_single U
  padded_iso_word

end RecursiveBicategoricalCertificateAmbiguity

end CategoryTheory.Tests.PaddedIsoWordBehaviour


namespace CategoryTheory.Tests.PaddedIsoWordBehaviour

open Bicategory

universe u v

-- The rejected first candidate must not retain its index assignment; the accepted candidate fixes it to one.
example {C : Type u} [Category.{v} C] {a b c : C}
    (I : Nat → (a ≅ b)) (U : b ≅ c) (_hWrong : IsTransportedIsoWord (I 0) []) :
    ∃ n : Nat, IsTransportedIsoWord (I n ≪≫ U)
      [isoWordRegionOf (I 1), isoWordRegionOf U] := by
  have hRight := isTransportedIsoWord_single (I 1)
  have hU := isTransportedIsoWord_single U
  constructor
  padded_iso_word

end CategoryTheory.Tests.PaddedIsoWordBehaviour


namespace CategoryTheory.Tests.PaddedIsoWordBehaviour

universe u v

-- An equality at index zero must be retried when only index one has the complete right continuation.
example {C : Type u} [Category.{v} C] {a b c : C}
    (I : Nat → (a ≅ b)) (U : Nat → (b ≅ c))
    (_hI0 : IsEqualityTransport (I 0)) (_hI1 : IsEqualityTransport (I 1))
    (_hU1 : IsEqualityTransport (U 1)) :
    ∃ n : Nat, IsTransportedIsoWord (I n ≪≫ U n) [] := by
  constructor
  padded_iso_word

end CategoryTheory.Tests.PaddedIsoWordBehaviour


namespace CategoryTheory.Tests.PaddedIsoWordBehaviour

universe u v

-- A temporary equality at index zero must not suppress the requested atom at index one.
example {C : Type u} [Category.{v} C] {a : C}
    (I : Nat → (a ≅ a)) (_h0 : IsEqualityTransport (I 0)) :
    ∃ n : Nat, IsTransportedIsoWord (I n) [isoWordRegionOf (I 1)] := by
  constructor
  padded_iso_word

-- The same transition is chosen only after the right continuation matches the entire word.
example {C : Type u} [Category.{v} C] {a b : C}
    (I : Nat → (a ≅ a)) (U : a ≅ b) (_h0 : IsEqualityTransport (I 0)) :
    ∃ n : Nat, IsTransportedIsoWord (I n ≪≫ U)
      [isoWordRegionOf (I 1), isoWordRegionOf U] := by
  have hU := isTransportedIsoWord_single U
  constructor
  padded_iso_word

-- A ground recognized equality still cannot become an uncertified nonempty atom.
example {C : Type u} [Category.{v} C] (a : C) : True := by
  fail_if_success
    have : IsTransportedIsoWord (Iso.refl a) [isoWordRegionOf (Iso.refl a)] := by
      padded_iso_word
  trivial

end CategoryTheory.Tests.PaddedIsoWordBehaviour


namespace CategoryTheory.Tests.PaddedIsoWordReducibleAliases

universe u v

/-- A reducible wrapper retains the entire supplied Iso and both endpoints. -/
abbrev wrapIso {C : Type u} [Category.{v} C] {a b : C} (E : a ≅ b) : a ≅ b := E

-- A reducible head cannot hide the original complete equality certificate.
example {C : Type u} [Category.{v} C] {a b : C}
    (E : a ≅ b) (_h : IsEqualityTransport E) :
    IsTransportedIsoWord (wrapIso E) [] := by
  padded_iso_word

-- The same full-Iso match retains a supplied multi-region certificate.
example {C : Type u} [Category.{v} C] {a b : C}
    (E : a ≅ b) (R S : IsoWordRegion C)
    (_h : IsTransportedIsoWord E [R, S]) :
    IsTransportedIsoWord (wrapIso E) [R, S] := by
  padded_iso_word

-- Matching is symmetric when only the local certificate has the wrapper.
example {C : Type u} [Category.{v} C] {a b : C}
    (E : a ≅ b) (_h : IsEqualityTransport (wrapIso E)) :
    IsTransportedIsoWord E [] := by
  padded_iso_word

example {C : Type u} [Category.{v} C] {a b : C}
    (E : a ≅ b) (R S : IsoWordRegion C)
    (_h : IsTransportedIsoWord (wrapIso E) [R, S]) :
    IsTransportedIsoWord E [R, S] := by
  padded_iso_word

end CategoryTheory.Tests.PaddedIsoWordReducibleAliases
