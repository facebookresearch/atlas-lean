/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Security.SecureCompilation.Basic
import Mathlib.Data.Set.Insert

/-!
# Tests for compilation chains and robust satisfaction

Prefix tests use fixed event lists, streams and outcomes. The source of the toy chain has two
contexts: linking in the second context can add a divergent trace, and the program `none`
produces no traces. The expected behaviors are enumerated separately from the satisfaction checks.
-/

namespace Cslib.Security.SecureCompilation.Tests

private abbrev ToyTrace := Trace Bool Bool

private abbrev ToyPrefix := Prefix Bool Bool

example : (Prefix.open [] : ToyPrefix).IsPrefixOf (.infinite fun _ => true) :=
  Prefix.open_isPrefixOf_infinite_iff.mpr fun i => Fin.elim0 i

example : (Prefix.open [] : ToyPrefix).IsPrefixOf (.terminated [] true) :=
  Prefix.open_isPrefixOf_terminated_iff.mpr ⟨[], rfl⟩

example : (Prefix.open [] : ToyPrefix).IsPrefixOf (.diverged []) :=
  Prefix.open_isPrefixOf_diverged_iff.mpr ⟨[], rfl⟩

example : (Prefix.open [true, true] : ToyPrefix).IsPrefixOf (.infinite fun _ => true) := by
  apply Prefix.open_isPrefixOf_infinite_iff.mpr
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact Fin.elim0 i

example : ¬ (Prefix.open [true, false] : ToyPrefix).IsPrefixOf (.infinite fun _ => true) := by
  intro h
  have hm := Prefix.open_isPrefixOf_infinite_iff.mp h ⟨1, by decide⟩
  cases hm

-- A nonconstant stream distinguishes index zero and the order of the first two events.
private def firstTrue : Nat → Bool
  | 0 => true
  | _ + 1 => false

example : (Prefix.open [true, false] : ToyPrefix).IsPrefixOf (.infinite firstTrue) := by
  apply Prefix.open_isPrefixOf_infinite_iff.mpr
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact Fin.elim0 i

example : ¬ (Prefix.open [false, true] : ToyPrefix).IsPrefixOf (.infinite firstTrue) := by
  intro h
  have hm := Prefix.open_isPrefixOf_infinite_iff.mp h ⟨0, by decide⟩
  cases hm

example : (Prefix.open [false] : ToyPrefix).IsPrefixOf (.terminated [false, true] false) :=
  Prefix.open_isPrefixOf_terminated_iff.mpr ⟨[true], rfl⟩

example : (Prefix.open [false] : ToyPrefix).IsPrefixOf (.diverged [false, true]) :=
  Prefix.open_isPrefixOf_diverged_iff.mpr ⟨[true], rfl⟩

example : ¬ (Prefix.open [false] : ToyPrefix).IsPrefixOf (.terminated [true] false) := by
  rw [Prefix.open_isPrefixOf_terminated_iff]
  simp

example : ¬ (Prefix.open [false, true] : ToyPrefix).IsPrefixOf (.diverged [false]) := by
  rw [Prefix.open_isPrefixOf_diverged_iff]
  simp

example : (Prefix.terminated [false] true : ToyPrefix).IsPrefixOf (.terminated [false] true) :=
  Prefix.terminated_isPrefixOf_iff.mpr rfl

example : ¬ (Prefix.terminated [false] true : ToyPrefix).IsPrefixOf
    (.terminated [false] false) := by
  rw [Prefix.terminated_isPrefixOf_iff]
  simp

example : ¬ (Prefix.terminated [false] true : ToyPrefix).IsPrefixOf
    (.terminated [false, true] true) := by
  rw [Prefix.terminated_isPrefixOf_iff]
  simp

example : ¬ (Prefix.terminated [false] true : ToyPrefix).IsPrefixOf (.diverged [false]) := by
  rw [Prefix.terminated_isPrefixOf_iff]
  simp

example : ¬ (Prefix.terminated [false] true : ToyPrefix).IsPrefixOf (.infinite fun _ => false) := by
  rw [Prefix.terminated_isPrefixOf_iff]
  simp

private def okTrace : ToyTrace := .terminated [false] true

private def divTrace : ToyTrace := .diverged [false, true]

private def sourceBehavior : Bool × Option Bool → Set ToyTrace
  | (_, none) => ∅
  | (true, some true) => {okTrace, divTrace}
  | _ => {okTrace}

private def sourceLanguage : Language ToyTrace (Option Bool) Bool (Bool × Option Bool) where
  link := Prod.mk
  behavior := sourceBehavior

private def targetLanguage : Language ToyTrace Bool Unit Bool where
  link _ p := p
  behavior p := if p then {okTrace} else ∅

example : CompilationChain Bool Bool (Option Bool) Bool (Bool × Option Bool) Bool Unit Bool where
  eventNonempty := ⟨false⟩
  source := sourceLanguage
  target := targetLanguage
  compile := Option.isSome

private theorem source_behavior (c : Bool) (p : Option Bool) :
    sourceLanguage.behavior (sourceLanguage.link c p) = sourceBehavior (c, p) := by
  simp only [sourceLanguage, Language.link_mk, Language.behavior_mk]

private theorem benign_behavior :
    sourceLanguage.behavior (sourceLanguage.link false (some true)) = {okTrace} :=
  source_behavior false (some true)

private theorem adversarial_behavior :
    sourceLanguage.behavior (sourceLanguage.link true (some true)) = {okTrace, divTrace} :=
  source_behavior true (some true)

private theorem constant_behavior (c : Bool) :
    sourceLanguage.behavior (sourceLanguage.link c (some false)) = {okTrace} := by
  cases c <;> exact source_behavior _ _

private theorem absent_behavior (c : Bool) :
    sourceLanguage.behavior (sourceLanguage.link c none) = ∅ :=
  source_behavior c none

private theorem divTrace_not_allowed : divTrace ∉ ({okTrace} : Set ToyTrace) := by
  simp [divTrace, okTrace]

example : sourceLanguage.ProducesPrefix (sourceLanguage.link true (some true))
    (.open [false, true]) := by
  apply Language.produces_prefix_iff.mpr
  refine ⟨divTrace, ?_, Prefix.open_isPrefixOf_diverged_iff.mpr ⟨[], rfl⟩⟩
  rw [adversarial_behavior]
  simp

example : ¬ sourceLanguage.ProducesPrefix (sourceLanguage.link false (some true))
    (.open [false, true]) := by
  intro h
  obtain ⟨t, ht, hprefix⟩ := Language.produces_prefix_iff.mp h
  rw [benign_behavior, Set.mem_singleton_iff] at ht
  subst t
  exact (by simp : ¬ [false, true] <+: [false]) (Prefix.open_isPrefixOf_terminated_iff.mp hprefix)

example : ¬ sourceLanguage.ProducesPrefix (sourceLanguage.link false none) (.open []) := by
  rw [Language.produces_open_nil_iff, absent_behavior]
  simp

example : sourceLanguage.SatisfiesTraceProperty (sourceLanguage.link false (some true))
    {okTrace} := by
  rw [Language.satisfies_trace_property_iff, benign_behavior]

example : sourceLanguage.RobustlySatisfiesTraceProperty (some false) {okTrace} := by
  refine Language.robustly_satisfies_trace_property_iff.mpr fun c => ?_
  rw [Language.satisfies_trace_property_iff, constant_behavior c]

example : ¬ sourceLanguage.RobustlySatisfiesTraceProperty (some true) {okTrace} := by
  intro h
  have hs := Language.satisfies_trace_property_iff.mp
    (Language.robustly_satisfies_trace_property_iff.mp h true)
  rw [adversarial_behavior] at hs
  exact divTrace_not_allowed (hs (by simp))

private def singletonOnly : Set (Set ToyTrace) := {{okTrace}}

example : sourceLanguage.SatisfiesHyperproperty (sourceLanguage.link true (some true))
    {{okTrace, divTrace}} := by
  rw [Language.satisfies_hyperproperty_iff, adversarial_behavior]
  simp

example : sourceLanguage.RobustlySatisfiesHyperproperty (some false) singletonOnly := by
  refine Language.robustly_satisfies_hyperproperty_iff.mpr fun c => ?_
  rw [Language.satisfies_hyperproperty_iff, constant_behavior c]
  simp [singletonOnly]

example : ¬ sourceLanguage.RobustlySatisfiesHyperproperty (some true) singletonOnly := by
  intro h
  have hs := Language.satisfies_hyperproperty_iff.mp
    (Language.robustly_satisfies_hyperproperty_iff.mp h true)
  rw [adversarial_behavior, singletonOnly, Set.mem_singleton_iff] at hs
  apply divTrace_not_allowed
  rw [← hs]
  simp

-- Empty behaviors satisfy every trace property, but need not satisfy a hyperproperty.
example : sourceLanguage.SatisfiesTraceProperty (sourceLanguage.link false none) ∅ := by
  rw [Language.satisfies_trace_property_iff, absent_behavior]

example : ¬ sourceLanguage.SatisfiesHyperproperty (sourceLanguage.link false none)
    singletonOnly := by
  rw [Language.satisfies_hyperproperty_iff, absent_behavior, singletonOnly, Set.mem_singleton_iff]
  simp

-- A client can use target-side robust satisfaction at a chosen context after compilation.
example {SP SC SW TP TC TW : Type*} (chain : CompilationChain Bool Bool SP SC SW TP TC TW)
    (p : SP) (π : Set ToyTrace)
    (h : chain.target.RobustlySatisfiesTraceProperty (chain.compile p) π)
    (c : TC) : chain.target.behavior (chain.target.link c (chain.compile p)) ⊆ π :=
  Language.satisfies_trace_property_iff.mp (Language.robustly_satisfies_trace_property_iff.mp h c)

end Cslib.Security.SecureCompilation.Tests
