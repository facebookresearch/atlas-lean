/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Set.Operations

@[expose] public section

namespace WantedExt.ComputerScience.IdentificationInTheLimit

/-- The ordered prefix consisting of the first `t` examples, including repetitions. -/
def positivePrefix {U : Type*} (w : ℕ → U) (t : ℕ) : List U :=
  List.ofFn fun n : Fin t => w n.val

/-- Gold convergence along a text: one fixed correct language index eventually persists. -/
def IndexConverges {U : Type*} (languages : ℕ → Set U)
    (identifier : List U → ℕ) (target : Set U) (w : ℕ → U) : Prop :=
  ∃ cutoff index : ℕ, languages index = target ∧
    ∀ t : ℕ, cutoff ≤ t → identifier (positivePrefix w t) = index

/-- Function-valued convergence along a text: the output language is eventually the target. -/
def LanguageConverges {U : Type*} (languages : ℕ → Set U)
    (identifier : List U → ℕ) (target : Set U) (w : ℕ → U) : Prop :=
  ∃ cutoff : ℕ, ∀ t : ℕ, cutoff ≤ t →
    languages (identifier (positivePrefix w t)) = target

/-- One identifier succeeds in Gold's sense on every target and exhaustive positive text. -/
def IdentifiesInLimit {U : Type*} (languages : ℕ → Set U)
    (identifier : List U → ℕ) : Prop :=
  ∀ targetIndex : ℕ, ∀ w : ℕ → U, Set.range w = languages targetIndex →
    IndexConverges languages identifier (languages targetIndex) w

/-- One identifier succeeds under the function-valued convention on every positive text. -/
def IdentifiesLanguagesInLimit {U : Type*} (languages : ℕ → Set U)
    (identifier : List U → ℕ) : Prop :=
  ∀ targetIndex : ℕ, ∀ w : ℕ → U, Set.range w = languages targetIndex →
    LanguageConverges languages identifier (languages targetIndex) w

/-- A family is identifiable from positive data when one identifier works for all its texts. -/
def IdentifiableInLimit {U : Type*} (languages : ℕ → Set U) : Prop :=
  ∃ identifier : List U → ℕ, IdentifiesInLimit languages identifier

/-- Identification in the limit from positive examples, with Gold's index-valued convention.
The countable type `U` represents the universe of strings; `languages` is a countable family
of nonempty languages, with repetitions in its naming allowed. The supplied membership oracle
answers membership queries exactly. No computability or resource bound is imposed on the
identifier. Language indices and text positions start at zero.

The equality `Set.range w = languages targetIndex` says that a text contains only target
examples and eventually contains every target element; repetitions are allowed. One identifier
is chosen before the target and text, and its output eventually stabilizes to one fixed correct
index. Function-valued convergence is implied by Gold convergence, and is equivalent for the
same identifier when the naming is injective. If two distinct indices name the same target,
outputting them alternately by prefix-length parity converges in language but never in index.
Languages need not be infinite; infinitude belongs to the generation-in-the-limit setting.

Sources: E. M. Gold, "Language Identification in the Limit", Information and Control 10
(1967); D. Angluin, "Inductive Inference of Formal Languages from Positive Data", Information
and Control 45 (1980); J. Li, V. Raman, and A. Tewari, "Generation through the Lens of Learning
Theory", COLT (2025), https://arxiv.org/abs/2410.13714. -/
theorem_wanted identification_in_limit_specification
    {U : Type*} [Countable U] (languages : ℕ → Set U)
    (hNonempty : ∀ index : ℕ, (languages index).Nonempty)
    (oracle : ℕ → U → Bool)
    (hOracle : ∀ index : ℕ, ∀ word : U, oracle index word = true ↔ word ∈ languages index) :
    (IdentifiableInLimit languages ↔
      ∃ identifier : List U → ℕ, ∀ targetIndex : ℕ, ∀ w : ℕ → U,
        Set.range w = languages targetIndex →
        ∃ cutoff index : ℕ, languages index = languages targetIndex ∧
          ∀ t : ℕ, cutoff ≤ t → identifier (positivePrefix w t) = index) ∧
    (∀ identifier : List U → ℕ,
      IdentifiesInLimit languages identifier →
        IdentifiesLanguagesInLimit languages identifier) ∧
    (Function.Injective languages → ∀ identifier : List U → ℕ,
      IdentifiesInLimit languages identifier ↔
        IdentifiesLanguagesInLimit languages identifier) ∧
    (∀ i j : ℕ, i ≠ j → languages i = languages j →
      ∀ w : ℕ → U, Set.range w = languages i →
        LanguageConverges languages
          (fun examples => if examples.length % 2 = 0 then i else j) (languages i) w ∧
        ¬ IndexConverges languages
          (fun examples => if examples.length % 2 = 0 then i else j) (languages i) w)

end WantedExt.ComputerScience.IdentificationInTheLimit
