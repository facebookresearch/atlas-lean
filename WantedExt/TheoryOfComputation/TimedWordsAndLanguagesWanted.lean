/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Timed.TimedWord

@[expose] public section

namespace Cslib.TimedWordsAndLanguagesWanted

open Cslib.Timed

/-- **Timed words and timed languages.** Identify time sequences with infinite sequences of
positive real timestamps that increase consecutively and are unbounded above, and identify timed
words over a finite alphabet with pairs of infinite words and time sequences. Timed languages
are sets of these timed words; an infinite word belongs to `untime L` exactly when some time
sequence pairs it with a member of `L`. Both equivalences preserve the displayed components.

Index `0` denotes the source's first event. The default `strict = true` requires strict increase;
`strict = false` permits coincident timestamps while retaining positivity and unboundedness.
The source remarks that its timed-automata results also hold under this weak convention.
No alphabet nonemptiness is required.

Source: R. Alur and D. L. Dill, "A theory of timed automata", *Theoretical Computer Science*
126(2) (1994), 183–235, Definition 3.1, the remark following it, and Definition 3.3. -/
public def_wanted timed_words_and_languages_wanted (α : Type*) [Finite α]
    (strict : Bool := true) :
    { timeEquiv : TimeSequence strict ≃
        { τ : ℕ → ℝ //
          (∀ n : ℕ, 0 < τ n) ∧
          (if strict then ∀ n : ℕ, τ n < τ (n + 1)
            else ∀ n : ℕ, τ n ≤ τ (n + 1)) ∧
          (∀ t : ℝ, ∃ n : ℕ, t < τ n) } //
      ∀ τ : TimeSequence strict, (timeEquiv τ).val = τ.stamp } ×
    { wordEquiv : TimedWord α strict ≃ ωSequence α × TimeSequence strict //
      (∀ w : TimedWord α strict, wordEquiv w = (w.letters, w.time)) ∧
      (∀ (L : TimedLanguage α strict) (σ : ωSequence α),
        σ ∈ untime L ↔ ∃ τ : TimeSequence strict, wordEquiv.symm (σ, τ) ∈ L) }

end Cslib.TimedWordsAndLanguagesWanted
