/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.LTL.FinitePrefix

@[expose] public section

set_option autoImplicit false

namespace Cslib.LTL.Word.FinitePrefixWanted

/-- **Three-valued semantics of LTL on finite prefixes, over the standard alphabet.**
Over the standard alphabet `Set Atom` (letters are sets of true atoms, with atom `a` true at
letter `s` exactly when `a ∈ s`), a finite prefix `u` is satisfied when every infinite
continuation satisfies the formula, violated when every continuation violates it, and
inconclusive otherwise (equivalently, when both a satisfying and a violating continuation
exist). Appending any finite word preserves a definite (satisfied or violated) verdict.
A formula is monitorable when every finite prefix has a finite extension forcing
satisfaction or forcing violation. The alphabet `Set Atom` is nonempty (via `∅`), even when
there are no atoms, so the satisfied and violated cases are disjoint. Verdicts and
monitorability are `Cslib.LTL.Word.prefixVerdict` and `Cslib.LTL.Word.Monitorable`.
Source: A. Bauer, M. Leucker and C. Schallhart, "Runtime verification for LTL and TLTL",
ACM Transactions on Software Engineering and Methodology 20(4), Article 14 (2011). -/
theorem_wanted prefixVerdict_specification {Atom : Type*} (φ : Formula Atom) :
    (∀ u : List (Set Atom),
      prefixVerdict (fun (s : Set Atom) (a : Atom) => a ∈ s) u φ = PrefixVerdict.satisfied ↔
      ∀ w : ωSequence (Set Atom),
        Satisfies (fun (s : Set Atom) (a : Atom) => a ∈ s) (u ++ω w) φ) ∧
    (∀ u : List (Set Atom),
      prefixVerdict (fun (s : Set Atom) (a : Atom) => a ∈ s) u φ = PrefixVerdict.violated ↔
      ∀ w : ωSequence (Set Atom),
        ¬ Satisfies (fun (s : Set Atom) (a : Atom) => a ∈ s) (u ++ω w) φ) ∧
    (∀ u : List (Set Atom),
      prefixVerdict (fun (s : Set Atom) (a : Atom) => a ∈ s) u φ = PrefixVerdict.inconclusive ↔
      (∃ w : ωSequence (Set Atom),
        Satisfies (fun (s : Set Atom) (a : Atom) => a ∈ s) (u ++ω w) φ) ∧
      (∃ w : ωSequence (Set Atom),
        ¬ Satisfies (fun (s : Set Atom) (a : Atom) => a ∈ s) (u ++ω w) φ)) ∧
    (∀ u v : List (Set Atom),
      prefixVerdict (fun (s : Set Atom) (a : Atom) => a ∈ s) u φ ≠ PrefixVerdict.inconclusive →
      prefixVerdict (fun (s : Set Atom) (a : Atom) => a ∈ s) (u ++ v) φ =
        prefixVerdict (fun (s : Set Atom) (a : Atom) => a ∈ s) u φ) ∧
    (Monitorable (fun (s : Set Atom) (a : Atom) => a ∈ s) φ ↔
      ∀ u : List (Set Atom), ∃ v : List (Set Atom),
      (∀ w : ωSequence (Set Atom),
        Satisfies (fun (s : Set Atom) (a : Atom) => a ∈ s) ((u ++ v) ++ω w) φ) ∨
      (∀ w : ωSequence (Set Atom),
        ¬ Satisfies (fun (s : Set Atom) (a : Atom) => a ∈ s) ((u ++ v) ++ω w) φ))

end Cslib.LTL.Word.FinitePrefixWanted
