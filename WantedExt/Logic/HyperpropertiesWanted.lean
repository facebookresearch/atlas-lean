/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Stream.Defs
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace MathlibExt.Logic.HyperpropertiesWanted

/-- Satisfaction, hypersafety, `k`-safety, and hyperliveness for hyperproperties over `State`.
A hyperproperty is a `Set (Set (Stream' State))`, where `Stream' State` is an infinite trace.
The requested data consists of the satisfaction relation and the three classifiers, together
with their defining specifications. Each observed finite prefix may be realized by a different
trace, and the observation need not describe every trace of the system. The `k` bound counts
observed prefixes, not their lengths. No nonemptiness assumptions are imposed.

Source: M. R. Clarkson and F. B. Schneider, "Hyperproperties", Journal of Computer Security
18(6):1157–1210 (2010), §§2–5.
-/
public def_wanted hyperproperties (State : Type*) :
    Σ satisfies : Set (Set (Stream' State)) → Set (Stream' State) → Prop,
    Σ isHypersafety : Set (Set (Stream' State)) → Prop,
    Σ isKSafety : ℕ → Set (Set (Stream' State)) → Prop,
    { isHyperliveness : Set (Set (Stream' State)) → Prop //
      (∀ (H : Set (Set (Stream' State))) (T : Set (Stream' State)),
        satisfies H T ↔ T ∈ H) ∧
      (∀ H : Set (Set (Stream' State)), isHypersafety H ↔
        ∀ T ∉ H, ∃ M : Finset (List State),
          (∀ u ∈ M, ∃ t ∈ T, Stream'.take u.length t = u) ∧
          ∀ T', (∀ u ∈ M, ∃ t ∈ T', Stream'.take u.length t = u) → T' ∉ H) ∧
      (∀ (k : ℕ) (H : Set (Set (Stream' State))), isKSafety k H ↔
        ∀ T ∉ H, ∃ M : Finset (List State), M.card ≤ k ∧
          (∀ u ∈ M, ∃ t ∈ T, Stream'.take u.length t = u) ∧
          ∀ T', (∀ u ∈ M, ∃ t ∈ T', Stream'.take u.length t = u) → T' ∉ H) ∧
      (∀ H : Set (Set (Stream' State)), isHyperliveness H ↔
        ∀ M : Finset (List State), ∃ T ∈ H,
          ∀ u ∈ M, ∃ t ∈ T, Stream'.take u.length t = u) }

end MathlibExt.Logic.HyperpropertiesWanted
