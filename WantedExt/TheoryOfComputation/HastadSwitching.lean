/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.TheoryOfComputation.ExtendedSwitchingLemmaWanted

@[expose] public section

namespace Cslib.ExtendedSwitchingLemmaWanted

open Cslib.Logic.LegacyPL

/-- **Håstad's switching lemma for fixed-size restrictions.** Let $F$ be a CNF or DNF on $n$
variables of width at most $k\ge1$. Given $0<p<1/5$ with $pn$ integral, keep exactly $pn$
uniformly chosen variables free and independently assign a fair bit to each other variable.
For each integer $t\ge1$, with probability strictly greater than $1-(10pk)^t$, the restricted
function has both a width-at-most-$t$ CNF and a width-at-most-$t$ DNF on the free variables.

Source: R. Williams, *CS294-152: Lower Bounds*, MIT (2018), [lecture notes on the AC0 switching
lemma](https://people.csail.mit.edu/rrw/cs294-2018/ac0-switching-lemma.txt), the sections on
shrinking depth (the switching lemma) and on its proof (the positive-width convention). -/
public theorem_wanted hastad_switching_lemma {n k t free : ℕ} (F : CKForm) (p : ℝ)
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hvars : F.InVars n) (hwidth : F.WidthLE k)
    (hp : 0 < p) (hp' : p < 1 / 5) (hfree : p * n = free) :
    let satisfies : CKForm → (ℕ → Bool) → Prop
      | .cnf φ, a => CNF.Satisfies a φ
      | .dnf ψ, a => ∃ term ∈ ψ, ∀ l ∈ term, CNFLiteral.Satisfies a l
    1 - (10 * p * k) ^ t < rhoProb n free (fun ρ =>
      ∃ (φ : CNF) (ψ : DNF),
        (∀ clause ∈ φ, clause.length ≤ t ∧ ∀ l ∈ clause, ∃ h : l.1 < n, ρ ⟨l.1, h⟩ = none) ∧
        (∀ term ∈ ψ, term.length ≤ t ∧ ∀ l ∈ term, ∃ h : l.1 < n, ρ ⟨l.1, h⟩ = none) ∧
        ∀ a, (satisfies (F.restrictRho ρ) a ↔ satisfies (.cnf φ) a) ∧
          (satisfies (F.restrictRho ρ) a ↔ satisfies (.dnf ψ) a))

end Cslib.ExtendedSwitchingLemmaWanted
