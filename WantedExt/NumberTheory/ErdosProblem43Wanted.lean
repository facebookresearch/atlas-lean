/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 43
-/
module

public import MathlibExt.Combinatorics.Additive.Sidon
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Batteries.Util.ProofWanted

@[expose] public section

open Asymptotics Filter
open scoped Pointwise

namespace MathlibExt.NumberTheory.ErdosProblem43Wanted

/-! Source record `FC-ErdosProblem43`, ported from FormalConjectures
`ErdosProblems/43.lean` (`theorem erdos_43.parts.i/ii`) and checked
against erdosproblems.com/43. `Set.IsSidon` is MathlibExt's. Difference
sets are pointwise on the integer coercions (`diffSet`), not Finset
set-difference. Status: claimed not to hold (unrefereed) (both parts; via Problem 42 and
Barreto). The historical positive propositions are preserved as
`conjectureI`/`conjectureII`; their disproofs are the unregistered
companion `disprovedForm`. -/

/-- Pointwise difference set of a finset of naturals, via integers. -/
noncomputable def diffSet (A : Finset ℕ) : Set ℤ :=
  (A.image Int.ofNat : Set ℤ) - (A.image Int.ofNat : Set ℤ)

open Classical in
/-- The maximum size of a Sidon set in the supplied `Finset`. -/
noncomputable def maxSidonSubsetCard (A : Finset ℕ) : ℕ :=
  (A.powerset.filter fun B : Finset ℕ ↦ Set.IsSidon (B : Set ℕ)).sup Finset.card

/-- The largest Sidon initial segment. -/
noncomputable abbrev f (N : ℕ) : ℕ := maxSidonSubsetCard (Finset.Icc 1 N)

/-- Disjoint-difference Sidon pairs beat the optimum by no constant. -/
def conjectureI : Prop :=
  ∃ C : ℝ, ∀ᶠ N in atTop, ∀ (A B : Finset ℕ),
    A ⊆ Finset.Icc 1 N →
    B ⊆ Finset.Icc 1 N →
    Set.IsSidon (A : Set ℕ) →
    Set.IsSidon (B : Set ℕ) →
    diffSet A ∩ diffSet B = {0} →
    ((A.card.choose 2 + B.card.choose 2 : ℕ) : ℝ) ≤ ((f N).choose 2 : ℝ) + C

/-- Disjoint-difference Sidon pairs beat the optimum by no positive
proportion. -/
def conjectureII : Prop :=
  ∃ᵉ (c > 0), ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
    ∀ᶠ N in atTop, ∀ (A B : Finset ℕ),
      A ⊆ Finset.Icc 1 N →
      B ⊆ Finset.Icc 1 N →
      Set.IsSidon (A : Set ℕ) →
      Set.IsSidon (B : Set ℕ) →
      A.card = B.card →
      diffSet A ∩ diffSet B = {0} →
      ((A.card.choose 2 + B.card.choose 2 : ℕ) : ℝ) ≤
        (1 - c + o N) * ((f N).choose 2 : ℝ)

/-- Both parts are reported false (companion recording the claimed disproof). -/
def disprovedForm : Prop := ¬ conjectureI ∧ ¬ conjectureII

/--
Claimed not to hold (unrefereed): both parts are reported refuted, and the database status is 'disproved (Lean)'. Part I:
the solution of Problem 42 (database: solved (Lean)) gives, for each M and large N, a B of size
M with disjoint differences next to any Sidon A, in particular a maximum one (|A| = f(N)). So
binom(|B|,2) is unbounded and no constant C works. Part II: Barreto's Bose-Chowla parity
construction (checked) gives, for N = (q^2-1)/2 with q an odd prime power, |A| = |B| and
binom(|A|,2) + binom(|B|,2) >= (1 - o(1)) binom(f(N),2). That defeats every c > 0 and every o(1)
term along those N. MathlibExt Set.IsSidon is the standard definition. This records external
mathematics; no external Lean proof was replayed or imported by this migration. This target is
refuted: Target conjectureI refuted. Both parts are refuted, and the database status is
'disproved (Lean)'. Part I: the solution of Problem 42 (database: solved (Lean)) gives, for each
M and large N, a B of size M with disjoint differences next to any Sidon A, in particular a
maximum one (|A| = f(N)). So binom(|B|,2) is unbounded and no constant C works. Part II:
Barreto's Bose-Chowla parity construction (checked) gives, for N = (q^2-1)/2 with q an odd prime
power, |A| = |B| and binom(|A|,2) + binom(|B|,2) >= (1 - o(1)) binom(f(N),2). That defeats every
c > 0 and every o(1) term along those N. MathlibExt Set.IsSidon is the standard definition.
Source: T. F. Bloom, Erdos Problem #43 (accessed 26 Nov 2026), https://www.erdosproblems.com/43;
Erdos Problems forum thread 43 (K. Barreto), https://www.erdosproblems.com/forum/thread/43; T.
F. Bloom, Erdos Problem #42, https://www.erdosproblems.com/42. Moved from
`OpenConjectures/NumberTheory/ErdosProblem43`.
-/
public theorem_wanted conjectureI_refuted : ¬ conjectureI

/--
Claimed not to hold (unrefereed): both parts are reported refuted, and the database status is 'disproved (Lean)'. Part I:
the solution of Problem 42 (database: solved (Lean)) gives, for each M and large N, a B of size
M with disjoint differences next to any Sidon A, in particular a maximum one (|A| = f(N)). So
binom(|B|,2) is unbounded and no constant C works. Part II: Barreto's Bose-Chowla parity
construction (checked) gives, for N = (q^2-1)/2 with q an odd prime power, |A| = |B| and
binom(|A|,2) + binom(|B|,2) >= (1 - o(1)) binom(f(N),2). That defeats every c > 0 and every o(1)
term along those N. MathlibExt Set.IsSidon is the standard definition. This records external
mathematics; no external Lean proof was replayed or imported by this migration. This target is
refuted: Target conjectureII refuted. Both parts are refuted, and the database status is
'disproved (Lean)'. Part I: the solution of Problem 42 (database: solved (Lean)) gives, for each
M and large N, a B of size M with disjoint differences next to any Sidon A, in particular a
maximum one (|A| = f(N)). So binom(|B|,2) is unbounded and no constant C works. Part II:
Barreto's Bose-Chowla parity construction (checked) gives, for N = (q^2-1)/2 with q an odd prime
power, |A| = |B| and binom(|A|,2) + binom(|B|,2) >= (1 - o(1)) binom(f(N),2). That defeats every
c > 0 and every o(1) term along those N. MathlibExt Set.IsSidon is the standard definition.
Source: T. F. Bloom, Erdos Problem #43 (accessed 26 Nov 2026), https://www.erdosproblems.com/43;
Erdos Problems forum thread 43 (K. Barreto), https://www.erdosproblems.com/forum/thread/43; T.
F. Bloom, Erdos Problem #42, https://www.erdosproblems.com/42. Moved from
`OpenConjectures/NumberTheory/ErdosProblem43`.
-/
public theorem_wanted conjectureII_refuted : ¬ conjectureII

end MathlibExt.NumberTheory.ErdosProblem43Wanted
