/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OWR-12481-012`), CC BY 4.0.
# Refining partitions of `S_n` into `t`-cosets (Friedgut; OWR 18/2013)

E. Friedgut, open problem in Oberwolfach Report 18/2013 (Combinatorics and Probability): "A subset
`X` of `S_n` is called a `t`-coset if it is a coset of a stabilizer of `t` points. For example,
the set of all permutations that send 1 to itself and 3 to 7 is a 2-coset. Is it true that any
partition of `S_n` into `t`-cosets is a refinement of a partition into `(t − 1)`-cosets?"

A `t`-coset is the set of permutations taking `t` prescribed distinct points to `t` prescribed
distinct values; left cosets of pointwise stabilizers (`τ · Stab(i₁, …, i_t)`) and right cosets
(`Stab(j₁, …, j_t) · τ`) are exactly these sets.
-/
module

public import Mathlib.Data.Set.Pairwise.Lattice
public import Mathlib.Logic.Equiv.Fin.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Combinatorics.OWR12481Problem012Wanted

/-- `X ⊆ S_n` is a `t`-coset: `X = {σ | σ (i k) = j k for all k}` for injective
`i, j : Fin t → Fin n`. -/
def IsTCoset (n t : ℕ) (X : Set (Equiv.Perm (Fin n))) : Prop :=
  ∃ i j : Fin t → Fin n, Function.Injective i ∧ Function.Injective j ∧
    X = {σ | ∀ k, σ (i k) = j k}

/-- `P` is a partition of `S_n` into `t`-cosets: its blocks are `t`-cosets, pairwise disjoint,
and cover `S_n`. -/
def IsTCosetPartition (n t : ℕ) (P : Set (Set (Equiv.Perm (Fin n)))) : Prop :=
  (∀ X ∈ P, IsTCoset n t X) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ

/-- The partition `P` refines `Q`: every block of `P` lies in some block of `Q`. -/
def Refines {α : Type*} (P Q : Set (Set α)) : Prop :=
  ∀ X ∈ P, ∃ Y ∈ Q, X ⊆ Y

/-- Friedgut's question (OWR 18/2013), affirmative form: for `1 ≤ t ≤ n`, every partition of
`S_n` into `t`-cosets refines some partition of `S_n` into `(t − 1)`-cosets. -/
def conjecture : Prop :=
  ∀ n t : ℕ, 1 ≤ t → t ≤ n → ∀ P : Set (Set (Equiv.Perm (Fin n))),
    IsTCosetPartition n t P → ∃ Q, IsTCosetPartition n (t - 1) Q ∧ Refines P Q

-- Carried source audit `OWR-12481-012` (see the Moved/ record).

/--
Claimed not to hold (unrefereed): refuted at n = 4, t = 2 (inside 1 <= t <= n), shown by exhaustive enumeration.
Lean IsTCoset includes left and right stabilizer cosets, and t = 1 is trivially true (0-coset =
S_n), so the failure is at t = 2. This agrees with Friedgut 2016 (Tardos counterexample to the
weaker form). Single target, refuted. Gap: the OWR 2016 PDF did not open this pass (EMS landing
page only), so the textual quote rests on the earlier registry reading; the enumeration does not
depend on it. This records external mathematics; no external Lean proof was replayed or imported
by this migration. Source: E. Friedgut, Partitioning the symmetric group into cosets,
Oberwolfach Reports 13 (2016), Report 22/2016, p. 1217, https://doi.org/10.4171/owr/2016/22.
Moved from `OpenConjectures/Combinatorics/OWR12481Problem012`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Combinatorics.OWR12481Problem012Wanted
