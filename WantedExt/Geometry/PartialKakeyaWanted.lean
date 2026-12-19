/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.FraserKakeya
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Basic

/-!
# Partial Kakeya sets over a finite field
-/

@[expose] public section

namespace WantedExt.Geometry.PartialKakeyaWanted

open MathlibExt.Combinatorics.FraserKakeyaWanted.Combinatorics.FraserKakeyaProblem

/-- **Partial Kakeya set.** Let $F$ be a finite field with $q$ elements, $n \ge 1$, and
$\delta, \gamma \in [0, 1]$. A set $K \subseteq F^n$ is a $(\delta, \gamma)$-Kakeya set if
there is a set $L \subseteq F^n$ of at least $\delta q^n$ vectors such that for each
$v \in L$, some $a \in F^n$ satisfies $|K \cap \{a + tv : t \in F\}| \ge \gamma q$.
Here $L$ counts vectors, not directions up to scalar multiple, and the intersection
counts distinct points.

`IsPartialKakeyaSet` is the bundled form of this predicate on $K$: a predicate $P$ on
subsets of $F^n$ together with the equivalence stating that $P\,K$ holds exactly when
such an $L$ exists.

Source: Z. Dvir, _On the size of Kakeya sets in finite fields_, Definition 1.2, p. 2,
https://arxiv.org/pdf/0803.2336v3#page=2. -/
public def_wanted IsPartialKakeyaSet (F : Type) [Field F] [Fintype F] (n : ℕ) (hn : 1 ≤ n)
    (δ γ : ℝ) (hδ : δ ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) :
    {P : Set (Space F n) → Prop //
      ∀ K : Set (Space F n),
        P K ↔
          ∃ L : Set (Space F n),
            δ * (Fintype.card F : ℝ) ^ n ≤ (L.ncard : ℝ) ∧
              ∀ v ∈ L, ∃ a : Space F n,
                γ * (Fintype.card F : ℝ) ≤ ((K ∩ affineLine a v).ncard : ℝ)}

end WantedExt.Geometry.PartialKakeyaWanted
