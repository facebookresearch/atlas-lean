/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Index

/-!
# Sylow systems of complements
-/

@[expose] public section

namespace WantedExt.GroupTheory.SylowSystemOfComplementsWanted

universe u

def IsSylowSystem {G : Type u} [Group G] [Finite G]
    (H : {p : ℕ // p.Prime ∧ p ∣ Nat.card G} → Subgroup G) : Prop :=
  ∀ (p : {p : ℕ // p.Prime ∧ p ∣ Nat.card G}) (a m : ℕ),
    Nat.card G = (p : ℕ) ^ a * m → ¬(p : ℕ) ∣ m →
    Nat.card (H p) = m ∧ (H p).index = (p : ℕ) ^ a

/-- **Sylow systems of complements.** For a finite group $G$, let $\pi(G)$ be the primes dividing
$|G|$. Define the type $S$ of Sylow systems in the complement convention by
$S = \{(H_p)_{p \in \pi(G)} \mid \forall p \in \pi(G),\ \forall a,m \in \mathbb{N},\
|G| = p^a m \land p \nmid m \implies |H_p| = m \land [G:H_p] = p^a\}$,
where each $H_p$ is a subgroup of $G$. Thus its elements are families of Hall $p'$-subgroups.

Sources: D. J. Rosenbaum, *Breaking the $n^{\log n}$ Barrier for Solvable-Group Isomorphism*,
arXiv:1205.0642v6 (2013), Appendix B.1, notation preceding Definition B.3 and Definition B.3,
p. 30, https://arxiv.org/pdf/1205.0642v6; K. Conrad, *Subgroup series I*, §5, paragraph between
Theorems 5.24 and 5.25, pp. 21–22,
https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries1.pdf. -/
public def_wanted sylowSystem (G : Type u) [Group G] [Finite G] :
    {S : Type u //
      S = {H : {p : ℕ // p.Prime ∧ p ∣ Nat.card G} → Subgroup G // IsSylowSystem H}}

end WantedExt.GroupTheory.SylowSystemOfComplementsWanted
