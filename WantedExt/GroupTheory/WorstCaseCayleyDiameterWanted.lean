/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.GroupTheory.AmenableGroup
public import WantedExt.GraphTheory.AMR11Problem33Wanted
public import WantedExt.GroupTheory.AmenableHilbertCompressionOWR3477Problem016Wanted

@[expose] public section

universe u

namespace WantedExt.GroupTheory.WorstCaseCayleyDiameterWanted

/-- A finite subset `S : Finset G` is a symmetric generating set of `G` (without `1`) if it is
the generating set of a `k`-regular undirected simple Cayley graph on `G` for some `k : ℕ`. -/
def IsSymmGen (G : Type u) [Group G] [DecidableEq G] (S : Finset G) : Prop :=
  ∃ (k : ℕ)
    (Γ : MathlibExt.GraphTheory.AMR11Problem33Wanted.AMR11Q33.RegularCayleyGraph G k),
    Γ.gen = S

/-- A natural number `ℓ` is the Cayley diameter of `(G, S)` if every `g : G` has word distance at
most `ℓ` from `1` with respect to `S`, and every smaller `m < ℓ` is strictly exceeded by some `g`. -/
def IsCayleyDiam (G : Type u) [Group G] (S : Finset G) (ℓ : ℕ) : Prop :=
  (∀ g : G,
    MathlibExt.GroupTheory.AmenableHilbertCompressionOWR3477Problem016Wanted.wordDist S 1 g ≤
      (ℓ : ℝ)) ∧
    ∀ m : ℕ, m < ℓ →
      ∃ g : G, (m : ℝ) <
        MathlibExt.GroupTheory.AmenableHilbertCompressionOWR3477Problem016Wanted.wordDist S 1 g

/-- **Worst-case Cayley diameter of a finite group.** Let $G$ be a finite group. For a symmetric
generating set $S \subseteq G \setminus \{1\}$ ($S = S^{-1}$, $\langle S \rangle = G$), the diameter
$\mathrm{diam}(\mathrm{Cay}(G, S))$ is the least $\ell \ge 0$ such that every $g \in G$ is a product
of at most $\ell$ elements of $S$, equivalently the graph diameter of the undirected simple Cayley
graph, captured here as the least bound on the word distances from $1$. The worst-case diameter is
$\mathrm{diam}(G) := \max_{S} \mathrm{diam}(\mathrm{Cay}(G, S))$ over all such $S$, with
$\mathrm{diam}(G) = 0$ when $|G| = 1$; the collection of $S$ is finite and nonempty (containing
$G \setminus \{1\}$), so the maximum exists. Symmetric generation is
`MathlibExt.GraphTheory.AMR11Problem33Wanted.AMR11Q33.RegularCayleyGraph` and word distance is
`MathlibExt.GroupTheory.AmenableHilbertCompressionOWR3477Problem016Wanted.wordDist`.

Sources: L. Babai and Á. Seress, On the diameter of permutation groups, European J. Combin. 13(4)
(1992), 231–243, §1, https://doi.org/10.1016/s0195-6698%2805%2980029-0; H. A. Helfgott and
Á. Seress, On the diameter of permutation groups, Ann. of Math. 179(2) (2014), 611–658, §1.1,
https://doi.org/10.4007/annals.2014.179.2.4 (open copy arXiv:1109.3550, Abstract and §1.1). -/
public def_wanted worstCaseDiameter (G : Type u) [Group G] [Finite G] [DecidableEq G] :
    {d : ℕ //
      (Nat.card G = 1 → d = 0) ∧
      (∃ S : Finset G, IsSymmGen G S ∧ IsCayleyDiam G S d) ∧
      ∀ S : Finset G, IsSymmGen G S → ∀ ℓ : ℕ, IsCayleyDiam G S ℓ → ℓ ≤ d}

end WantedExt.GroupTheory.WorstCaseCayleyDiameterWanted
