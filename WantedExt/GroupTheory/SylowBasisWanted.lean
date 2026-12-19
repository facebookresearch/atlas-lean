/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Sylow bases of finite groups

A Sylow basis of a finite group selects a Sylow $p$-subgroup for each prime
divisor $p$ of the group order, with the chosen subgroups permuting pairwise.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Sylow
public import MathlibExt.GroupTheory.PropermutableSubgroup

@[expose] public section

namespace MathlibExt.GroupTheory.SylowBasisWanted

open MathlibExt.GroupTheory.PropermutableSubgroupKourovka18Problem91Wanted (Permutes)

/-- **Pairwise permuting Sylow families.** Let $G$ be a finite group and $P$ a family selecting a
Sylow $p$-subgroup $P_p$ of $G$ for each prime divisor $p$ of $|G|$. The family $P$ is pairwise
permuting when $P_p P_q = P_q P_p$ for all prime divisors $p$ and $q$ of $|G|$, as subsets of $G$
(`Permutes`). -/
def PairwisePermutes {G : Type} [Group G] [Finite G]
    (P : (p : Nat.Primes) → (p : ℕ) ∣ Nat.card G → Sylow p G) : Prop :=
  ∀ (p q : Nat.Primes) (hp : (p : ℕ) ∣ Nat.card G) (hq : (q : ℕ) ∣ Nat.card G),
    Permutes (P p hp).toSubgroup (P q hq).toSubgroup

/-- **Sylow bases of finite groups.** Let $G$ be a finite group. A Sylow basis of $G$ selects a
Sylow $p$-subgroup $P_p$ for each prime divisor $p$ of $|G|$, subject to the pairwise conditions
$P_p P_q = P_q P_p$ for all prime divisors $p$ and $q$ of $|G|$, as subsets of $G$. In Lean, the
family $P$ is a Sylow basis when it is pairwise permuting (`PairwisePermutes`).

Sources: D. J. Rosenbaum, _Beating the Generator-Enumeration Bound for Solvable-Group Isomorphism_,
arXiv:1412.0639v1, §2, Definition 2.2, p. 3, https://arxiv.org/pdf/1412.0639v1; K. Conrad, _Subgroup
series I_, §5, discussion following Theorem 5.29, pp. 22–23 (the setwise condition on the chosen
Sylow subgroups), https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries1.pdf. -/
public def_wanted IsSylowBasis {G : Type} [Group G] [Finite G]
    (P : (p : Nat.Primes) → (p : ℕ) ∣ Nat.card G → Sylow p G) : Prop

end MathlibExt.GroupTheory.SylowBasisWanted
