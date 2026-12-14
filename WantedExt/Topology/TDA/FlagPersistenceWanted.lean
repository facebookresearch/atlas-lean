/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Topology.TDA.FlagPersistence
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Extremal first homology of flag complexes and finite Rips filtrations

All homology groups use rational coefficients. The sharp graph formula is stated on
positive vertex counts; the empty complex has first Betti number zero. The Euclidean
statement is an upper bound, without an attainment assertion in a fixed dimension.
-/

@[expose] public section

open MathlibExt.Topology.TDA

namespace WantedExt.Topology.TDA

/-- On `n ≥ 1` vertices, the first Betti number of every graph's flag complex is at most
`⌊n/2⌋⌈n/2⌉ − (n−1)`, and the balanced complete bipartite graph attains this value. For
an injectively labelled Euclidean cloud with distinct distances on unordered pairs of
points, the same expression bounds the total multiplicity of positive-length degree-one
Rips bars. The cloud's ambient dimension is arbitrary.

Source: Aslam, Ardanza-Trevijano, Xiong, Arsuaga and Sazdanović, *Entropy* 24 (2022),
896, §3, Propositions 3 and 4, https://doi.org/10.3390/e24070896. (not read; unverified) -/
theorem_wanted extremalFlagBettiOne_and_ripsOnePairCount (n : ℕ) (hn : 0 < n) :
    (∀ G : SimpleGraph (Fin n), flagBettiOne G ≤ flagPairBound n) ∧
    flagBettiOne (balancedFlagGraph n) = flagPairBound n ∧
    ∀ (d : ℕ) (p : Fin n ↪ EuclideanSpace ℝ (Fin d)),
      Set.InjOn (fun e : Fin n × Fin n => dist (p e.1) (p e.2)) {e | e.1 < e.2} →
      (ripsOnePairCount p : ℤ) ≤ flagPairBound n

end WantedExt.Topology.TDA
