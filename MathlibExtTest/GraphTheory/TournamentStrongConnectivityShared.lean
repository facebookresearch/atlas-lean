/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.TournamentStrongConnectivityShared

open MathlibExt.GraphTheory.TournamentStrongConnectivityShared

-- The empty vertex set induces a strongly connected subdigraph.
example {n : ℕ} (T : Fin n → Fin n → Prop) : IsStronglyConnectedOn T ∅ := by
  simp [IsStronglyConnectedOn]

-- A single vertex induces a strongly connected subdigraph.
example {n : ℕ} (T : Fin n → Fin n → Prop) (v : Fin n) : IsStronglyConnectedOn T {v} := by
  intro u hu w hw
  simp only [Finset.mem_singleton] at hu hw
  subst hu hw
  exact Relation.ReflTransGen.refl

-- No vertex set is strongly `k`-connected unless it has more than `k` vertices.
example {n : ℕ} (T : Fin n → Fin n → Prop) (W : Finset (Fin n)) (k : ℕ)
    (h : IsStronglyKConnectedOn T W k) : k < W.card :=
  h.1
