/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.SmithInertia

namespace SmithInertiaTest
open SimpleGraph SimpleGraph.SmithInertia

private lemma readResult {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ × ℕ × ℕ} (h : classify G = some t) : inertia G = t := by
  rw [classify_spec] at h; split at h
  · exact Option.some.inj h
  · contradiction

-- Three unequal parts of sizes 1, 2 and 3; two additional labels are isolated. The graph
-- is neither connected nor regular, and counting vertices instead of parts gets the rank wrong.
private def part (v : Fin 8) : Option (Fin 3) :=
  if v = 0 then some 0 else if v.val ≤ 2 then some 1 else if v.val ≤ 5 then some 2 else none
private def tripartite : SimpleGraph (Fin 8) where
  Adj u v := (part u).isSome ∧ (part v).isSome ∧ part u ≠ part v
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2 rfl⟩
private instance instDecTripartite : DecidableRel tripartite.Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ≠ _))
example : (rows tripartite).card = 3 := by decide +kernel
example : inertia tripartite = (1, 2, 5) := readResult _ (by decide +kernel)

-- K₂ plus an isolate has exactly one positive eigenvalue but is not complete multipartite
-- on the full label set. The isolated vertex breaks transitivity of nonadjacency.
private def oneEdge : SimpleGraph (Fin 3) := fromRel (fun u v => u = 0 ∧ v = 1)
private instance instDecOneEdge : DecidableRel oneEdge.Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))
example : inertia oneEdge = (1, 1, 1) := readResult _ (by decide +kernel)
example : ¬ oneEdge.IsCompleteMultipartite := by
  intro h
  exact h.trans 0 2 1 (by decide) (by decide) (by decide)
example : inertia (⊥ : SimpleGraph (Fin 3)) = (0, 0, 3) := readResult _ (by decide +kernel)
example : inertia (⊥ : SimpleGraph (Fin 0)) = (0, 0, 0) := readResult _ (by decide +kernel)

-- Zero, one, or two optional edges give 2K₂, P₄, and the paw. The witness search identifies
-- a concrete four-tuple, while the spectral theorem distinguishes the full (2,2,0) inertia.
private instance instDecPattern (p q : Bool) : DecidableRel (pattern p q).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))
example (p q : Bool) : inertia (pattern p q) = (2, 2, 0) := inertia_pattern p q
example : (0, 1, 2, 3) ∈ witnesses (pattern true false) := by decide +kernel
example : classify (pattern false false) = none ∧ classify (pattern false true) = none ∧
    classify (pattern true true) = none := by decide +kernel

-- The two disjoint edges are a subgraph of K₄, but not an induced one. Their presence as
-- ordinary edges cannot certify two positive eigenvalues in the larger graph.
example : pattern false false ≤ (⊤ : SimpleGraph (Fin 4)) ∧
    inertia (⊤ : SimpleGraph (Fin 4)) = (1, 3, 0) :=
  ⟨le_top, readResult _ (by decide +kernel)⟩

end SmithInertiaTest
