/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CoveringByCliquesDefs

namespace MetaMathlibExt.Complexity.NPComplete.CoveringByCliques

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : CoveringByCliquesInstance) :
    coveringByCliquesDec (bitEncode i) = true ↔ WellFormed i ∧ CoveringByCliquesFeasible i := by
  simp [coveringByCliquesDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`, with bound `1`. -/
private abbrev edge : CoveringByCliquesInstance := (2, [(0, 1)], 1)

/-- The path `0 - 1 - 2`, with bound `1`. -/
private abbrev path3 : CoveringByCliquesInstance := (3, [(0, 1), (1, 2)], 1)

/-- Both vertices of the single edge form one clique covering it. -/
private theorem edge_feasible (K : ℕ) (hK : 1 ≤ K) :
    CoveringByCliquesFeasible ((2, [(0, 1)], K) : CoveringByCliquesInstance) := by
  refine ⟨1, hK, fun _ => Set.univ, fun _ => ?_, fun u v _ => ⟨0, trivial, trivial⟩⟩
  intro a _ b _ hab
  fin_cases a <;> fin_cases b <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- One clique cannot cover the path `0 - 1 - 2`: it would contain `0, 1, 2`, but `0` and `2` are
not adjacent. -/
private theorem path3_not_feasible : ¬ CoveringByCliquesFeasible path3 := by
  rintro ⟨k, hk, S, hcl, hcov⟩
  obtain ⟨j, h0, h1⟩ := hcov 0 1 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  obtain ⟨j', h1', h2⟩ := hcov 1 2 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have hk1 : k = 1 := by have := j.isLt; change k ≤ 1 at hk; omega
  subst hk1
  rw [Subsingleton.elim j' j] at h2
  have := hcl j h0 h2 (by decide)
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at this

/-- The decision problem accepts the encoding of the single edge. -/
example : coveringByCliquesDec (bitEncode edge) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, edge_feasible 1 le_rfl⟩

/-- It rejects the encoding of the path `0 - 1 - 2`, a well-formed instance that needs two
cliques. -/
example : WellFormed path3 ∧ coveringByCliquesDec (bitEncode path3) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [coveringByCliquesDec, bitDecode_bitEncode, path3_not_feasible]⟩

/-- It rejects a malformed feasible instance: the bound `2` exceeds the single edge, and only the
requirement `K ≤ |E|` rejects it. -/
example : CoveringByCliquesFeasible ((2, [(0, 1)], 2) : CoveringByCliquesInstance) ∧
    coveringByCliquesDec (bitEncode ((2, [(0, 1)], 2) : CoveringByCliquesInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], 2) : CoveringByCliquesInstance) := by
    unfold WellFormed; decide
  exact ⟨edge_feasible 2 (by decide), by simp [coveringByCliquesDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the bound `0`. -/
example : ¬ WellFormed ((2, [(0, 1)], 0) : CoveringByCliquesInstance) := by
  unfold WellFormed; decide

/-- Malformed: an edge listed in both directions. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : CoveringByCliquesInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : coveringByCliquesDec [true] = false := by
  have h : bitDecode (α := CoveringByCliquesInstance) [true] = none := rfl
  simp [coveringByCliquesDec, h]

end MetaMathlibExt.Complexity.NPComplete.CoveringByCliques
