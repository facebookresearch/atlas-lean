/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentDominatingSetPlanarBipartiteSubcubicGirthNineDefs
import Mathlib.Combinatorics.SimpleGraph.Girth

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetPlanarBipartiteSubcubicGirthNine

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : IndependentDominatingSet.IndependentDominatingSetInstance) :
    independentDominatingSetPlanarBipartiteSubcubicGirthNineDec (bitEncode i) = true ↔ WellFormed i ∧ IndependentDominatingSet.IndependentDominatingSetFeasible i := by
  simp [independentDominatingSetPlanarBipartiteSubcubicGirthNineDec, bitDecode_bitEncode]

/-- A single vertex is an independent set that dominates itself. -/
private theorem feasible_one (es : List (ℕ × ℕ)) : IndependentDominatingSet.IndependentDominatingSetFeasible ((1, es, 1) : IndependentDominatingSet.IndependentDominatingSetInstance) :=
  ⟨Finset.univ, by simp, fun v => Or.inl (Finset.mem_univ v),
    fun u _ v _ h => absurd (Subsingleton.elim u v) h⟩

/-- Two vertices without an edge each need to be in the dominating set, so `K = 1` fails. -/
private theorem infeasible_two : ¬ IndependentDominatingSet.IndependentDominatingSetFeasible ((2, [], 1) : IndependentDominatingSet.IndependentDominatingSetInstance) := by
  rintro ⟨S, hS, hdom, -⟩
  have hS' : S.card ≤ 1 := hS
  have hmem : ∀ v, v ∈ S := fun v => (hdom v).resolve_right fun ⟨u, _, h⟩ => by
    simp [IndependentDominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at h
  have := Finset.card_le_card (fun v (_ : v ∈ (Finset.univ : Finset (Fin 2))) => hmem v)
  simp at this
  omega

/-- A graph without edges is bipartite. -/
private theorem isBipartite_nil (n K : ℕ) : (DominatingSet.Graph ((n, [], K) : IndependentDominatingSet.IndependentDominatingSetInstance)).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun h => by simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at h⟩

open Classical in
/-- A graph without edges has every degree `0`. -/
private theorem degree_nil (n K : ℕ) (v : Fin n) : (DominatingSet.Graph ((n, [], K) : IndependentDominatingSet.IndependentDominatingSetInstance)).degree v = 0 :=
  Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun w hw => by
    rw [SimpleGraph.mem_neighborFinset] at hw
    simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at hw)

/-- A graph without edges is planar, with its vertices on the x-axis. -/
private theorem isPlanar_nil (n K : ℕ) : (DominatingSet.Graph ((n, [], K) : IndependentDominatingSet.IndependentDominatingSetInstance)).IsPlanar :=
  Or.inr ⟨fun v => ((v : ℝ), 0), fun a b h => Fin.ext (by simpa using congrArg Prod.fst h),
    fun v w h => by simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at h, fun v w x y h => by simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at h⟩

/-- A graph without edges has no cycle, so its girth is infinite. -/
private theorem egirth_nil (n K : ℕ) : 9 ≤ (DominatingSet.Graph ((n, [], K) : IndependentDominatingSet.IndependentDominatingSetInstance)).egirth := by
  have : DominatingSet.Graph ((n, [], K) : IndependentDominatingSet.IndependentDominatingSetInstance) = ⊥ := by
    ext u v
    simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph]
  simp [this]

/-- A single vertex is an independent set that dominates itself. -/
example : independentDominatingSetPlanarBipartiteSubcubicGirthNineDec (bitEncode ((1, [], 1) : IndependentDominatingSet.IndependentDominatingSetInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold DominatingSet.WellFormed; decide, by decide, by decide, isPlanar_nil _ _, isBipartite_nil _ _, fun v => by rw [degree_nil]; omega, egirth_nil _ _⟩, feasible_one _⟩

/-- Two isolated vertices are rejected with the bound `1`. -/
example :
    WellFormed ((2, [], 1) : IndependentDominatingSet.IndependentDominatingSetInstance) ∧
      independentDominatingSetPlanarBipartiteSubcubicGirthNineDec (bitEncode ((2, [], 1) : IndependentDominatingSet.IndependentDominatingSetInstance)) = false :=
  ⟨⟨by unfold DominatingSet.WellFormed; decide, by decide, by decide, isPlanar_nil _ _, isBipartite_nil _ _, fun v => by rw [degree_nil]; omega, egirth_nil _ _⟩, by simp [independentDominatingSetPlanarBipartiteSubcubicGirthNineDec, bitDecode_bitEncode, infeasible_two]⟩

/-- A bound above the number of vertices is malformed. -/
example : independentDominatingSetPlanarBipartiteSubcubicGirthNineDec (bitEncode ((1, [], 2) : IndependentDominatingSet.IndependentDominatingSetInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 2) : IndependentDominatingSet.IndependentDominatingSetInstance) := fun h => absurd h.2.2.1 (by decide)
  simp [independentDominatingSetPlanarBipartiteSubcubicGirthNineDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : independentDominatingSetPlanarBipartiteSubcubicGirthNineDec [true] = false := by
  have h : bitDecode (α := IndependentDominatingSet.IndependentDominatingSetInstance) [true] = none := rfl
  simp [independentDominatingSetPlanarBipartiteSubcubicGirthNineDec, h]

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetPlanarBipartiteSubcubicGirthNine
