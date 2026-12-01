/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassingWL
import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for GNNs bounded by 1-WL -/

set_option autoImplicit false

namespace CSLibExtTest.MachineLearning.NeuralNetworks.GraphMessagePassingWL

open CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

universe u

-- The six-cycle: `i` is adjacent to `i ± 1 mod 6`.
private def cycle6 : SimpleGraph (Fin 6) where
  Adj v w := (v.val + 1) % 6 = w.val ∨ (w.val + 1) % 6 = v.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by
    rcases h with h | h <;> omega⟩

private instance : DecidableRel cycle6.Adj := fun v w => by
  change Decidable ((v.val + 1) % 6 = w.val ∨ (w.val + 1) % 6 = v.val)
  infer_instance

-- Two disjoint triangles on `{0, 1, 2}` and `{3, 4, 5}`.
private def twoTri : SimpleGraph (Fin 6) where
  Adj v w := v.val / 3 = w.val / 3 ∧ v ≠ w
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun heq => h.2 heq.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private instance : DecidableRel twoTri.Adj := fun v w => by
  change Decidable (v.val / 3 = w.val / 3 ∧ v ≠ w)
  infer_instance

-- Both graphs are 2-regular.
private theorem cycle6_reg : ∀ v, ((cycle6.neighborFinset v).val.card) = 2 := by
  decide

private theorem twoTri_reg : ∀ w, ((twoTri.neighborFinset w).val.card) = 2 := by
  decide

-- One WL refinement step, definitionally.
private theorem cycle6_step {C : Type u} (c0 : C) (k : ℕ) (v : Fin 6) :
    wlColor cycle6 (fun _ => c0) (k + 1) v =
      (wlColor cycle6 (fun _ => c0) k v,
        (cycle6.neighborFinset v).val.map (wlColor cycle6 (fun _ => c0) k)) := rfl

private theorem twoTri_step {C : Type u} (c0 : C) (k : ℕ) (w : Fin 6) :
    wlColor twoTri (fun _ => c0) (k + 1) w =
      (wlColor twoTri (fun _ => c0) k w,
        (twoTri.neighborFinset w).val.map (wlColor twoTri (fun _ => c0) k)) := rfl

-- With constant initial colors, every vertex on either graph shares one color per round.
private theorem unif {C : Type u} (c0 : C) :
    ∀ k, ∃ c, (∀ v, wlColor cycle6 (fun _ => c0) k v = c) ∧
      (∀ w, wlColor twoTri (fun _ => c0) k w = c) := by
  intro k
  induction k with
  | zero => exact ⟨c0, fun _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨c, hcG, hcT⟩ := ih
    have eG : wlColor cycle6 (fun _ => c0) k = fun _ => c := funext hcG
    have eT : wlColor twoTri (fun _ => c0) k = fun _ => c := funext hcT
    refine ⟨(c, Multiset.replicate 2 c), ?_, ?_⟩
    · intro v
      rw [cycle6_step, eG, Multiset.map_const', cycle6_reg]
    · intro w
      rw [twoTri_step, eT, Multiset.map_const', twoTri_reg]

-- The color multisets agree at every depth.
private theorem c6_t2_colors {C : Type u} (c0 : C) (k : ℕ) :
    wlColors cycle6 (fun _ => c0) k = wlColors twoTri (fun _ => c0) k := by
  obtain ⟨c, hcG, hcT⟩ := unif c0 k
  have eG : wlColor cycle6 (fun _ => c0) k = fun _ => c := funext hcG
  have eT : wlColor twoTri (fun _ => c0) k = fun _ => c := funext hcT
  simp only [wlColors, eG, eT]

-- Hence every GNN gives them equal embeddings, at several depths.
example {C : Type u} {F : ℕ → Type u} (c0 : C)
    (layers : (k : ℕ) → Layer (F k) (F (k + 1))) (φ0 : C → F 0)
    {O : Type*} (readout : Multiset (F 0) → O) :
    graphEmbedding cycle6 layers (φ0 ∘ fun _ => c0) 0 readout =
      graphEmbedding twoTri layers (φ0 ∘ fun _ => c0) 0 readout :=
  graphEmbedding_eq_of_wlColors_eq cycle6 twoTri layers φ0 (fun _ => c0)
    (fun _ => c0) 0 readout (c6_t2_colors c0 0)

example {C : Type u} {F : ℕ → Type u} (c0 : C)
    (layers : (k : ℕ) → Layer (F k) (F (k + 1))) (φ0 : C → F 0)
    {O : Type*} (readout : Multiset (F 1) → O) :
    graphEmbedding cycle6 layers (φ0 ∘ fun _ => c0) 1 readout =
      graphEmbedding twoTri layers (φ0 ∘ fun _ => c0) 1 readout :=
  graphEmbedding_eq_of_wlColors_eq cycle6 twoTri layers φ0 (fun _ => c0)
    (fun _ => c0) 1 readout (c6_t2_colors c0 1)

example {C : Type u} {F : ℕ → Type u} (c0 : C)
    (layers : (k : ℕ) → Layer (F k) (F (k + 1))) (φ0 : C → F 0)
    {O : Type*} (readout : Multiset (F 2) → O) :
    graphEmbedding cycle6 layers (φ0 ∘ fun _ => c0) 2 readout =
      graphEmbedding twoTri layers (φ0 ∘ fun _ => c0) 2 readout :=
  graphEmbedding_eq_of_wlColors_eq cycle6 twoTri layers φ0 (fun _ => c0)
    (fun _ => c0) 2 readout (c6_t2_colors c0 2)

example {C : Type u} {F : ℕ → Type u} (c0 : C)
    (layers : (k : ℕ) → Layer (F k) (F (k + 1))) (φ0 : C → F 0)
    {O : Type*} (readout : Multiset (F 3) → O) :
    graphEmbedding cycle6 layers (φ0 ∘ fun _ => c0) 3 readout =
      graphEmbedding twoTri layers (φ0 ∘ fun _ => c0) 3 readout :=
  graphEmbedding_eq_of_wlColors_eq cycle6 twoTri layers φ0 (fun _ => c0)
    (fun _ => c0) 3 readout (c6_t2_colors c0 3)

example {C : Type u} {F : ℕ → Type u} (c0 : C)
    (layers : (k : ℕ) → Layer (F k) (F (k + 1))) (φ0 : C → F 0)
    {O : Type*} (readout : Multiset (F 10) → O) :
    graphEmbedding cycle6 layers (φ0 ∘ fun _ => c0) 10 readout =
      graphEmbedding twoTri layers (φ0 ∘ fun _ => c0) 10 readout :=
  graphEmbedding_eq_of_wlColors_eq cycle6 twoTri layers φ0 (fun _ => c0)
    (fun _ => c0) 10 readout (c6_t2_colors c0 10)

-- The complete graph on four vertices.
private def k4 : SimpleGraph (Fin 4) := ⊤

private instance : DecidableRel k4.Adj := fun v w => decidable_of_iff (v ≠ w) (by rfl)

-- The four-cycle.
private def cycle4 : SimpleGraph (Fin 4) where
  Adj v w := (v.val + 1) % 4 = w.val ∨ (w.val + 1) % 4 = v.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by
    rcases h with h | h <;> omega⟩

private instance : DecidableRel cycle4.Adj := fun v w => by
  change Decidable ((v.val + 1) % 4 = w.val ∨ (w.val + 1) % 4 = v.val)
  infer_instance

private theorem hk0 : k4.neighborFinset 0 = {1, 2, 3} := by
  rw [SimpleGraph.neighborFinset_eq_filter]; decide

private theorem hk1 : k4.neighborFinset 1 = {0, 2, 3} := by
  rw [SimpleGraph.neighborFinset_eq_filter]; decide

private theorem hk2 : k4.neighborFinset 2 = {0, 1, 3} := by
  rw [SimpleGraph.neighborFinset_eq_filter]; decide

private theorem hk3 : k4.neighborFinset 3 = {0, 1, 2} := by
  rw [SimpleGraph.neighborFinset_eq_filter]; decide

private theorem hc0 : cycle4.neighborFinset 0 = {1, 3} := by
  rw [SimpleGraph.neighborFinset_eq_filter]; decide

private theorem hc1 : cycle4.neighborFinset 1 = {0, 2} := by
  rw [SimpleGraph.neighborFinset_eq_filter]; decide

private theorem hc2 : cycle4.neighborFinset 2 = {1, 3} := by
  rw [SimpleGraph.neighborFinset_eq_filter]; decide

private theorem hc3 : cycle4.neighborFinset 3 = {0, 2} := by
  rw [SimpleGraph.neighborFinset_eq_filter]; decide

-- 1-WL separates K4 from C4 at round one: degrees three against two.
example : wlDistinguishesAt k4 cycle4 (fun _ => (0 : ℕ)) (fun _ => (0 : ℕ)) 1 := by
  have hK (v : Fin 4) : wlColor k4 (fun _ => (0 : ℕ)) 1 v =
      ((0 : ℕ), ([0, 0, 0] : Multiset ℕ)) := by
    fin_cases v <;>
      simp [wlColor, nodeFeatures, Layer.step, neighborFeatures, hk0, hk1, hk2, hk3] <;>
      rfl
  have hC (v : Fin 4) : wlColor cycle4 (fun _ => (0 : ℕ)) 1 v =
      ((0 : ℕ), ([0, 0] : Multiset ℕ)) := by
    fin_cases v <;>
      simp [wlColor, nodeFeatures, Layer.step, neighborFeatures, hc0, hc1, hc2, hc3] <;>
      rfl
  have hne :
      (Finset.univ : Finset (Fin 4)).val.map
          (fun _ => ((0 : ℕ), ([0, 0, 0] : Multiset ℕ))) ≠
        (Finset.univ : Finset (Fin 4)).val.map
          (fun _ => ((0 : ℕ), ([0, 0] : Multiset ℕ))) := by
    decide
  have eK : wlColors k4 (fun _ => (0 : ℕ)) 1 =
      (Finset.univ : Finset (Fin 4)).val.map
        (fun _ => ((0 : ℕ), ([0, 0, 0] : Multiset ℕ))) :=
    Multiset.map_congr rfl (fun v _ => hK v)
  have eC : wlColors cycle4 (fun _ => (0 : ℕ)) 1 =
      (Finset.univ : Finset (Fin 4)).val.map
        (fun _ => ((0 : ℕ), ([0, 0] : Multiset ℕ))) :=
    Multiset.map_congr rfl (fun v _ => hC v)
  simp only [wlDistinguishesAt, eK, eC]
  exact hne

-- At round zero the constant color multisets agree.
example : ¬ wlDistinguishesAt k4 cycle4 (fun _ => (0 : ℕ)) (fun _ => (0 : ℕ)) 0 := by
  intro hcon
  exact hcon rfl

-- Mean aggregation over rational features.
private def meanLayer : Layer ℚ ℚ where
  Message := ℚ
  aggregate := fun s => s.sum / (s.card : ℚ)
  combine := (· + ·)

private def meanLayers (_ : ℕ) : Layer ℚ ℚ := meanLayer

-- Depth-one mean features are constantly `2` on both graphs.
private theorem mean1K :
    nodeFeatures (F := fun _ => ℚ) k4 meanLayers (fun _ => (1 : ℚ)) 1 =
      fun _ => 2 := by
  funext v
  fin_cases v <;>
    simp [nodeFeatures, Layer.step, neighborFeatures, meanLayers, meanLayer,
      hk0, hk1, hk2, hk3] <;>
    norm_num

private theorem mean1C :
    nodeFeatures (F := fun _ => ℚ) cycle4 meanLayers (fun _ => (1 : ℚ)) 1 =
      fun _ => 2 := by
  funext v
  fin_cases v <;>
    simp [nodeFeatures, Layer.step, neighborFeatures, meanLayers, meanLayer,
      hc0, hc1, hc2, hc3] <;>
    norm_num

-- Depth-one mean-aggregation feature multisets agree ...
private theorem k4_c4_mean1 :
    (Finset.univ.val.map
        (nodeFeatures (F := fun _ => ℚ) k4 meanLayers (fun _ => (1 : ℚ)) 1) :
      Multiset ℚ) =
      Finset.univ.val.map
        (nodeFeatures (F := fun _ => ℚ) cycle4 meanLayers (fun _ => (1 : ℚ)) 1) := by
  rw [mean1K, mean1C]

-- ... so every readout gives equal depth-one embeddings ...
example {O : Type*} (readout : Multiset ℚ → O) :
    graphEmbedding (F := fun _ => ℚ) k4 meanLayers (fun _ => (1 : ℚ)) 1 readout =
      graphEmbedding (F := fun _ => ℚ) cycle4 meanLayers (fun _ => (1 : ℚ)) 1
        readout := by
  simp only [graphEmbedding, k4_c4_mean1]

-- ... and likewise at depth zero.
private theorem k4_c4_mean0 :
    (Finset.univ.val.map
        (nodeFeatures (F := fun _ => ℚ) k4 meanLayers (fun _ => (1 : ℚ)) 0) :
      Multiset ℚ) =
      Finset.univ.val.map
        (nodeFeatures (F := fun _ => ℚ) cycle4 meanLayers (fun _ => (1 : ℚ)) 0) := by
  simp only [nodeFeatures]

example {O : Type*} (readout : Multiset ℚ → O) :
    graphEmbedding (F := fun _ => ℚ) k4 meanLayers (fun _ => (1 : ℚ)) 0 readout =
      graphEmbedding (F := fun _ => ℚ) cycle4 meanLayers (fun _ => (1 : ℚ)) 0
        readout := by
  simp only [graphEmbedding, k4_c4_mean0]

-- Figure 3c: `[a, b]` and `[a, a, b, b]` differ but have the same mean.
example (a b : ℚ) : ([a, b] : Multiset ℚ) ≠ [a, a, b, b] ∧
    (([a, b] : Multiset ℚ).sum / 2 = ([a, a, b, b] : Multiset ℚ).sum / 4) := by
  have hcard2 : (([a, b] : Multiset ℚ).card) = 2 := by simp
  have hcard4 : (([a, a, b, b] : Multiset ℚ).card) = 4 := by simp
  have hsum2 : (([a, b] : Multiset ℚ).sum) = a + b := by simp
  have hsum4 : (([a, a, b, b] : Multiset ℚ).sum) = 2 * a + 2 * b := by
    simp
    ring
  refine ⟨?_, ?_⟩
  · intro hcon
    have h := congrArg Multiset.card hcon
    simp [hcard2, hcard4] at h
  · rw [hsum2, hsum4]
    ring

-- A single edge and the empty graph on two vertices.
private def edge : SimpleGraph (Fin 2) := ⊤
private def empty : SimpleGraph (Fin 2) := ⊥

private instance : DecidableRel edge.Adj := fun v w => decidable_of_iff (v ≠ w) (by rfl)
private instance : DecidableRel empty.Adj := fun v w => decidable_of_iff False (by rfl)

private theorem he0 : edge.neighborFinset 0 = {1} := by
  rw [SimpleGraph.neighborFinset_eq_filter]; decide

private theorem he1 : edge.neighborFinset 1 = {0} := by
  rw [SimpleGraph.neighborFinset_eq_filter]; decide

private theorem hb (v : Fin 2) : empty.neighborFinset v = ∅ :=
  SimpleGraph.neighborFinset_bot v

-- Sum aggregation over natural features.
private def sumLayer : Layer ℕ ℕ where
  Message := ℕ
  aggregate := Multiset.sum
  combine := (· + ·)

private def sumLayers (_ : ℕ) : Layer ℕ ℕ := sumLayer

-- Depth-one features: `2` on the edge endpoints, `1` on isolated vertices.
private theorem sepE :
    nodeFeatures (F := fun _ => ℕ) edge sumLayers
        ((fun _ => (1 : ℕ)) ∘ (fun _ => (0 : ℕ))) 1 = fun _ => 2 := by
  funext v
  fin_cases v <;>
    simp [nodeFeatures, Layer.step, neighborFeatures, sumLayers, sumLayer,
      Function.comp_apply, he0, he1]

private theorem sepB :
    nodeFeatures (F := fun _ => ℕ) empty sumLayers
        ((fun _ => (1 : ℕ)) ∘ (fun _ => (0 : ℕ))) 1 = fun _ => 1 := by
  funext v
  fin_cases v <;>
    simp [nodeFeatures, Layer.step, neighborFeatures, sumLayers, sumLayer,
      Function.comp_apply, hb]

-- A concrete GNN separates the edge from the empty graph at depth one ...
private theorem edge_empty_sep :
    graphEmbedding (F := fun _ => ℕ) edge sumLayers
          ((fun _ => (1 : ℕ)) ∘ (fun _ => (0 : ℕ))) 1 Multiset.sum ≠
      graphEmbedding (F := fun _ => ℕ) empty sumLayers
        ((fun _ => (1 : ℕ)) ∘ (fun _ => (0 : ℕ))) 1 Multiset.sum := by
  simp only [graphEmbedding, sepE, sepB]
  decide

-- ... hence 1-WL distinguishes them at round one.
example : wlDistinguishesAt edge empty (fun _ => (0 : ℕ)) (fun _ => (0 : ℕ)) 1 :=
  wlDistinguishesAt_of_graphEmbedding_ne edge empty sumLayers (fun _ => (1 : ℕ))
    (fun _ => (0 : ℕ)) (fun _ => (0 : ℕ)) 1 Multiset.sum edge_empty_sep

-- A single isolated vertex.
private def single : SimpleGraph (Fin 1) := ⊥

private instance : DecidableRel single.Adj := fun v w => decidable_of_iff False (by rfl)

-- Depth zero is the initial map on both sides.
example :
    nodeFeatures (F := fun _ => ℕ) edge sumLayers
        ((fun _ => (1 : ℕ)) ∘ (fun _ => (0 : ℕ))) 0 =
      wlDecode sumLayers (fun _ => (1 : ℕ)) 0 ∘
        wlColor edge (fun _ => (0 : ℕ)) 0 :=
  nodeFeatures_eq_wlDecode_comp edge sumLayers (fun _ => (1 : ℕ)) (fun _ => (0 : ℕ)) 0

-- The empty graph at positive depth.
example :
    nodeFeatures (F := fun _ => ℕ) empty sumLayers
        ((fun _ => (1 : ℕ)) ∘ (fun _ => (0 : ℕ))) 2 =
      wlDecode sumLayers (fun _ => (1 : ℕ)) 2 ∘
        wlColor empty (fun _ => (0 : ℕ)) 2 :=
  nodeFeatures_eq_wlDecode_comp empty sumLayers (fun _ => (1 : ℕ)) (fun _ => (0 : ℕ)) 2

-- A single isolated vertex.
example :
    nodeFeatures (F := fun _ => ℕ) single sumLayers
        ((fun _ => (1 : ℕ)) ∘ (fun _ => (0 : ℕ))) 1 =
      wlDecode sumLayers (fun _ => (1 : ℕ)) 1 ∘
        wlColor single (fun _ => (0 : ℕ)) 1 :=
  nodeFeatures_eq_wlDecode_comp single sumLayers (fun _ => (1 : ℕ)) (fun _ => (0 : ℕ)) 1

#print axioms nodeFeatures_eq_wlDecode_comp
#print axioms graphEmbedding_eq_of_wlColors_eq
#print axioms wlDistinguishesAt_of_graphEmbedding_ne

end CSLibExtTest.MachineLearning.NeuralNetworks.GraphMessagePassingWL
