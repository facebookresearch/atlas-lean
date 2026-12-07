/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassingWLEquality
import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassingWL
import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for injective GNNs matching 1-WL at fixed depth -/

set_option autoImplicit false

namespace CSLibExtTest.MachineLearning.NeuralNetworks.GraphMessagePassingWLEquality

open CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

universe u

-- The path on five vertices: `0 — 1 — 2 — 3 — 4`.
private def path5 : SimpleGraph (Fin 5) where
  Adj v w := v.val + 1 = w.val ∨ w.val + 1 = v.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by
    rcases h with h | h <;> omega⟩

private instance : DecidableRel path5.Adj := fun v w => by
  change Decidable (v.val + 1 = w.val ∨ w.val + 1 = v.val)
  infer_instance

-- A triangle on `{0, 1, 2}` disjoint from an edge on `{3, 4}`.
private def triEdge : SimpleGraph (Fin 5) where
  Adj v w := v.val / 3 = w.val / 3 ∧ v ≠ w
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun heq => h.2 heq.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private instance : DecidableRel triEdge.Adj := fun v w => by
  change Decidable (v.val / 3 = w.val / 3 ∧ v ≠ w)
  infer_instance

-- United at depth one: equal degree multisets give equal round-one colors.
private theorem p5_te_united1 :
    ¬ wlDistinguishesAt path5 triEdge (fun _ => (0:ℕ)) (fun _ => (0:ℕ)) 1 := by
  intro hcon
  apply hcon
  simp only [wlColors, wlColor, nodeFeatures, Layer.step, neighborFeatures, id,
    WLColor]
  decide

-- Separated at depth two: the path centre and the triangle vertices share the
-- same round-two colour; the graphs separate at the path vertices adjacent to a
-- leaf and at the leaves themselves, whose neighbour has degree two in the path
-- but degree one in the disjoint edge.
private theorem p5_te_sep2 :
    wlDistinguishesAt path5 triEdge (fun _ => (0:ℕ)) (fun _ => (0:ℕ)) 2 := by
  simp only [wlDistinguishesAt, wlColors, wlColor, nodeFeatures, Layer.step,
    neighborFeatures, id, WLColor]
  decide

-- Pairing is jointly injective.
private theorem uncurry_mk_injective (α β : Type u) :
    Function.Injective (Function.uncurry (Prod.mk : α → β → α × β)) := by
  intro p q h
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  have h' : (a, b) = (c, d) := h
  rw [Prod.mk.injEq] at h' ⊢
  exact h'

-- Swapped pairing is jointly injective.
private theorem uncurry_swap_injective (α β : Type u) :
    Function.Injective
      (Function.uncurry (fun (x : α) (m : β) => (m, x))) := by
  intro p q h
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  have h' : (b, a) = (d, c) := h
  rw [Prod.mk.injEq] at h' ⊢
  exact ⟨h'.2, h'.1⟩

-- The history layers: features accumulate the full WL history.
private def layersA (k : ℕ) : Layer (WLColor ℕ k) (WLColor ℕ (k + 1)) where
  Message := Multiset (WLColor ℕ k)
  aggregate := id
  combine := Prod.mk

private theorem layersA_agg (i : ℕ) : (layersA i).aggregate = id := rfl

private theorem layersA_comb (i : ℕ) : (layersA i).combine = Prod.mk := rfl

private def φ0A : ℕ → WLColor ℕ 0 := id

private theorem hφ0A : Function.Injective φ0A := Function.injective_id

private theorem haggA (i : ℕ) : Function.Injective (layersA i).aggregate := by
  rw [layersA_agg i]
  exact Function.injective_id

private theorem hcombA (i : ℕ) :
    Function.Injective (Function.uncurry (layersA i).combine) := by
  rw [layersA_comb i]
  exact uncurry_mk_injective _ _

-- Swapped-history features: the neighbor multiset comes before the own
-- feature, so node features are never WL colors.
private def FB : ℕ → Type
  | 0 => ℕ
  | k + 1 => Multiset (FB k) × FB k

private def layersB (k : ℕ) : Layer (FB k) (FB (k + 1)) where
  Message := Multiset (FB k)
  aggregate := id
  combine := fun x m => (m, x)

private theorem layersB_agg (i : ℕ) : (layersB i).aggregate = id := rfl

private theorem layersB_comb (i : ℕ) :
    (layersB i).combine = fun x m => (m, x) := rfl

private def φ0B : ℕ → FB 0 := id

private theorem hφ0B : Function.Injective φ0B := Function.injective_id

private theorem haggB (i : ℕ) : Function.Injective (layersB i).aggregate := by
  rw [layersB_agg i]
  exact Function.injective_id

private theorem hcombB (i : ℕ) :
    Function.Injective (Function.uncurry (layersB i).combine) := by
  rw [layersB_comb i]
  exact uncurry_swap_injective _ _

-- Theorem 3 at depth two under the history layers.
example : graphEmbedding path5 layersA (φ0A ∘ fun _ => (0:ℕ)) 2 id ≠
    graphEmbedding triEdge layersA (φ0A ∘ fun _ => (0:ℕ)) 2 id :=
  graphEmbedding_ne_of_wlDistinguishesAt path5 triEdge layersA φ0A _ _ 2 id
    hφ0A (fun i _ => haggA i) (fun i _ => hcombA i) Function.injective_id
    p5_te_sep2

-- Theorem 3 at depth two under the swapped-history layers.
example : graphEmbedding path5 layersB (φ0B ∘ fun _ => (0:ℕ)) 2 id ≠
    graphEmbedding triEdge layersB (φ0B ∘ fun _ => (0:ℕ)) 2 id :=
  graphEmbedding_ne_of_wlDistinguishesAt path5 triEdge layersB φ0B _ _ 2 id
    hφ0B (fun i _ => haggB i) (fun i _ => hcombB i) Function.injective_id
    p5_te_sep2

-- A path endpoint and a triangle-edge endpoint share depth-one features.
private theorem nodefeat_transfer_h :
    nodeFeatures path5 layersA (φ0A ∘ fun _ => (0:ℕ)) 1 0 =
      nodeFeatures triEdge layersA (φ0A ∘ fun _ => (0:ℕ)) 1 3 := by
  simp only [nodeFeatures, Layer.step, neighborFeatures, layersA, φ0A,
    Function.comp_apply, id, WLColor]
  decide

-- Cross-graph node-level transfer at depth one.
example : wlColor path5 (fun _ => (0:ℕ)) 1 0 =
    wlColor triEdge (fun _ => (0:ℕ)) 1 3 :=
  wlColor_eq_of_nodeFeatures_eq path5 triEdge layersA φ0A _ _ 1 hφ0A
    (fun i _ => haggA i) (fun i _ => hcombA i) nodefeat_transfer_h

-- Depth-one embeddings under the identity readout agree on the pair.
private theorem hembA1 :
    graphEmbedding path5 layersA (φ0A ∘ fun _ => (0:ℕ)) 1 id =
      graphEmbedding triEdge layersA (φ0A ∘ fun _ => (0:ℕ)) 1 id := by
  simp only [graphEmbedding, nodeFeatures, Layer.step, neighborFeatures, layersA,
    φ0A, Function.comp_apply, id, WLColor]
  decide

-- Identity readout: equal embeddings force equal color multisets.
example : wlColors path5 (fun _ => (0:ℕ)) 1 =
    wlColors triEdge (fun _ => (0:ℕ)) 1 :=
  wlColors_eq_of_graphEmbedding_eq path5 triEdge layersA φ0A _ _ 1 id hφ0A
    (fun i _ => haggA i) (fun i _ => hcombA i) Function.injective_id hembA1

-- The four-cycle.
private def cycle4 : SimpleGraph (Fin 4) where
  Adj v w := (v.val + 1) % 4 = w.val ∨ (w.val + 1) % 4 = v.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by
    rcases h with h | h <;> omega⟩

private instance : DecidableRel cycle4.Adj := fun v w => by
  change Decidable ((v.val + 1) % 4 = w.val ∨ (w.val + 1) % 4 = v.val)
  infer_instance

-- Joint injectivity is necessary: the aggregate is the identity on multisets of
-- naturals and the combine conses the vertex feature onto the neighbour
-- multiset. The combine is injective in each argument separately, not jointly.
private def FCons : ℕ → Type
  | 0 => ℕ
  | _ + 1 => Multiset ℕ

private def consLayer : Layer ℕ (Multiset ℕ) where
  Message := Multiset ℕ
  aggregate := id
  combine := fun x m => x ::ₘ m

private def consLayerTail : Layer (Multiset ℕ) (Multiset ℕ) where
  Message := Multiset ℕ
  aggregate := Multiset.sum
  combine := (· + ·)

private def consLayers : (k : ℕ) → Layer (FCons k) (FCons (k + 1))
  | 0 => consLayer
  | _ + 1 => consLayerTail

private theorem cons_agg : consLayer.aggregate = id := rfl

private theorem cons_comb : consLayer.combine = fun x m => x ::ₘ m := rfl

-- The cons-layer aggregate is injective.
private theorem cons_agg_inj : Function.Injective consLayer.aggregate := by
  rw [cons_agg]
  exact Function.injective_id

-- The cons combine is separately injective in each argument ...
private theorem cons_combine_sepL (m : Multiset ℕ) :
    Function.Injective (fun x => consLayer.combine x m) := by
  rw [cons_comb]
  intro a b hab
  exact (Multiset.cons_inj_left m).mp hab

private theorem cons_combine_sepR (x : ℕ) :
    Function.Injective (fun m => consLayer.combine x m) := by
  rw [cons_comb]
  intro a b hab
  exact (Multiset.cons_inj_right x).mp hab

-- ... but not jointly injective.
private theorem cons_combine_njoint :
    ¬ Function.Injective (Function.uncurry consLayer.combine) := by
  intro hcon
  have harg : Function.uncurry consLayer.combine (0, ([1] : Multiset ℕ)) =
      Function.uncurry consLayer.combine (1, ([0] : Multiset ℕ)) := by
    show (0 ::ₘ ([1] : Multiset ℕ)) = (1 ::ₘ ([0] : Multiset ℕ))
    decide
  have hne : ((0, ([1] : Multiset ℕ)) : ℕ × Multiset ℕ) ≠ (1, ([0] : Multiset ℕ)) := by
    decide
  exact hne (hcon harg)

-- Two labellings of the four-cycle: alternating zero and one ...
private def altLabel : Fin 4 → ℕ := fun v => v.val % 2

-- ... against two zeros then two ones.
private def blockLabel : Fin 4 → ℕ := fun v => v.val / 2

-- Both depth-one embeddings consist of two copies each of the three-element
-- multisets `[0, 0, 1]` and `[0, 1, 1]`, so the embeddings agree.
private theorem cons_emb1 :
    graphEmbedding cycle4 consLayers (id ∘ altLabel) 1 id =
      graphEmbedding cycle4 consLayers (id ∘ blockLabel) 1 id := by
  simp only [graphEmbedding, nodeFeatures, Layer.step, neighborFeatures,
    consLayers, consLayer, altLabel, blockLabel, Function.comp_apply, id, FCons]
  decide

-- The round-one colour multisets differ, so 1-WL separates the labellings.
private theorem cons_colors1 :
    wlDistinguishesAt cycle4 cycle4 altLabel blockLabel 1 := by
  simp only [wlDistinguishesAt, wlColors, wlColor, nodeFeatures, Layer.step,
    neighborFeatures, id, WLColor, altLabel, blockLabel]
  decide

-- Node-level witness: vertex `0` under the alternating labelling and vertex `2` under
-- the block labelling share a round-one node feature, while their round-one WL colours
-- (`(0, [1, 1])` against `(1, [0, 1])`) differ.
example :
    nodeFeatures cycle4 consLayers (id ∘ altLabel) 1 0 =
      nodeFeatures cycle4 consLayers (id ∘ blockLabel) 1 2 ∧
    wlColor cycle4 altLabel 1 0 ≠ wlColor cycle4 blockLabel 1 2 := by
  constructor
  · simp only [nodeFeatures, Layer.step, neighborFeatures, consLayers, consLayer,
      altLabel, blockLabel, Function.comp_apply, id, FCons]
    decide
  · simp only [wlColor, nodeFeatures, Layer.step, neighborFeatures, id, WLColor,
      altLabel, blockLabel]
    decide

-- The complete graph on four vertices.
private def k4 : SimpleGraph (Fin 4) := ⊤

private instance : DecidableRel k4.Adj := fun v w => decidable_of_iff (v ≠ w) (by rfl)

-- Aggregate injectivity is necessary: mean aggregate with the pairing combine.
-- Every vertex of both graphs receives the pair `(1, 1)` at depth one.
private def FPair : ℕ → Type
  | 0 => ℚ
  | _ + 1 => ℚ × ℚ

private def pairMeanLayer : Layer ℚ (ℚ × ℚ) where
  Message := ℚ
  aggregate := fun s => s.sum / (s.card : ℚ)
  combine := Prod.mk

private def pairMeanLayers : (k : ℕ) → Layer (FPair k) (FPair (k + 1))
  | 0 => pairMeanLayer
  | _ + 1 => { Message := Multiset (ℚ × ℚ), aggregate := id, combine := fun x _ => x }

-- The mean aggregate is not injective ...
private theorem pairMean_agg_ninj :
    ¬ Function.Injective pairMeanLayer.aggregate := by
  intro hcon
  have harg : pairMeanLayer.aggregate ((1 : ℚ) ::ₘ (1 : ℚ) ::ₘ 0) =
      pairMeanLayer.aggregate
        ((1 : ℚ) ::ₘ (1 : ℚ) ::ₘ (1 : ℚ) ::ₘ (1 : ℚ) ::ₘ 0) := by
    simp [pairMeanLayer, Multiset.sum_cons, Multiset.card_cons]
    norm_num
  have hne : (((1 : ℚ) ::ₘ (1 : ℚ) ::ₘ 0) : Multiset ℚ) ≠
      ((1 : ℚ) ::ₘ (1 : ℚ) ::ₘ (1 : ℚ) ::ₘ (1 : ℚ) ::ₘ 0) := by
    decide
  exact hne (hcon harg)

-- ... while the pairing combine is jointly injective.
private theorem pairMean_comb_inj :
    Function.Injective (Function.uncurry pairMeanLayer.combine) :=
  uncurry_mk_injective _ _

-- Depth-one features are constantly `(1, 1)` on both graphs ...
private theorem pairMean1K :
    nodeFeatures (F := FPair) k4 pairMeanLayers (fun _ => (1 : ℚ)) 1 =
      fun _ => ((1, 1) : ℚ × ℚ) := by
  have eK (v : Fin 4) : (k4.neighborFinset v).val.map (fun _ => (1 : ℚ)) =
      ([(1 : ℚ), 1, 1] : Multiset ℚ) := by
    fin_cases v <;> decide
  funext v
  simp [nodeFeatures, Layer.step, neighborFeatures, pairMeanLayers,
    pairMeanLayer, FPair, eK]
  norm_num

private theorem pairMean1C :
    nodeFeatures (F := FPair) cycle4 pairMeanLayers (fun _ => (1 : ℚ)) 1 =
      fun _ => ((1, 1) : ℚ × ℚ) := by
  have eC (v : Fin 4) : (cycle4.neighborFinset v).val.map (fun _ => (1 : ℚ)) =
      ([(1 : ℚ), 1] : Multiset ℚ) := by
    fin_cases v <;> decide
  funext v
  simp [nodeFeatures, Layer.step, neighborFeatures, pairMeanLayers,
    pairMeanLayer, FPair, eC]

-- ... so every readout collapses the 1-WL-distinguishable pair at depth one.
example {O : Type*} (readout : Multiset (ℚ × ℚ) → O) :
    graphEmbedding (F := FPair) k4 pairMeanLayers (fun _ => (1 : ℚ)) 1 readout =
      graphEmbedding (F := FPair) cycle4 pairMeanLayers (fun _ => (1 : ℚ)) 1
        readout := by
  simp only [graphEmbedding, pairMean1K, pairMean1C]

-- 1-WL separates K4 from C4 at round one: degrees three against two.
private theorem k4_c4_dist1 :
    wlDistinguishesAt k4 cycle4 (fun _ => (1 : ℚ)) (fun _ => (1 : ℚ)) 1 := by
  simp only [wlDistinguishesAt, wlColors, wlColor, nodeFeatures, Layer.step,
    neighborFeatures, id, WLColor]
  decide

-- A constant readout collapses the depth-two separation.
example : graphEmbedding path5 layersA (φ0A ∘ fun _ => (0:ℕ)) 2
      (fun _ => (0:ℕ)) =
    graphEmbedding triEdge layersA (φ0A ∘ fun _ => (0:ℕ)) 2
      (fun _ => (0:ℕ)) := rfl

-- One explicit depth-two color.
private def c2 : WLColor ℕ 2 := (((0 : ℕ), ([0] : Multiset ℕ)),
  ([(((0 : ℕ), ([0] : Multiset ℕ)))] : Multiset (ℕ × Multiset ℕ)))

-- The constant readout is not injective.
private theorem constReadout_ninj :
    ¬ Function.Injective (fun _ => (0:ℕ) : Multiset (WLColor ℕ 2) → ℕ) := by
  intro hcon
  have harg : (fun _ => (0:ℕ)) (0 : Multiset (WLColor ℕ 2)) =
      (fun _ => (0:ℕ)) (c2 ::ₘ 0) := rfl
  have hne : (0 : Multiset ((ℕ × Multiset ℕ) × Multiset (ℕ × Multiset ℕ))) ≠
      (c2 ::ₘ 0 : Multiset ((ℕ × Multiset ℕ) × Multiset (ℕ × Multiset ℕ))) := by
    decide
  exact hne (hcon harg)

-- A single edge on two vertices.
private def edge2 : SimpleGraph (Fin 2) := ⊤

private instance : DecidableRel edge2.Adj :=
  fun v w => decidable_of_iff (v ≠ w) (by rfl)

-- Two labelings distinguished at depth zero.
private theorem label_dist0 :
    wlDistinguishesAt edge2 edge2 (fun _ => (0:ℕ)) (fun v => v.val) 0 := by
  show ((Finset.univ : Finset (Fin 2)).val.map (fun _ => (0:ℕ)) : Multiset ℕ) ≠
    (Finset.univ : Finset (Fin 2)).val.map (fun v => v.val)
  decide

-- ... yet a constant initial encoder collapses them.
example : graphEmbedding edge2 layersA ((fun _ => (7:ℕ)) ∘ (fun _ => (0:ℕ))) 0
      id =
    graphEmbedding edge2 layersA ((fun _ => (7:ℕ)) ∘ (fun v => v.val)) 0
      id := by
  simp only [graphEmbedding, nodeFeatures, WLColor]
  decide

-- The constant encoder is not injective.
private theorem constEnc_ninj :
    ¬ Function.Injective (fun _ => (7:ℕ) : ℕ → WLColor ℕ 0) := by
  intro hcon
  have harg : (fun _ => (7:ℕ) : ℕ → WLColor ℕ 0) 0 =
      (fun _ => (7:ℕ) : ℕ → WLColor ℕ 0) 1 := rfl
  have heq : (0:ℕ) = 1 := hcon harg
  exact absurd heq (by decide)

-- Vacuous depth-zero side conditions for the history layers.
private theorem vacuous_agg :
    ∀ i < 0, Function.Injective (layersA i).aggregate :=
  fun i hi => absurd hi (Nat.not_lt_zero i)

private theorem vacuous_comb :
    ∀ i < 0, Function.Injective (Function.uncurry (layersA i).combine) :=
  fun i hi => absurd hi (Nat.not_lt_zero i)

-- The decoder at depth zero is the initial encoder.
example : Function.Injective (wlDecode layersA φ0A 0) :=
  wlDecode_injective layersA φ0A 0 hφ0A vacuous_agg vacuous_comb

-- The iff at depth zero on a distinguishing pair.
example : (graphEmbedding edge2 layersA (φ0A ∘ fun _ => (0:ℕ)) 0 id ≠
        graphEmbedding edge2 layersA (φ0A ∘ fun v => v.val) 0 id) ↔
      wlDistinguishesAt edge2 edge2 (fun _ => (0:ℕ)) (fun v => v.val) 0 :=
  graphEmbedding_ne_iff_wlDistinguishesAt edge2 edge2 layersA φ0A _ _ 0 id
    hφ0A vacuous_agg vacuous_comb Function.injective_id

-- ... used in the reverse direction ...
example : graphEmbedding edge2 layersA (φ0A ∘ fun _ => (0:ℕ)) 0 id ≠
    graphEmbedding edge2 layersA (φ0A ∘ fun v => v.val) 0 id :=
  (graphEmbedding_ne_iff_wlDistinguishesAt edge2 edge2 layersA φ0A _ _ 0 id
    hφ0A vacuous_agg vacuous_comb Function.injective_id).mpr label_dist0

-- ... and in the forward direction on a non-distinguishing pair.
private theorem sameLabel0 :
    ¬ wlDistinguishesAt edge2 edge2 (fun _ => (0:ℕ)) (fun _ => (0:ℕ)) 0 := by
  intro hcon
  exact hcon rfl

example : graphEmbedding edge2 layersA (φ0A ∘ fun _ => (0:ℕ)) 0 id =
    graphEmbedding edge2 layersA (φ0A ∘ fun _ => (0:ℕ)) 0 id := by
  by_contra hne
  exact sameLabel0 ((graphEmbedding_ne_iff_wlDistinguishesAt edge2 edge2 layersA
    φ0A _ _ 0 id hφ0A vacuous_agg vacuous_comb Function.injective_id).mp hne)

-- Node-level transfer at depth zero.
example : nodeFeatures edge2 layersA (φ0A ∘ fun _ => (0:ℕ)) 0 0 =
      nodeFeatures edge2 layersA (φ0A ∘ fun _ => (0:ℕ)) 0 1 →
    wlColor edge2 (fun _ => (0:ℕ)) 0 0 = wlColor edge2 (fun _ => (0:ℕ)) 0 1 :=
  fun h => wlColor_eq_of_nodeFeatures_eq edge2 edge2 layersA φ0A _ _ 0 hφ0A
    vacuous_agg vacuous_comb h

#print axioms wlDecode_injective
#print axioms wlColor_eq_of_nodeFeatures_eq
#print axioms wlColors_eq_of_graphEmbedding_eq
#print axioms graphEmbedding_ne_of_wlDistinguishesAt
#print axioms graphEmbedding_ne_iff_wlDistinguishesAt

end CSLibExtTest.MachineLearning.NeuralNetworks.GraphMessagePassingWLEquality
