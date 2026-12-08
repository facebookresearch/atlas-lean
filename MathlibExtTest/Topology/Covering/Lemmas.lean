/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import MathlibExt.Geometry.Manifold.LocallyPathConnected
public import MathlibExt.Topology.Covering.Lemmas

@[expose] public section

open Topology

namespace MathlibExtTest.Topology.Covering.Lemmas

/-! ### The covering `ℝ → ℝ / ℤ` and its products -/

local notation "π" => ((↑) : ℝ → AddCircle (1 : ℝ))

example : IsCoveringMap (Prod.map π π) :=
  (AddCircle.isCoveringMap_coe 1).prodMap (AddCircle.isCoveringMap_coe 1)

-- A covering map times a homeomorphism.
example : IsCoveringMap (Prod.map π (id : ℝ → ℝ)) :=
  (AddCircle.isCoveringMap_coe 1).prodMap (Homeomorph.refl ℝ).isCoveringMap

-- The standard covering of the torus `(ℝ / ℤ)ⁿ` by `ℝⁿ`.
example (n : ℕ) : IsCoveringMap (Pi.map fun _ : Fin n => π) :=
  IsCoveringMap.piMap fun _ => AddCircle.isCoveringMap_coe 1

-- Edge case: the empty product.
example : IsCoveringMap (Pi.map fun _ : Fin 0 => π) :=
  IsCoveringMap.piMap fun _ => AddCircle.isCoveringMap_coe 1

-- The range of the covering map `ℝ → ℝ / ℤ` is open and closed.
example : IsClopen (Set.range π) := (AddCircle.isCoveringMap_coe 1).isClopen_range

-- The covering map `ℝ → ℝ / ℤ` is surjective, and its fibres are countable.
example : Function.Surjective π := (AddCircle.isCoveringMap_coe 1).surjective

example (x : AddCircle (1 : ℝ)) : (π ⁻¹' {x}).Countable :=
  (AddCircle.isCoveringMap_coe 1).countable_preimage_singleton x

/-! ### General statements -/

-- A covering of a Hausdorff space has Hausdorff domain.
example {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space X] {f : E → X}
    (hf : IsCoveringMap f) : T2Space E :=
  hf.t2Space

-- A homeomorphism has singleton fibres, so it is proper by the finiteness criterion.
example {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] (e : E ≃ₜ X) : IsProperMap e :=
  e.isCoveringMap.isProperMap_iff_finite_preimage_singleton.mpr fun _ =>
    Set.Subsingleton.finite fun _ ha _ hb => e.injective (ha.trans hb.symm)

-- A homeomorphism in the sense of `IsHomeomorph` is a covering map.
example : IsCoveringMap (id : ℝ → ℝ) := (Homeomorph.refl ℝ).isHomeomorph.isCoveringMap

-- A covering map from a path-connected space to a simply connected space is injective.
example {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [PathConnectedSpace E]
    [SimplyConnectedSpace X] {f : E → X} (hf : IsCoveringMap f) : Function.Injective f :=
  hf.injective_of_simplyConnectedSpace

-- Coverings of simply connected spaces are homeomorphisms.
example {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [PathConnectedSpace E]
    [SimplyConnectedSpace X] {f : E → X} (hf : IsCoveringMap f) : IsHomeomorph f :=
  hf.isHomeomorph_of_pathConnectedSpace

example {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [ConnectedSpace E]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {f : E → X} (hf : IsCoveringMap f) :
    IsHomeomorph f :=
  hf.isHomeomorph_of_locallyPathConnectedSpace

-- Restriction to a connected component.
example {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [LocallyConnectedSpace E]
    [ConnectedSpace X] {f : E → X} (hf : IsCoveringMap f) (e : E) :
    IsCoveringMap ((connectedComponent e).domRestrict f) ∧
      Function.Surjective ((connectedComponent e).domRestrict f) :=
  ⟨hf.domRestrict_connectedComponent e, hf.surjective_domRestrict_connectedComponent e⟩

-- A disconnected domain: two copies of `ℝ` over `ℝ` (with a one-point factor). The restriction
-- to the component of `(0, 0)` is a surjective covering map.
private theorem isCoveringMap_twoSheets :
    IsCoveringMap (Prod.map (id : ℝ → ℝ) (fun _ : Fin 2 => ())) :=
  (Homeomorph.refl ℝ).isCoveringMap.prodMap (IsCoveringMap.of_discreteTopology _)

-- `ℝ` is locally connected as a charted space over itself.
private theorem locallyConnectedSpace_real : LocallyConnectedSpace ℝ :=
  (modelWithCornersSelf ℝ ℝ).locallyConnectedSpace_of_chartedSpace ℝ

example : IsCoveringMap ((connectedComponent ((0 : ℝ), (0 : Fin 2))).domRestrict
    (Prod.map (id : ℝ → ℝ) (fun _ : Fin 2 => ()))) :=
  have := locallyConnectedSpace_real
  isCoveringMap_twoSheets.domRestrict_connectedComponent _

example : Function.Surjective ((connectedComponent ((0 : ℝ), (0 : Fin 2))).domRestrict
    (Prod.map (id : ℝ → ℝ) (fun _ : Fin 2 => ()))) :=
  have := locallyConnectedSpace_real
  isCoveringMap_twoSheets.surjective_domRestrict_connectedComponent _

end MathlibExtTest.Topology.Covering.Lemmas
