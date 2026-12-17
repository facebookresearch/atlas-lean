/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.SmashProduct
public import MathlibExt.Topology.VectorBundle.ComplexKZero

/-! # Geometric complex K-theory and the based smash quotient -/

@[expose] public section

open scoped TopCat

namespace ComplexTopologicalKTheory

open MathlibExt.Topology.SmashProductWanted

universe u

variable (X Y : BasedSpace.{u})

-- Every pointed input and the existing quotient have specified basepoints.
@[nolint docBlame] abbrev basepoint (Z : PointedTopCat.{u}) : Z.right := Z.hom PUnit.unit

-- For compact Hausdorff factors the ordinary product already has its generated topology.
@[nolint docBlame] noncomputable def smashProjection
    [CompactSpace X.val.right] [CompactSpace Y.val.right]
    [T2Space X.val.right] [T2Space Y.val.right] :
    C(X.val.right × Y.val.right, (smashProduct.obj X Y).right) :=
  ⟨smashProduct.quotient X Y, by
    have h := smashProduct.quotient_topology X Y
    have hp : (inferInstance : TopologicalSpace (X.val.right × Y.val.right)) =
        TopologicalSpace.compactlyGenerated.{u} (X.val.right × Y.val.right) :=
      eq_compactlyGenerated
    rw [← hp] at h
    exact Eq.mpr (congrArg (fun t ↦ @Continuous (X.val.right × Y.val.right)
      (smashProduct.obj X Y).right inferInstance t (smashProduct.quotient X Y)) h)
      continuous_coinduced_rng⟩

@[simp] theorem smashProjection_basepoints
    [CompactSpace X.val.right] [CompactSpace Y.val.right]
    [T2Space X.val.right] [T2Space Y.val.right] :
    smashProjection X Y (basepoint X.val, basepoint Y.val) = basepoint (smashProduct.obj X Y) :=
  (smashProduct.basepoint_iff X Y _).2 (Or.inl rfl)

end ComplexTopologicalKTheory
