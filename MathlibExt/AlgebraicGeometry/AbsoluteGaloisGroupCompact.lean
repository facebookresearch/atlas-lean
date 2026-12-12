/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import MathlibExt.FieldTheory.Galois.AbsoluteGaloisGroupTopology

/-!
# Compactness of the absolute Galois group

Pass to the perfect closure of the base field. Its absolute Galois group is compact, and
restriction is a continuous surjection: an automorphism over the base fixes every purely
inseparable element.
-/

namespace WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted

/-- The absolute Galois group of every field $K$, with its Krull topology, is compact. -/
public theorem source_absolute_galois_compact (K : Type) [Field K] :
    CompactSpace (Field.absoluteGaloisGroup K) := by
  let P := ↥(perfectClosure K (AlgebraicClosure K))
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure P := IsAlgClosed.lift
  letI := i.toAlgebra
  let π := Field.absoluteGaloisGroup.mapOfAlgebra K P
  apply Function.Surjective.compactSpace π.continuous
  intro σ
  let τ := (show Gal(AlgebraicClosure K/K) from σ).liftNormal (AlgebraicClosure P)
  let j := IsScalarTower.toAlgHom K P (AlgebraicClosure P)
  have h : τ.toAlgHom.comp j = j := Subsingleton.elim _ _
  let υ : Gal(AlgebraicClosure P/P) :=
    { τ.toRingEquiv with commutes' := fun x ↦ DFunLike.congr_fun h x }
  exact ⟨υ, AlgEquiv.restrict_liftNormal σ (AlgebraicClosure P)⟩

end WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted
