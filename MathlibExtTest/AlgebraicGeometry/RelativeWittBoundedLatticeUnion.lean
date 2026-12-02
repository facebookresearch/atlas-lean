/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RelativeWittIndRealizations

/-!
# Evaluating cocones on bounded Witt lattices

The mediating map evaluates any cocone at any valid bound. After base change, the bound chosen
for the image need not be the original bound or even comparable in a prescribed direction.
-/

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.RelativeWittLoopTests
open MathlibExt.AlgebraicGeometry.RelativeWittLatticeModels
open MathlibExt.AlgebraicGeometry.RelativeWittIndRealizations
open MathlibExt.LinearAlgebra.LocalizedLattices (IsBoundedBy)
open WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry (boundedLatticeUnion)

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {B : Type} [CommRing B]
  [Algebra (WittVector p k) B] {pi : B} {n : ℕ} (D : ScalarExtension p k B pi n)
  (s : Cocone (boundedDiagram D))

private theorem desc_at_bound (R : PerfectAlgebra p k) (L : Lattice p k B pi R n)
    {N : ℕ} (hN : IsBoundedBy _ _ _ L N) :
    ((boundedLatticeUnion p k B pi n D).desc s).app R (ULift.up L) =
      (s.ι.app N).app R (ULift.up ⟨L, hN⟩) :=
  congrArg (fun u : (D.boundedFunctor N).obj R ⟶ s.pt.obj R ↦ u (ULift.up ⟨L, hN⟩))
    (NatTrans.congr_app ((boundedLatticeUnion p k B pi n D).fac s N) R)

example {R S : PerfectAlgebra p k} (f : R ⟶ S) (L : Lattice p k B pi R n)
    {N M : ℕ} (hN : IsBoundedBy _ _ _ L N) (hM : IsBoundedBy _ _ _ (D.map f L) M) :
    s.pt.map f ((s.ι.app N).app R (ULift.up ⟨L, hN⟩)) =
      (s.ι.app M).app S (ULift.up ⟨D.map f L, hM⟩) := by
  rw [← desc_at_bound D s R L hN, ← desc_at_bound D s S (D.map f L) hM]
  exact congrArg (fun u : D.functor.obj R ⟶ s.pt.obj S ↦ u (ULift.up L))
    (((boundedLatticeUnion p k B pi n D).desc s).naturality f).symm

example (g : D.functor ⟶ s.pt)
    (hg : ∀ (N : ℕ) (R : PerfectAlgebra p k) (L : BoundedLattice p k B pi R n N),
      g.app R (ULift.up L.val) = (s.ι.app N).app R (ULift.up L)) :
    g = (boundedLatticeUnion p k B pi n D).desc s := by
  apply (boundedLatticeUnion p k B pi n D).uniq
  intro N
  apply NatTrans.ext
  funext R
  apply ConcreteCategory.hom_ext
  intro x
  exact hg N R x.down

#print axioms boundedLatticeUnion
