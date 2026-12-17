/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.RegularHomH0Naturality

/-!
# **The actual faithful exact regular-Hom coefficient detector**

For an arbitrary group \(G\) over a commutative ring \(k\), the actual functor
\(A\mapsto H^0(G,\operatorname{Hom}_k(k[G],A))\) is naturally the underlying-module
functor. Hence it is additive, faithful, and preserves finite limits and colimits.
It preserves the original homology of coefficient short complexes and can serve as
the faithful exact input to existing ordinary unbounded homology detectors.
The preservation properties are earned from the actual natural chart; no field,
finite group, invertible group order or expected comparison is assumed.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Limits

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G]

/-- **The actual regular-Hom degree-zero coefficient functor is additive.**
For every \(f,g:A\to B\), the original functor satisfies \(F(f+g)=F(f)+F(g)\).

Source: derived here. -/
instance regularHomH0Functor_additive :
    (regularHomH0Functor (k := k) (G := G)).Additive :=
  Functor.additive_of_iso (regularHomH0NatIso (k := k) (G := G)).symm

/-- **The original regular-Hom coefficient detector is faithful.**
If two actual coefficient maps induce the same regular-Hom \(H^0\) map, they are equal.

Source: derived here. -/
instance regularHomH0Functor_faithful :
    (regularHomH0Functor (k := k) (G := G)).Faithful :=
  Functor.Faithful.of_iso (regularHomH0NatIso (k := k) (G := G)).symm

/-- **The original regular-Hom coefficient functor preserves finite limits.**
The actual underlying-module chart transports kernels and all finite-limit diagrams.

Source: derived here. -/
instance regularHomH0Functor_preservesFiniteLimits :
    PreservesFiniteLimits (regularHomH0Functor (k := k) (G := G)) :=
  preservesFiniteLimits_of_natIso (regularHomH0NatIso (k := k) (G := G)).symm

/-- **The original regular-Hom coefficient functor preserves finite colimits.**
The actual underlying-module chart transports cokernels and finite-colimit diagrams.

Source: derived here. -/
instance regularHomH0Functor_preservesFiniteColimits :
    PreservesFiniteColimits (regularHomH0Functor (k := k) (G := G)) :=
  preservesFiniteColimits_of_natIso (regularHomH0NatIso (k := k) (G := G)).symm

/-- **The faithful original regular-Hom coefficient functor preserves homology.**
For actual coefficient short complexes, the original kernel/cokernel homology is preserved.
This supplies the standard exactness input for arbitrary-shape ordinary homology detection.

Source: derived here. -/
instance regularHomH0Functor_preservesHomology :
    (regularHomH0Functor (k := k) (G := G)).PreservesHomology := by
  infer_instance

end groupCohomology
