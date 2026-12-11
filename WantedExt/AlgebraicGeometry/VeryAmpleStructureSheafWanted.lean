/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.PolarisedAbelianScheme

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace WantedExt.AlgebraicGeometry.VeryAmpleStructureSheafWanted

/-- **Points of a connected proper scheme with very ample structure sheaf.** A connected reduced
proper scheme over a field whose structure sheaf is very ample consists of a single point. In
particular, this applies to a connected complete variety. Milne states the connected complete
variety case in the proof of I.7.2; the cited passage does not prove the general reduced-scheme
formulation. Completeness is expressed by properness of
the structure morphism, and very ampleness by a closed immersion defined by global sections of the
structure sheaf.

Source: J. S. Milne, *Abelian Varieties*, version 2.00 (2008), Chapter I, proof of
Theorem 7.2, p. 33, <https://www.jmilne.org/math/CourseNotes/AV.pdf>. -/
theorem_wanted subsingleton_of_veryAmple_structureSheaf
    (k : Type u) [Field k] (X : Scheme.{u}) [IsReduced X] [ConnectedSpace X]
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (hveryAmple : Scheme.Modules.ClosedImmersionBySections
      (SheafOfModules.unit X.ringCatSheaf) f) : Subsingleton X

end WantedExt.AlgebraicGeometry.VeryAmpleStructureSheafWanted
