/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IsSepClosed

/-! # Topology and action of the absolute Galois group

Instance search does not unfold `Field.absoluteGaloisGroup K` to
`Gal(AlgebraicClosure K/K)`. This file transfers to it the total separatedness of the Krull
topology, its compactness when `K` is perfect, and the action on `AlgebraicClosure K`, whose
stabilizers are open. Hausdorffness, and local compactness when `K` is perfect, then follow by
instance search.
-/

@[expose] public section

universe u

namespace Field.absoluteGaloisGroup

variable {K : Type u} [Field K]

-- The Krull topology on the absolute Galois group is totally separated.
instance instTotallySeparatedSpace : TotallySeparatedSpace (Field.absoluteGaloisGroup K) :=
  inferInstanceAs (TotallySeparatedSpace Gal(AlgebraicClosure K/K))

/-- For a perfect field `K`, the absolute Galois group `Field.absoluteGaloisGroup K`, with its
Krull topology, is a compact space. -/
instance instCompactSpace [PerfectField K] : CompactSpace (Field.absoluteGaloisGroup K) :=
  inferInstanceAs (CompactSpace Gal(AlgebraicClosure K/K))

-- The absolute Galois group acts on the algebraic closure by evaluating automorphisms.
noncomputable instance instMulSemiringAction :
    MulSemiringAction (Field.absoluteGaloisGroup K) (AlgebraicClosure K) :=
  inferInstanceAs (MulSemiringAction Gal(AlgebraicClosure K/K) (AlgebraicClosure K))

-- The stabilizer of each element of the algebraic closure is open in the Krull topology.
theorem isOpen_stabilizer (x : AlgebraicClosure K) :
    IsOpen (MulAction.stabilizer (Field.absoluteGaloisGroup K) x :
      Set (Field.absoluteGaloisGroup K)) :=
  stabilizer_isOpen_of_isIntegral x

end Field.absoluteGaloisGroup
