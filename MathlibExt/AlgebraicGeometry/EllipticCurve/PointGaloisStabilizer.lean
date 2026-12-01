/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.Topology.Algebra.OpenSubgroup
public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointGaloisAction

/-! # Open stabilizers of points under the Galois action

For an integral extension `L/K` and a Weierstrass curve `W'` over `K`, every point of `W'⁄L`,
that is, the point at infinity or a nonsingular affine point with coordinates in `L`, and every
point of its `n`-torsion, has an open stabilizer in `Gal(L/K)` for the Krull
topology. The action of `Gal(AlgebraicClosure K/K)` on points and on torsion is transferred to
`Field.absoluteGaloisGroup K`, which instance search does not unfold, with the same open
stabilizers.
-/

@[expose] public section

open scoped WeierstrassCurve.Affine

universe u

namespace WeierstrassCurve.Affine.Point

section Integral

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L]
  [DecidableEq L] {W' : Affine K}

/-- For an integral extension `L/K` (with decidable equality on `L`), a Weierstrass curve `W'`
over `K`, and a point `P : (W'⁄L).Point` of its base change to `L`, that is, the point at infinity
or a nonsingular affine point with coordinates in `L`, the stabilizer of `P` under the
coordinatewise action of `Gal(L/K)` is open in the Krull topology. -/
theorem isOpen_stabilizer (P : (W'⁄L).Point) :
    IsOpen (MulAction.stabilizer Gal(L/K) P : Set Gal(L/K)) := by
  cases P with
  | zero =>
    have h0 : (MulAction.stabilizer Gal(L/K) (zero : (W'⁄L).Point) : Set Gal(L/K)) =
        Set.univ :=
      Set.eq_univ_of_forall fun σ => smul_zero (A := (W'⁄L).Point) σ
    rw [h0]
    exact isOpen_univ
  | some x y h =>
    refine Subgroup.isOpen_mono
      (H₁ := MulAction.stabilizer Gal(L/K) x ⊓ MulAction.stabilizer Gal(L/K) y) ?_
      ((stabilizer_isOpen_of_isIntegral x).inter (stabilizer_isOpen_of_isIntegral y))
    intro σ hσ
    obtain ⟨hx, hy⟩ := Subgroup.mem_inf.mp hσ
    rw [MulAction.mem_stabilizer_iff] at hx hy ⊢
    rw [algEquiv_smul_def, map_some, some.injEq]
    exact ⟨hx, hy⟩

-- The stabilizer of an `n`-torsion point is open in the Krull topology.
theorem isOpen_stabilizer_torsionBy (n : ℕ) (P : Submodule.torsionBy ℤ (W'⁄L).Point n) :
    IsOpen (MulAction.stabilizer Gal(L/K) P : Set Gal(L/K)) := by
  have h : MulAction.stabilizer Gal(L/K) P =
      MulAction.stabilizer Gal(L/K) (P : (W'⁄L).Point) := by
    ext σ
    exact Subtype.ext_iff
  exact h ▸ isOpen_stabilizer (P : (W'⁄L).Point)

end Integral

section Absolute

variable {K : Type u} [Field K] [DecidableEq (AlgebraicClosure K)] {W' : Affine K}

-- The absolute Galois group acts on points over the algebraic closure by coordinates.
noncomputable instance instDistribMulActionAbsoluteGaloisGroup :
    DistribMulAction (Field.absoluteGaloisGroup K) (W'⁄(AlgebraicClosure K)).Point :=
  inferInstanceAs (DistribMulAction Gal(AlgebraicClosure K/K) (W'⁄(AlgebraicClosure K)).Point)

-- The absolute Galois group acts on the `n`-torsion over the algebraic closure.
noncomputable instance instDistribMulActionAbsoluteGaloisGroupTorsionBy (n : ℕ) :
    DistribMulAction (Field.absoluteGaloisGroup K)
      (Submodule.torsionBy ℤ (W'⁄(AlgebraicClosure K)).Point n) :=
  inferInstanceAs (DistribMulAction Gal(AlgebraicClosure K/K)
    (Submodule.torsionBy ℤ (W'⁄(AlgebraicClosure K)).Point n))

-- The action on the `n`-torsion commutes with its `ZMod n`-module structure.
instance instSMulCommClassAbsoluteGaloisGroupZModTorsionBy (n : ℕ) :
    SMulCommClass (Field.absoluteGaloisGroup K) (ZMod n)
      (Submodule.torsionBy ℤ (W'⁄(AlgebraicClosure K)).Point n) :=
  inferInstanceAs (SMulCommClass Gal(AlgebraicClosure K/K) (ZMod n)
    (Submodule.torsionBy ℤ (W'⁄(AlgebraicClosure K)).Point n))

-- Stabilizers of points over the algebraic closure are open in the absolute Galois group.
theorem isOpen_stabilizer_absoluteGaloisGroup (P : (W'⁄(AlgebraicClosure K)).Point) :
    IsOpen (MulAction.stabilizer (Field.absoluteGaloisGroup K) P :
      Set (Field.absoluteGaloisGroup K)) :=
  isOpen_stabilizer (K := K) P

end Absolute

end WeierstrassCurve.Affine.Point
