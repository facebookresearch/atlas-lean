/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.PointGaloisStabilizer

open scoped WeierstrassCurve.Affine

open WeierstrassCurve.Affine.Point

universe u

section Integral

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L]
  [DecidableEq L] {W' : WeierstrassCurve.Affine K}

-- The point at infinity is fixed by every automorphism.
example : MulAction.stabilizer Gal(L/K) (0 : (W'⁄L).Point) = ⊤ := by
  ext σ
  exact ⟨fun _ => trivial, fun _ => smul_zero σ⟩

-- The automorphisms fixing a point form an open set.
example (P : (W'⁄L).Point) : IsOpen {σ : Gal(L/K) | σ • P = P} :=
  isOpen_stabilizer P

-- The same for an `n`-torsion point, read in the torsion submodule.
example (n : ℕ) (P : Submodule.torsionBy ℤ (W'⁄L).Point n) :
    IsOpen {σ : Gal(L/K) | σ • P = P} :=
  isOpen_stabilizer_torsionBy n P

end Integral

-- A finite extension is integral, so its stabilizers are open as well.
example {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [DecidableEq L] {W' : WeierstrassCurve.Affine K} (P : (W'⁄L).Point) :
    IsOpen (MulAction.stabilizer Gal(L/K) P : Set Gal(L/K)) :=
  isOpen_stabilizer P

section Absolute

variable {K : Type u} [Field K] [DecidableEq (AlgebraicClosure K)]
  {W' : WeierstrassCurve.Affine K}

-- The absolute action applies the automorphism to the coordinates.
example (σ : Field.absoluteGaloisGroup K) (P : (W'⁄(AlgebraicClosure K)).Point) :
    σ • P = WeierstrassCurve.Affine.Point.map (AlgEquiv.toAlgHom (R := K) σ) P :=
  rfl

-- It commutes with multiplication by integers.
example (σ : Field.absoluteGaloisGroup K) (m : ℤ) (P : (W'⁄(AlgebraicClosure K)).Point) :
    σ • (m • P) = m • (σ • P) :=
  smul_comm σ m P

-- On torsion it is the action on the underlying points.
example (n : ℕ) (σ : Field.absoluteGaloisGroup K)
    (P : Submodule.torsionBy ℤ (W'⁄(AlgebraicClosure K)).Point n) :
    ((σ • P : Submodule.torsionBy ℤ (W'⁄(AlgebraicClosure K)).Point n) :
      (W'⁄(AlgebraicClosure K)).Point) = σ • (P : (W'⁄(AlgebraicClosure K)).Point) :=
  rfl

-- The torsion carries a `ZMod n`-linear representation of the absolute Galois group.
example (n : ℕ) (σ : Field.absoluteGaloisGroup K)
    (x : Submodule.torsionBy ℤ (W'⁄(AlgebraicClosure K)).Point n) :
    (DistribMulAction.toModuleEnd (ZMod n)
      (Submodule.torsionBy ℤ (W'⁄(AlgebraicClosure K)).Point n) σ) x = σ • x :=
  rfl

-- Stabilizers in the absolute Galois group are open.
example (P : (W'⁄(AlgebraicClosure K)).Point) :
    IsOpen {σ : Field.absoluteGaloisGroup K | σ • P = P} :=
  isOpen_stabilizer_absoluteGaloisGroup P

end Absolute
