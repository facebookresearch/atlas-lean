/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SplitTorusMulByN

/-!
# Tests for multiplication by an integer on a split torus
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.SplitTorusMulByN

open AddMonoidAlgebra _root_.AlgebraicGeometry

/-- `tᵢ ↦ tᵢⁿ` sends the monomial with exponent `m` to the monomial with exponent `n • m`. -/
example (k : Type) [CommRing k] (r : ℕ) (n : ℤ) (m : Fin r → ℤ) :
    mulByN k r n (single m 1) = single (n • m) 1 :=
  mulByN_single k n m 1

/-- Squaring on `𝔾ₘ²` over a field makes `k[t₁^{±1}, t₂^{±1}]` of rank `4` over itself (it is free
by `basisMulByN`). -/
example (k : Type) [Field k] :
    Module.finrank (AddMonoidAlgebra k (Fin 2 → ℤ))
      (ViaMapDomain k ((2 : ℤ) • AddMonoidHom.id (Fin 2 → ℤ))) = 4 := by
  rw [finrank_mulByN k (by norm_num : (2 : ℤ) ≠ 0)]
  norm_num

/-- Multiplication by `-3` on a split torus over a field is finite, flat and surjective. -/
example (k : Type) [Field k] (r : ℕ) :
    IsFinite (Spec.map (CommRingCat.ofHom (mulByN k r (-3)))) ∧
      Flat (Spec.map (CommRingCat.ofHom (mulByN k r (-3)))) ∧
      Surjective (Spec.map (CommRingCat.ofHom (mulByN k r (-3)))) :=
  ⟨isFinite_spec_mulByN k (by norm_num), flat_spec_mulByN k (by norm_num),
    surjective_spec_mulByN k (by norm_num)⟩

/-- Division with remainder by `n = -3`: the exponent `-4` has residue `2` and signed quotient
`2`, as `-4 = (-3) · 2 + 2`. -/
example : divModEquiv (r := 1) (n := -3) (by norm_num) (fun _ ↦ -4) =
    (fun _ ↦ (2 : Fin 3), fun _ ↦ 2) := by
  ext i <;> rfl

/-- In the basis of `k[t^{±1}]` over itself through `t ↦ t⁻³`, the monomial `t⁻⁴` has the single
coordinate `t²` at the basis monomial `t²`: `t⁻⁴ = (t⁻³)² · t²`. -/
example (k : Type) [CommRing k] :
    (basisMulByN k (r := 1) (n := -3) (by norm_num)).repr (single (fun _ ↦ -4) 1) =
      Finsupp.single (fun _ ↦ (2 : Fin 3)) (single (fun _ ↦ 2) 1) := by
  have h : divModEquiv (r := 1) (n := -3) (by norm_num) (fun _ ↦ -4) =
      (fun _ ↦ (2 : Fin 3), fun _ ↦ 2) := by
    ext i <;> rfl
  change reprOfEquiv k (divModEquiv _) (single _ 1) = _
  rw [reprOfEquiv_single, h]

/-- The identity point of the split torus over `ℤ` is the counit, which sends every monomial to
`1`. -/
example : Bialgebra.counitAlgHom ℤ (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) (single (fun _ ↦ 5) 1) = 1 := by
  simp

/-- Over `ℤ`, the fibre over the identity of multiplication by `-3` on `𝔾ₘ` is free of rank `3`. -/
example :
    letI := (Bialgebra.counitAlgHom ℤ (AddMonoidAlgebra ℤ (Fin 1 → ℤ))).toRingHom.toAlgebra
    Module.finrank ℤ (TensorProduct (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) ℤ
      (ViaMapDomain ℤ ((-3 : ℤ) • AddMonoidHom.id (Fin 1 → ℤ)))) = 3 :=
  finrank_kernel_mulByN ℤ (r := 1) (by norm_num : (-3 : ℤ) ≠ 0)

end MathlibExtTest.AlgebraicGeometry.SplitTorusMulByN
