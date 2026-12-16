/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.NoTorsionDihedral
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.ToLin
import MathlibExt.AlgebraicGeometry.EllipticCurve.TorsionCardinality

attribute [local instance] Classical.decEq

/-!
# No `p`-torsion over dihedral extensions, from surjectivity of `galRep`

Let `E` be an elliptic curve over `ℚ` and `p` an odd prime such that the mod `p` Galois
representation `MetaMathlibExt.galRep` of `G_ℚ` on `E[p]` is surjective onto the
`ℤ/pℤ`-linear automorphisms of `E[p]`. If `F ⊆ ℚ̄` is a finite Galois extension of `ℚ` whose
Galois group has a commutative subgroup of index at most `2`, then `E(F)` has no point of order
`p` (`MetaMathlibExt.addOrderOf_ne_of_surjective_galRep`); in particular this holds for every
quadratic field (`MetaMathlibExt.addOrderOf_ne_of_surjective_galRep_of_finrank_eq_two`).

These are corollaries of `MetaMathlibExt.addOrderOf_ne_of_isMulCommutative_of_index_le_two`, which
assumes a basis `b` of `E[p]` over `ℤ/pℤ` (an identification `E[p] ≅ (ℤ/pℤ)²`) through which every
element of `GL₂(ℤ/pℤ)` is the matrix of a Galois element. Here that hypothesis is removed: `E[p]`
has `p²` points (`WeierstrassCurve.card_torsion_of_isAlgClosed`), hence dimension `2`, so it has a
basis, and surjectivity of `galRep` realizes every matrix in that basis.

Source: B. H. Gross, *Kolyvagin's work on modular elliptic curves*, 1991, Lemma 4.3 and its
proof, pp. 241–242.
-/

set_option autoImplicit false

@[expose] public section

namespace MetaMathlibExt

open WeierstrassCurve

/-- For an elliptic curve over `ℚ` and a prime `p`, the `p`-torsion over `ℚ̄` has dimension `2`
over `ℤ/pℤ`. -/
private theorem finrank_torsionPts (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ)
    [Fact p.Prime] : Module.finrank (ZMod p) (torsionPts W p) = 2 := by
  have hp := (Fact.out : p.Prime)
  have hcard : Nat.card (torsionPts W p) = p ^ 2 := by
    rw [← WeierstrassCurve.card_torsion_of_isAlgClosed (K := AlgebraicClosure ℚ) W
      (n := p) (Nat.cast_ne_zero.mpr hp.ne_zero)]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    change x ∈ AddSubgroup.torsionBy _ _ ↔ _
    rw [AddSubgroup.torsionBy.nsmul_iff, Submodule.mem_torsionBy_iff, natCast_zsmul]
  have : Finite (torsionPts W p) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  have : Module.Finite (ZMod p) (torsionPts W p) := Module.Finite.of_finite
  have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := torsionPts W p)
  rw [hcard, Nat.card_zmod] at h
  exact (Nat.pow_right_injective hp.two_le h).symm

/-- If `galRep` is surjective, every invertible matrix in a basis of `E[p]` is that of a Galois
element. -/
private theorem exists_toMatrix_galRep_eq (W : WeierstrassCurve ℚ) {p : ℕ} [Fact p.Prime]
    (hρ : Function.Surjective (galRep W p)) (b : Module.Basis (Fin 2) (ZMod p) (torsionPts W p))
    (g : GL (Fin 2) (ZMod p)) :
    ∃ σ : Field.absoluteGaloisGroup ℚ, LinearMap.toMatrix b b (galRep W p σ).toLinearMap = g := by
  let e : torsionPts W p ≃ₗ[ZMod p] torsionPts W p :=
    LinearEquiv.ofLinearMap (Matrix.toLin b b (g : Matrix (Fin 2) (Fin 2) (ZMod p)))
      (Matrix.toLin b b ((g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)))
      (by rw [← Matrix.toLin_mul, Units.mul_inv, Matrix.toLin_one])
      (by rw [← Matrix.toLin_mul, Units.inv_mul, Matrix.toLin_one])
  obtain ⟨σ, hσ⟩ := hρ e
  refine ⟨σ, ?_⟩
  rw [hσ]
  exact LinearMap.toMatrix_toLin b b _

/-- **No `p`-torsion over Galois extensions of dihedral type, from surjectivity of `galRep`.** Let
`E` be an elliptic curve over `ℚ` and `p` an odd prime such that the mod `p` Galois representation
`galRep E p`, from the absolute Galois group `G_ℚ` to the group of `ℤ/pℤ`-linear automorphisms of
`E[p]`, is surjective. Let `F ⊆ ℚ̄` be a finite Galois extension of `ℚ` whose Galois group has a
commutative subgroup `A` of index at most `2`. Then no point of `E(F)` has order `p`.

This is `MetaMathlibExt.addOrderOf_ne_of_isMulCommutative_of_index_le_two` without its hypothesis
of a basis `b` of `E[p]` through which `G_ℚ` realizes all of `GL₂(ℤ/pℤ)`: since `E[p]` has
dimension `2` over `ℤ/pℤ`, any basis serves, and surjectivity of `galRep` realizes every matrix.

Source: B. H. Gross, *Kolyvagin's work on modular elliptic curves*, in *L-functions and
arithmetic* (Durham, 1989), London Math. Soc. Lecture Note Ser. 153, Cambridge Univ. Press, 1991,
235–256, Lemma 4.3 and its proof, pp. 241–242, there applied to the ring class fields `K_n`. -/
theorem addOrderOf_ne_of_surjective_galRep (W : WeierstrassCurve ℚ) [W.IsElliptic] {p : ℕ}
    [Fact p.Prime] (hp : p ≠ 2) (hρ : Function.Surjective (galRep W p))
    (F : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ F] [IsGalois ℚ F]
    [DecidableEq F] (A : Subgroup Gal(F/ℚ)) [IsMulCommutative A] (hA : A.index ≤ 2)
    (P : Affine.Point (W.baseChange F)) : addOrderOf P ≠ p := by
  have : Module.Finite (ZMod p) (torsionPts W p) :=
    Module.finite_of_finrank_eq_succ (finrank_torsionPts W p)
  let b : Module.Basis (Fin 2) (ZMod p) (torsionPts W p) :=
    Module.finBasisOfFinrankEq _ _ (finrank_torsionPts W p)
  exact addOrderOf_ne_of_isMulCommutative_of_index_le_two W hp b
    (exists_toMatrix_galRep_eq W hρ b) F A hA P

/-- **No `p`-torsion over quadratic fields, from surjectivity of `galRep`.** Let `E` be an
elliptic curve over `ℚ` and `p` an odd prime such that the mod `p` Galois representation
`galRep E p` of `G_ℚ` on `E[p]` is surjective onto the group of `ℤ/pℤ`-linear automorphisms of
`E[p]`. Then for every quadratic field `F ⊆ ℚ̄`, no point of `E(F)` has order `p`. This is
`MetaMathlibExt.addOrderOf_ne_of_finrank_eq_two` without its basis hypothesis. -/
theorem addOrderOf_ne_of_surjective_galRep_of_finrank_eq_two (W : WeierstrassCurve ℚ)
    [W.IsElliptic] {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hρ : Function.Surjective (galRep W p))
    (F : IntermediateField ℚ (AlgebraicClosure ℚ)) (hF : Module.finrank ℚ F = 2)
    [DecidableEq F] (P : Affine.Point (W.baseChange F)) : addOrderOf P ≠ p := by
  have : Module.Finite (ZMod p) (torsionPts W p) :=
    Module.finite_of_finrank_eq_succ (finrank_torsionPts W p)
  let b : Module.Basis (Fin 2) (ZMod p) (torsionPts W p) :=
    Module.finBasisOfFinrankEq _ _ (finrank_torsionPts W p)
  exact addOrderOf_ne_of_finrank_eq_two W hp b (exists_toMatrix_galRep_eq W hρ b) F hF P

end MetaMathlibExt
