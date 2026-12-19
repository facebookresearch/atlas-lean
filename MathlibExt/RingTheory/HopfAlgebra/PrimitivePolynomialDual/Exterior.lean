/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.PrimitivePolynomialDual.Odd
public import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
public import Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The signed coproduct on the tensor module and the exterior factor

Restore ordinary exponent indices on the two tensor factors before pairing. Divided powers
account for the pairs of degrees; the exterior generator records their parity.
-/

public noncomputable section

open Polynomial TensorProduct TrivSqZeroExt WithConv
open scoped TensorProduct PrimitivePolynomialDual

namespace PrimitivePolynomialDual.Odd

variable (R : Type*) [CommRing R]

private abbrev E := ExteriorAlgebra R R
private abbrev A := ↥(finiteDual R)

private def line (S : Type*) [CommRing S] [Algebra R S] :
    (0 : QuadraticForm S (S ⊗[R] R)).IsometryEquiv (0 : QuadraticForm S S) where
  toLinearEquiv := TensorProduct.AlgebraTensorModule.rid R S S
  map_app' _ := rfl

private def overEven (S : Type*) [CommRing S] [Algebra R S] : S ⊗[R] E R ≃ₐ[S] DualNumber S :=
  (ExteriorAlgebra.baseChangeEquiv R R S).trans
    ((CliffordAlgebra.equivOfIsometry (line R S)).trans CliffordAlgebraDualNumber.equiv)

private lemma overEven_line {S : Type*} [CommRing S] [Algebra R S] (s : S) :
    overEven R S (s ⊗ₜ[R] ExteriorAlgebra.ι R (1 : R)) = inr s := by
  simp only [overEven, AlgEquiv.trans_apply, ExteriorAlgebra.baseChangeEquiv_apply]
  change CliffordAlgebraDualNumber.equiv (CliffordAlgebra.map (line R S).toIsometry
    (CliffordAlgebra.ι (0 : QuadraticForm S (S ⊗[R] R)) (s ⊗ₜ[R] (1 : R)))) = _
  rw [CliffordAlgebra.map_apply_ι, CliffordAlgebraDualNumber.equiv_ι, ← DualNumber.inr_eq_smul_eps]
  congr 1; exact one_smul R _

/-- **The odd primitive polynomial's dual has an exterior factor.** The graded dual, in
interleaved functional coordinates, is the tensor product of the exterior algebra on one
odd generator and the divided power algebra on its even-degree partner. This is an actual
algebra isomorphism. The divided power of index $n$ reads degree $2n$; multiplying by the
exterior generator reads degree $2n+1$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.11, printed pp. 290–291. -/
def exteriorEquiv : ExteriorAlgebra R R ⊗[R] Gamma R ≃ₐ[R] Model R :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : E R ≃ₐ[R] E R) (evenEquiv R)).trans
    ((Algebra.TensorProduct.comm R (E R) (A R)).trans ((overEven R (A R)).restrictScalars R))

lemma exterior_even (n : ℕ) : exteriorEquiv R (1 ⊗ₜ[R] gamma R n) = inl (alpha R n) := by
  change overEven R (A R) (evenEquiv R (gamma R n) ⊗ₜ[R] 1) = _
  rw [evenEquiv_gamma]; exact (overEven R (A R)).commutes _

lemma exterior_odd (n : ℕ) : exteriorEquiv R (ExteriorAlgebra.ι R (1 : R) ⊗ₜ[R] gamma R n) =
    inr (alpha R n) := by
  change overEven R (A R) (evenEquiv R (gamma R n) ⊗ₜ[R] ExteriorAlgebra.ι R (1 : R)) = _
  rw [evenEquiv_gamma]; exact overEven_line R _

lemma read_even_generator (i n : ℕ) :
    functional R (exteriorEquiv R (1 ⊗ₜ[R] gamma R i)) (X ^ n) = if n = 2 * i then 1 else 0 := by
  rw [exterior_even]; obtain ⟨k,rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [functional_even]; change reader R i (X ^ k) = _; rw [reader_power]; simp
  · rw [functional_odd]; change (0 : R) = _; rw [ite_eq_right (by omega)]

lemma read_odd_generator (i n : ℕ) : functional R (exteriorEquiv R
    (ExteriorAlgebra.ι R (1 : R) ⊗ₜ[R] gamma R i)) (X ^ n) = if n = 2 * i + 1 then 1 else 0 := by
  rw [exterior_odd]; obtain ⟨k,rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [functional_even]; change (0 : R) = _; rw [ite_eq_right (by omega)]
  · rw [functional_odd]; change reader R i (X ^ k) = _; rw [reader_power]; simp

private abbrev powerMap (k : ℕ) : R[X] →ₗ[R] R[X] :=
  (LinearMap.mulLeft R (X ^ k)).comp (expand R 2).toLinearMap

private lemma powerMap_X (k n : ℕ) : powerMap R k (X ^ n) = X ^ (2 * n + k) := by
  change X ^ k * expand R 2 (X ^ n) = _
  rw [map_pow, expand_X, ← pow_mul, ← pow_add, add_comm]

/-- **Restoring the signed tensor's ordinary exponent indices.** In each parity block,
double both polynomial exponents and add one precisely on the odd sides. This is the
underlying linear map back to the ordinary tensor module; it does not identify ordinary
multiplication there with the signed tensor multiplication.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.11, printed p. 290, for the odd primitive
coproduct by parity. The tensor coordinate conversion is derived here. -/
def unpack : Square R →ₗ[R] Block R where
  toFun v := TensorProduct.map (powerMap R 0) (powerMap R 0) v.re +
    TensorProduct.map (powerMap R 1) (powerMap R 0) v.imI +
    TensorProduct.map (powerMap R 0) (powerMap R 1) v.imJ +
    TensorProduct.map (powerMap R 1) (powerMap R 1) v.imK
  map_add' a b := by simp; abel
  map_smul' r a := by simp [smul_add]

private abbrev pairBasis := (basisMonomials R).tensorProduct (basisMonomials R)

private lemma pair_power (i j : ℕ) : pairBasis R (i, j) = (X ^ i) ⊗ₜ[R] (X ^ j) := by
  simp [pairBasis, Module.Basis.tensorProduct_apply, monomial_one_right_eq_X_pow]

private def pack : Block R →ₗ[R] Square R :=
  (pairBasis R).constr R fun ij => left R ^ ij.1 * right R ^ ij.2

private lemma pack_pure (i j : ℕ) : pack R ((X ^ i) ⊗ₜ[R] (X ^ j)) = left R ^ i * right R ^ j := by
  rw [← pair_power, pack, Module.Basis.constr_basis]

lemma unpack_pure (i j : ℕ) : unpack R (left R ^ i * right R ^ j) = (X ^ i) ⊗ₜ[R] (X ^ j) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i <;> obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' j <;>
    simp only [pow_succ (left R), pow_succ (right R), left_even, right_even] <;>
    simp [QuaternionAlgebra.algebraMap_eq, left, right, unpack, Algebra.TensorProduct.tmul_mul_tmul,
      powerMap_X]

private lemma unpack_pack : (unpack R).comp (pack R) = LinearMap.id := by
  apply (pairBasis R).ext; rintro ⟨i, j⟩
  rw [pair_power, LinearMap.comp_apply, pack_pure, unpack_pure]
  rfl

private def slot (a b : Bool) : Block R →ₗ[R] Square R where
  toFun z := ⟨if !a && !b then z else 0, if a && !b then z else 0,
    if !a && b then z else 0, if a && b then z else 0⟩
  map_add' u v := by cases a <;> cases b <;> apply QuaternionAlgebra.ext <;> simp
  map_smul' r u := by cases a <;> cases b <;> apply QuaternionAlgebra.ext <;> simp

private lemma pack_slot (a b : Bool) : ((pack R).comp (unpack R)).comp (slot R a b) =
    slot R a b := by
  apply (pairBasis R).ext; rintro ⟨i, j⟩; rw [pair_power]
  cases a <;> cases b <;>
    simp [slot, unpack, powerMap_X, pack_pure, pow_succ (left R), pow_succ (right R),
      left_even, right_even, QuaternionAlgebra.algebraMap_eq, left, right,
      Algebra.TensorProduct.tmul_mul_tmul]

private lemma pack_unpack (q : Square R) : pack R (unpack R q) = q := by
  have h : q = slot R false false q.re + slot R true false q.imI +
      slot R false true q.imJ + slot R true true q.imK := by
    apply QuaternionAlgebra.ext <;> simp [slot]
  have he (a b : Bool) (v : Block R) : pack R (unpack R (slot R a b v)) = slot R a b v :=
    LinearMap.congr_fun (pack_slot R a b) v
  conv_lhs => rw [h]
  simp only [map_add, he]; exact h.symm

/-- **Parity blocks give the underlying tensor square of the odd polynomial algebra.**
Sending the ordered signed monomial $I^iJ^j$ to $X^i\otimes X^j$ is a linear equivalence.
The reverse ordering instead has the Koszul sign. This identification is linear, not an
identification of the signed and unsigned algebra structures in general.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Proposition 3C.10 and Example 3C.11, printed p. 290, for
the signed tensor product rule. The four-block linear identification is derived here. -/
def tensorCoordinates : Square R ≃ₗ[R] Block R := LinearEquiv.ofLinearMap (unpack R) (pack R)
  (unpack_pack R) (LinearMap.ext (pack_unpack R))

lemma tensorCoordinates_pure (i j : ℕ) :
    tensorCoordinates R (left R ^ i * right R ^ j) = (X ^ i) ⊗ₜ[R] (X ^ j) := unpack_pure ..

/-- **The exterior presentation multiplies by transposing the signed coproduct.** In the
ordinary tensor module, first take the signed primitive coproduct and restore its exponent
indices. Apply the two linear functionals on the tensor factors and multiply their values.
The result is the value of their product in the exterior–divided-power presentation.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.11, printed pp. 290–291. -/
theorem transpose_odd (f g : Model R) (p : R[X]) : functional R (f * g) p =
    LinearMap.mul' R R (TensorProduct.map (functional R f) (functional R g)
      (tensorCoordinates R (signedDiagonal R p))) := by
  let pair := (LinearMap.mul' R R).comp (TensorProduct.map (functional R f) (functional R g))
  have he : (tensorRead R f g).comp (pack R) = pair := by
    apply (pairBasis R).ext; rintro ⟨i, j⟩; rw [pair_power, LinearMap.comp_apply, pack_pure,
      tensorRead_pure]; rfl
  have ht := LinearMap.congr_fun he (unpack R (signedDiagonal R p))
  change tensorRead R f g (pack R (unpack R (signedDiagonal R p))) = _ at ht
  rw [pack_unpack] at ht
  exact (LinearMap.congr_fun (product_functional R f g) p).trans ht

end PrimitivePolynomialDual.Odd
