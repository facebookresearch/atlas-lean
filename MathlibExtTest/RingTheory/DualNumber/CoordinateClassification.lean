/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.DualNumber.BaseChange
import MathlibExt.RingTheory.DualNumber.CoordinateClassification
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Data.ZMod.Basic

/-!
# Consumers of derivations along algebra maps and dual coordinates

The examples use rings in independent universes, a non-field coefficient ring with
zero divisors, a nonidentity base map, explicit scalar-extension coefficients and
the polynomial coordinate criterion over an arbitrary commutative semiring.
-/

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.RingTheory.DualNumberCoordinates

universe uR uB uA uC

section Generic

variable {R : Type uR} {B : Type uB} {A : Type uA}
  [CommRing R] [CommRing B] [CommRing A] [Algebra R B] [Algebra R A]

-- The Leibniz law is twisted by the base map, not by an ambient algebra structure.
example (φ : B →ₐ[R] A) (d : Derivation.Along φ) (x y : B) :
    d (x * y) = φ x * d y + d x * φ y :=
  Derivation.Along.leibniz d x y

-- Postcomposition by a third coefficient algebra in another universe.
example {C : Type uC} [CommRing C] [Algebra R C] (φ : B →ₐ[R] A)
    (d : Derivation.Along φ) (g : A →ₐ[R] C) (x : B) :
    Derivation.Along.map g d x = g (d x) :=
  Derivation.Along.map_apply g d x

-- The tangent derivation of a dual-valued map, the lift of a derivation, and their composite.
example (F : B →ₐ[R] DualNumber A) (x : B) :
    DualNumber.tangentDerivation F x = (F x).snd := rfl

example (φ : B →ₐ[R] A) (d : Derivation.Along φ) (x : B) :
    DualNumber.liftDerivation φ d x = (φ x, d x) := rfl

example (φ : B →ₐ[R] A) (d : Derivation.Along φ) (x : B) :
    DualNumber.tangentDerivation (DualNumber.liftDerivation φ d) x = d x := rfl

-- The derivation equivalence and its inverse on a dual-valued map and on a pair.
example (F : B →ₐ[R] DualNumber A) (x : B) :
    (DualNumber.algHomEquivDerivation R B A F).2 x = (F x).snd := rfl

example (φ : B →ₐ[R] A) (d : Derivation.Along φ) (x : B) :
    (DualNumber.algHomEquivDerivation R B A).symm ⟨φ, d⟩ x = (φ x, d x) := rfl

example (F : B →ₐ[R] DualNumber A) :
    (DualNumber.algHomEquivDerivation R B A).symm
      (DualNumber.algHomEquivDerivation R B A F) = F :=
  (DualNumber.algHomEquivDerivation R B A).symm_apply_apply F

example (p : Σ φ : B →ₐ[R] A, Derivation.Along φ) :
    DualNumber.algHomEquivDerivation R B A
      ((DualNumber.algHomEquivDerivation R B A).symm p) = p :=
  (DualNumber.algHomEquivDerivation R B A).apply_symm_apply p

-- Rebasing changes only the recorded base map.
example (φ ψ : B →ₐ[R] A) (h : φ = ψ) (d : Derivation.Along ψ) (x : B) :
    Derivation.Along.rebase h d x = d x :=
  Derivation.Along.rebase_apply h d x

-- Mapping dual coefficients: identity, composition and the inverse of an equivalence.
example : DualNumber.mapAlgHom (AlgHom.id R A) = AlgHom.id R (DualNumber A) :=
  DualNumber.mapAlgHom_id

example {C : Type uC} [CommRing C] [Algebra R C] (f : A →ₐ[R] B) (g : B →ₐ[R] C) :
    DualNumber.mapAlgHom (g.comp f) = (DualNumber.mapAlgHom g).comp (DualNumber.mapAlgHom f) :=
  DualNumber.mapAlgHom_comp f g

example (e : A ≃ₐ[R] B) (z : DualNumber A) :
    DualNumber.mapAlgEquiv e z = DualNumber.mapAlgHom e.toAlgHom z :=
  DualNumber.mapAlgEquiv_apply e z

example (e : A ≃ₐ[R] B) (z : DualNumber B) :
    ((DualNumber.mapAlgEquiv e).symm z).fst = e.symm z.fst ∧
      ((DualNumber.mapAlgEquiv e).symm z).snd = e.symm z.snd := by
  rw [DualNumber.mapAlgEquiv_symm_apply]
  exact ⟨DualNumber.fst_mapAlgHom _ z, DualNumber.snd_mapAlgHom _ z⟩

-- First and second coefficients of derivations into dual numbers.
example (φ : B →ₐ[R] DualNumber A) (d : Derivation.Along φ) (x : B) :
    Derivation.Along.fst d x = (d x).fst := rfl

example (φ : B →ₐ[R] DualNumber A) (d e : Derivation.Along φ)
    (h : Derivation.Along.fst d = Derivation.Along.fst e) (x : B) :
    Derivation.Along.sndSub d e h x = (d x).snd - (e x).snd := rfl

-- Coordinates do not need a finite index.
example {ι : Type*} (c : ι → B) (φ : B →ₐ[R] A) (i : ι) :
    AlgHom.coordinates R A c φ i = φ (c i) :=
  AlgHom.coordinates_apply c φ i

example {ι : Type*} (c : ι → B) (φ : B →ₐ[R] A) (d : Derivation.Along φ) (i : ι) :
    Derivation.Along.coordinates c φ d i = d (c i) :=
  Derivation.Along.coordinates_apply c φ d i

-- Cancellation at a fixed dual-valued map needs no data at unrelated reductions.
example {ι : Type*} (c : ι → B) (φ : B →ₐ[R] DualNumber A)
    (hder : Function.Injective (Derivation.Along.coordinates c (DualNumber.baseAlgHom φ))) :
    Function.Injective (Derivation.Along.coordinates c φ) :=
  Derivation.Along.coordinates_dual_injective c φ hder

-- Scalar extension coefficients and both inverse identities.
example (a : A) (z : DualNumber R) :
    DualNumber.tensorAlgEquivBaseChange R A (a ⊗ₜ[R] z) = (z.fst • a, z.snd • a) := by
  rw [DualNumber.tensorAlgEquivBaseChange_apply, DualNumber.tensorToBaseChange_tmul]

example (z : DualNumber A) :
    (DualNumber.tensorAlgEquivBaseChange R A).symm z =
      z.fst ⊗ₜ[R] 1 + z.snd ⊗ₜ[R] DualNumber.eps := by
  rw [DualNumber.tensorAlgEquivBaseChange_symm_apply, DualNumber.baseChangeToTensor_apply]

-- The inverse sends `ε` to `1 ⊗ ε`.
example : DualNumber.baseChangeToTensor R A DualNumber.eps =
    (1 : A) ⊗ₜ[R] (DualNumber.eps : DualNumber R) := by
  simp

example (z : DualNumber A) :
    DualNumber.tensorAlgEquivBaseChange R A ((DualNumber.tensorAlgEquivBaseChange R A).symm z) =
      z :=
  (DualNumber.tensorAlgEquivBaseChange R A).apply_symm_apply z

example (z : A ⊗[R] DualNumber R) :
    (DualNumber.tensorAlgEquivBaseChange R A).symm (DualNumber.tensorAlgEquivBaseChange R A z) =
      z :=
  (DualNumber.tensorAlgEquivBaseChange R A).symm_apply_apply z

example {C : Type uC} [CommRing C] [Algebra R C] (f : A →ₐ[R] C) (z : A ⊗[R] DualNumber R) :
    DualNumber.mapAlgHom f (DualNumber.tensorToBaseChange R A z) =
      DualNumber.tensorToBaseChange R C
        (Algebra.TensorProduct.map f (AlgHom.id R (DualNumber R)) z) :=
  DualNumber.mapAlgHom_tensorToBaseChange R A f z

-- The linear coefficient equivalence for a module that is not an algebra.
example (M : Type*) [AddCommGroup M] [Module R M] (m : M) (r s : R) :
    DualNumber.tensorLinearEquivPair R M (m ⊗ₜ[R] (r, s)) = (r • m, s • m) :=
  DualNumber.tensorLinearEquivPair_tmul R M m (r, s)

-- The inverse of the linear coefficient equivalence sends `(m, n)` to `m ⊗ 1 + n ⊗ ε`.
example (M : Type*) [AddCommGroup M] [Module R M] (m n : M) :
    (DualNumber.tensorLinearEquivPair R M).symm (m, n) =
      m ⊗ₜ[R] (1 : DualNumber R) + n ⊗ₜ[R] DualNumber.eps := by
  rw [LinearEquiv.symm_apply_eq, map_add, DualNumber.tensorLinearEquivPair_tmul,
    DualNumber.tensorLinearEquivPair_tmul]
  simp

-- Naturality along a linear map that is not injective: the first projection of `M × M`.
example (M : Type*) [AddCommGroup M] [Module R M] (z : (M × M) ⊗[R] DualNumber R) :
    DualNumber.tensorLinearEquivPair R M (TensorProduct.map (LinearMap.fst R M M) LinearMap.id z) =
      ((DualNumber.tensorLinearEquivPair R (M × M) z).1.1,
        (DualNumber.tensorLinearEquivPair R (M × M) z).2.1) :=
  DualNumber.tensorLinearEquivPair_natural R (M × M) M (LinearMap.fst R M M) z

-- Substituting a dual-valued map in `B[ε]`: the fresh `ε` goes to the target `ε`.
example (F : B →ₐ[R] DualNumber A) (b c : B) :
    DualNumber.substitution F (b, c) = ((F b).fst, (F b).snd + (F c).fst) := by
  apply TrivSqZeroExt.ext
  · exact DualNumber.fst_substitution F (b, c)
  · exact DualNumber.snd_substitution F (b, c)

-- For the identity of `A[ε]`, substitution is the diagonal of `(A[ε])[ε]`.
example (z : DualNumber (DualNumber A)) :
    (DualNumber.substitution (AlgHom.id R (DualNumber A)) z).fst = z.fst.fst ∧
      (DualNumber.substitution (AlgHom.id R (DualNumber A)) z).snd = z.fst.snd + z.snd.fst := by
  rw [DualNumber.fst_substitution, DualNumber.snd_substitution, AlgHom.id_apply,
    AlgHom.id_apply]
  exact ⟨rfl, rfl⟩

end Generic

section Polynomial

/-! Polynomials satisfy the coordinate criterion over any commutative semiring. -/

variable (R : Type uR) [CommSemiring R] (σ : Type*) (A : Type uA) [CommSemiring A] [Algebra R A]

private lemma polynomial_coordinates :
    Function.Bijective (AlgHom.coordinates R A (MvPolynomial.X (R := R) (σ := σ))) := by
  constructor
  · intro φ ψ h
    exact MvPolynomial.algHom_ext fun i ↦ congrFun h i
  · intro v
    exact ⟨MvPolynomial.aeval v, funext fun i ↦ MvPolynomial.aeval_X v i⟩

private lemma polynomial_derivation_coordinates (φ : MvPolynomial σ R →ₐ[R] A) :
    Function.Bijective (Derivation.Along.coordinates (MvPolynomial.X (R := R) (σ := σ)) φ) := by
  let := φ.toRingHom.toModule
  have := Derivation.Along.isScalarTower φ
  constructor
  · intro d e h
    exact MvPolynomial.derivation_ext fun i ↦ congrFun h i
  · intro v
    exact ⟨MvPolynomial.mkDerivation R v, funext fun i ↦ MvPolynomial.mkDerivation_X R v i⟩

-- Kock–Lawvere for polynomial coordinates in any coefficient algebra, with formulas.
example (F : MvPolynomial σ R →ₐ[R] DualNumber A) (i : σ) :
    (DualNumber.coordinatePairEquiv _ (polynomial_coordinates R σ A)
      (polynomial_derivation_coordinates R σ A) F).2 (MvPolynomial.X i) =
      (F (MvPolynomial.X i)).snd :=
  DualNumber.coordinatePairEquiv_snd_apply _ _ F i

example (φ ψ : MvPolynomial σ R →ₐ[R] A) (i : σ) :
    (DualNumber.coordinatePairEquiv _ (polynomial_coordinates R σ A)
      (polynomial_derivation_coordinates R σ A)).symm (φ, ψ) (MvPolynomial.X i) =
      (φ (MvPolynomial.X i), ψ (MvPolynomial.X i)) :=
  DualNumber.coordinatePairEquiv_symm_apply _ _ φ ψ i

-- The square-zero closure, in both directions of the iff.
example : Function.Bijective
    (AlgHom.coordinates R (DualNumber A) (MvPolynomial.X (R := R) (σ := σ))) :=
  DualNumber.bijective_coordinates (polynomial_coordinates R σ A)
    (polynomial_derivation_coordinates R σ A)

example (h : Function.Bijective
      (AlgHom.coordinates R (DualNumber A) (MvPolynomial.X (R := R) (σ := σ))))
    (φ : MvPolynomial σ R →ₐ[R] A) :
    Function.Bijective (Derivation.Along.coordinates (MvPolynomial.X (R := R) (σ := σ)) φ) :=
  (DualNumber.bijective_coordinates_iff (polynomial_coordinates R σ A)).mp h φ

-- Uniqueness of derivations needs only uniqueness of dual-valued maps.
example (φ : MvPolynomial σ R →ₐ[R] A) :
    Function.Injective (Derivation.Along.coordinates (MvPolynomial.X (R := R) (σ := σ)) φ) :=
  Derivation.Along.coordinates_injective_of_dual _
    (polynomial_coordinates R σ (DualNumber A)).1 φ

-- Existence of derivations needs only unique base maps and existing dual-valued maps.
example (φ : MvPolynomial σ R →ₐ[R] A) :
    Function.Surjective (Derivation.Along.coordinates (MvPolynomial.X (R := R) (σ := σ)) φ) :=
  Derivation.Along.coordinates_surjective_of_dual _ (polynomial_coordinates R σ A).1
    (polynomial_coordinates R σ (DualNumber A)).2 φ

-- Uniqueness of derivation coordinates passes to the dual numbers of a ring.
example (A' : Type uA) [CommRing A'] [Algebra R A'] (φ : MvPolynomial σ R →ₐ[R] DualNumber A') :
    Function.Injective (Derivation.Along.coordinates (MvPolynomial.X (R := R) (σ := σ)) φ) :=
  Derivation.Along.coordinates_dual_injective _ φ
    (polynomial_derivation_coordinates R σ A' (DualNumber.baseAlgHom φ)).1

-- The tangent-only equivalence uses only derivation coordinates.
example (F : MvPolynomial σ R →ₐ[R] DualNumber A) :
    DualNumber.coordinateTangentEquiv _ (polynomial_derivation_coordinates R σ A) F =
      (DualNumber.baseAlgHom F, fun i ↦ (F (MvPolynomial.X i)).snd) :=
  DualNumber.coordinateTangentEquiv_apply _ _ F

-- The tangent-only inverse prescribes the base map and the tangent tuple.
example (φ : MvPolynomial σ R →ₐ[R] A) (t : σ → A) (i : σ) :
    (DualNumber.coordinateTangentEquiv _ (polynomial_derivation_coordinates R σ A)).symm (φ, t)
        (MvPolynomial.X i) = (φ (MvPolynomial.X i), t i) :=
  TrivSqZeroExt.ext rfl (congrFun
    ((Equiv.ofBijective _ (polynomial_derivation_coordinates R σ A φ)).apply_symm_apply t) i)

-- The first map of the pair classification is reduction.
example (F : MvPolynomial σ R →ₐ[R] DualNumber A) (p : MvPolynomial σ R) :
    (DualNumber.coordinatePairEquiv _ (polynomial_coordinates R σ A)
      (polynomial_derivation_coordinates R σ A) F).1 p = (F p).fst := by
  rw [DualNumber.coordinatePairEquiv_fst]
  rfl

-- Naturality requires neither injectivity nor surjectivity of a coefficient map.
example {C : Type uC} [CommSemiring C] [Algebra R C] (g : A →ₐ[R] C)
    (F : MvPolynomial σ R →ₐ[R] DualNumber A) :
    DualNumber.coordinatePairEquiv _ (polynomial_coordinates R σ C)
        (polynomial_derivation_coordinates R σ C) ((DualNumber.mapAlgHom g).comp F) =
      (g.comp (DualNumber.coordinatePairEquiv _ (polynomial_coordinates R σ A)
          (polynomial_derivation_coordinates R σ A) F).1,
        g.comp (DualNumber.coordinatePairEquiv _ (polynomial_coordinates R σ A)
          (polynomial_derivation_coordinates R σ A) F).2) :=
  DualNumber.coordinatePairEquiv_natural _ _ _ _ g F

-- Equivalent coefficient algebras inherit both coordinate bijections.
example {C : Type uC} [CommSemiring C] [Algebra R C] (e : A ≃ₐ[R] C) :
    Function.Bijective (AlgHom.coordinates R C (MvPolynomial.X (R := R) (σ := σ))) :=
  AlgHom.coordinates_bijective_of_algEquiv _ e (polynomial_coordinates R σ A)

example {C : Type uC} [CommSemiring C] [Algebra R C] (e : A ≃ₐ[R] C)
    (φ : MvPolynomial σ R →ₐ[R] C) :
    Function.Bijective (Derivation.Along.coordinates (MvPolynomial.X (R := R) (σ := σ)) φ) :=
  Derivation.Along.coordinates_bijective_of_algEquiv _ e φ
    (polynomial_derivation_coordinates R σ A _)

end Polynomial

section Concrete

/-! A one-variable classifier over `ZMod 4`, which has a nonzero nilpotent. -/

private def evalTwo : MvPolynomial Unit (ZMod 4) →ₐ[ZMod 4] ZMod 4 :=
  MvPolynomial.aeval fun _ ↦ 2

-- A nonzero first-order point with nonidentity base; its second map sends `X` to `3`.
example :
    let hfun := polynomial_coordinates (ZMod 4) Unit (ZMod 4)
    let hder := polynomial_derivation_coordinates (ZMod 4) Unit (ZMod 4)
    let F := (DualNumber.coordinatePairEquiv _ hfun hder).symm
      (evalTwo, MvPolynomial.aeval fun _ ↦ 3)
    (F (MvPolynomial.X ())).fst = 2 ∧ (F (MvPolynomial.X ())).snd = 3 := by
  intro hfun hder F
  have h := DualNumber.coordinatePairEquiv_symm_apply (c := MvPolynomial.X) hfun hder
    evalTwo (MvPolynomial.aeval fun _ ↦ 3) ()
  simp only [evalTwo, MvPolynomial.aeval_X] at h
  exact ⟨congrArg TrivSqZeroExt.fst h, congrArg TrivSqZeroExt.snd h⟩

-- The tangent coefficient of `X ^ 2` at the base point `2` is `2 • 2 • 3 = 0` in `ZMod 4`,
-- even though the tangent coordinate `3` is a unit.
example :
    let hfun := polynomial_coordinates (ZMod 4) Unit (ZMod 4)
    let hder := polynomial_derivation_coordinates (ZMod 4) Unit (ZMod 4)
    let F := (DualNumber.coordinatePairEquiv _ hfun hder).symm
      (evalTwo, MvPolynomial.aeval fun _ ↦ 3)
    (F (MvPolynomial.X () ^ 2)).snd = 0 := by
  intro hfun hder F
  have h := DualNumber.coordinatePairEquiv_symm_apply (c := MvPolynomial.X) hfun hder
    evalTwo (MvPolynomial.aeval fun _ ↦ 3) ()
  simp only [evalTwo, MvPolynomial.aeval_X] at h
  rw [map_pow, show F (MvPolynomial.X ()) = (2, 3) from h]
  decide

-- The dual base-change equivalence works over a semiring without additive inverses.
example (z : DualNumber ℕ) :
    DualNumber.tensorAlgEquivBaseChange ℕ ℕ ((DualNumber.tensorAlgEquivBaseChange ℕ ℕ).symm z) =
      z :=
  (DualNumber.tensorAlgEquivBaseChange ℕ ℕ).apply_symm_apply z

end Concrete

end MathlibExtTest.RingTheory.DualNumberCoordinates
