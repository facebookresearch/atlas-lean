/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SimpleModule.BrauerNesbittField
public import MathlibExt.RingTheory.SimpleModule.BaseChangeGaloisTwist

/-!
# Galois-stable modules over an extension of scalars

Let `K/k` be a field extension, `A` a `k`-algebra and `M` a `K ⊗[k] A`-module of finite dimension
over `K`. For `σ ∈ Gal(K/k)`, the conjugate `σM` is `M` with `u ∈ K ⊗[k] A` acting as `σ⁻¹ ⊗ id`
of `u` acts on `M` (`TensorProduct.BaseChange.GaloisConj`). The elements `1 ⊗ a` act on `σM` as on
`M`, but their characteristic polynomials over `K` are the conjugates by `σ` of those on `M`. So if
`M` is semisimple and these characteristic polynomials have coefficients in `k`, then `σM ≅ M`, by
the Brauer–Nesbitt theorem: `M` has a bijection semilinear over `σ ⊗ id`.

* `TensorProduct.BaseChange.charpoly_galoisConj`: the characteristic polynomials on `σM`;
* `IsSemisimpleModule.exists_galoisSemilinearEquiv_of_charpoly_mem`: the stability.

## References

* G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008, version of
  13 February 2012, Definition 2.2.7, pp. 28–29, for the conjugate module, and Theorem 2.4.6, p. 36.
-/

@[expose] public section

set_option autoImplicit false

open scoped TensorProduct TensorProduct.BaseChange
open Polynomial

namespace TensorProduct.BaseChange

variable {k K A : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]

set_option linter.unusedVariables false in
/-- The conjugate `σM` of a `K ⊗[k] A`-module `M` by `σ ∈ Gal(K/k)`: the type `M`, with
`u ∈ K ⊗[k] A` acting as `(σ⁻¹ ⊗ id) u` and `c ∈ K` as `σ⁻¹ c` act on `M`. -/
@[nolint unusedArguments]
def GaloisConj (A : Type*) [Ring A] [Algebra k A] (σ : K ≃ₐ[k] K) (M : Type*) : Type _ := M

namespace GaloisConj

variable (σ : K ≃ₐ[k] K) (M : Type*) [AddCommGroup M] [Module K M] [Module (K ⊗[k] A) M]
  [IsScalarTower K (K ⊗[k] A) M]

instance : AddCommGroup (GaloisConj A σ M) := ‹AddCommGroup M›

noncomputable instance : Module (K ⊗[k] A) (GaloisConj A σ M) :=
  Module.compHom M (galoisRingEquiv (A := A) σ).symm.toRingHom

noncomputable instance : Module K (GaloisConj A σ M) :=
  Module.compHom M (σ.symm : K ≃+* K).toRingHom

/-- The identity of `M`, as a bijection `M → σM` semilinear over `σ ⊗ id`. -/
noncomputable def equiv : M ≃ₛₗ[(galoisRingEquiv (A := A) σ).toRingHom] GaloisConj A σ M where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' u x := by
    change u • x = (galoisRingEquiv (A := A) σ).symm (galoisRingEquiv (A := A) σ u) • x
    rw [RingEquiv.symm_apply_apply]
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identity map `σM → M`. -/
def toFun : GaloisConj A σ M → M := id

omit [Module K M] [IsScalarTower K (K ⊗[k] A) M] in
theorem smul_def (u : K ⊗[k] A) (x : GaloisConj A σ M) :
    toFun σ M (u • x) = (galoisRingEquiv (A := A) σ).symm u • toFun σ M x :=
  rfl

omit [Module (K ⊗[k] A) M] [IsScalarTower K (K ⊗[k] A) M] in
theorem smul_def' (c : K) (x : GaloisConj A σ M) : toFun σ M (c • x) = σ.symm c • toFun σ M x :=
  rfl

instance : IsScalarTower K (K ⊗[k] A) (GaloisConj A σ M) where
  smul_assoc c u x := by
    change toFun σ M ((c • u) • x) = toFun σ M (c • u • x)
    rw [smul_def, smul_def', smul_def]
    have h1 : (galoisRingEquiv (A := A) σ).symm (c ⊗ₜ[k] (1 : A)) = σ.symm c ⊗ₜ[k] (1 : A) := rfl
    rw [_root_.Algebra.smul_def, _root_.Algebra.TensorProduct.algebraMap_apply,
      _root_.Algebra.algebraMap_self,
      RingHom.id_apply, map_mul, h1, mul_smul]
    convert smul_one_smul (K ⊗[k] A) (σ.symm c)
      ((galoisRingEquiv (A := A) σ).symm u • toFun σ M x) using 2
    rw [_root_.Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

variable {σ M} in
/-- The basis of `σM` over `K` with the vectors `b i` of a basis `b` of `M` over `K`; its
coordinates are `(basis b).repr x i = σ (b.repr x i)`. -/
noncomputable def basis {ι : Type*} (b : Module.Basis ι K M) :
    Module.Basis ι K (GaloisConj A σ M) :=
  Module.Basis.ofRepr
    { toFun := fun x => (b.repr (toFun σ M x)).mapRange σ (map_zero σ)
      invFun := fun f => b.repr.symm (f.mapRange σ.symm (map_zero σ.symm))
      map_add' := fun x y => by
        ext i
        change σ (b.repr (toFun σ M x + toFun σ M y) i) =
          σ (b.repr (toFun σ M x) i) + σ (b.repr (toFun σ M y) i)
        rw [map_add, Finsupp.add_apply, map_add]
      map_smul' := fun c x => by
        ext i
        change σ (b.repr (σ.symm c • toFun σ M x) i) = c * σ (b.repr (toFun σ M x) i)
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, AlgEquiv.apply_symm_apply]
      left_inv := fun x => by
        have : ((b.repr (toFun σ M x)).mapRange σ (map_zero σ)).mapRange σ.symm
            (map_zero σ.symm) = b.repr (toFun σ M x) := by
          ext i
          simp
        change b.repr.symm (((b.repr (toFun σ M x)).mapRange σ (map_zero σ)).mapRange σ.symm
          (map_zero σ.symm)) = toFun σ M x
        rw [this, LinearEquiv.symm_apply_apply]
      right_inv := fun f => by
        ext i
        change σ (b.repr (b.repr.symm (f.mapRange σ.symm (map_zero σ.symm))) i) = f i
        rw [LinearEquiv.apply_symm_apply]
        simp }

omit [Module (K ⊗[k] A) M] [IsScalarTower K (K ⊗[k] A) M] in
variable {σ M} in
theorem basis_repr_apply {ι : Type*} (b : Module.Basis ι K M) (x : GaloisConj A σ M) (i : ι) :
    (basis b).repr x i = σ (b.repr (toFun σ M x) i) :=
  rfl

instance [FiniteDimensional K M] : FiniteDimensional K (GaloisConj A σ M) :=
  Module.Finite.of_basis (basis (σ := σ) (Module.finBasis K M))

omit [Module (K ⊗[k] A) M] [IsScalarTower K (K ⊗[k] A) M] in
variable {σ M} in
theorem basis_apply {ι : Type*} (b : Module.Basis ι K M) (i : ι) :
    toFun σ M (basis (A := A) (σ := σ) b i) = b i := by
  classical
  change b.repr.symm ((Finsupp.single i (1 : K)).mapRange σ.symm (map_zero σ.symm)) = b i
  rw [Finsupp.mapRange_single, map_one, Module.Basis.repr_symm_single, one_smul]

/-- **The characteristic polynomials on a conjugate module.** Let `K/k` be a field extension, `A` a
`k`-algebra, `σ ∈ Gal(K/k)` and `M` a `K ⊗[k] A`-module of finite dimension over `K`, whose
`K`-vector space structure is the one given by `K ⊗[k] A`. For `a ∈ A`, the characteristic
polynomial over `K` of `1 ⊗ a` acting on `σM` is the conjugate by `σ` of its characteristic
polynomial on `M`. -/
theorem charpoly_galoisConj [FiniteDimensional K M] (a : A) :
    (DistribSMul.toLinearMap K (GaloisConj A σ M) ((1 : K) ⊗ₜ[k] a)).charpoly =
      (DistribSMul.toLinearMap K M ((1 : K) ⊗ₜ[k] a)).charpoly.map (σ : K →+* K) := by
  classical
  let b := Module.finBasis K M
  rw [← LinearMap.charpoly_toMatrix _ (basis (σ := σ) b), ← LinearMap.charpoly_toMatrix _ b,
    ← Matrix.charpoly_map]
  congr 1
  ext i j
  rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, basis_repr_apply]
  have h1 : (galoisRingEquiv (A := A) σ).symm ((1 : K) ⊗ₜ[k] a) = (1 : K) ⊗ₜ[k] a := by
    change σ.symm 1 ⊗ₜ[k] a = 1 ⊗ₜ[k] a
    rw [map_one]
  change σ (b.repr ((galoisRingEquiv (A := A) σ).symm ((1 : K) ⊗ₜ[k] a) •
    toFun σ M (basis (σ := σ) b j)) i) = σ (b.repr (((1 : K) ⊗ₜ[k] a) • b j) i)
  rw [h1, basis_apply]

end GaloisConj

end TensorProduct.BaseChange

open TensorProduct.BaseChange

/-- **A semisimple module with characteristic polynomials over the base field is Galois-stable.**
Let `K/k` be a field extension, `A` a `k`-algebra and `M` a semisimple `K ⊗[k] A`-module of finite
dimension over `K`, such that for every `a ∈ A` the characteristic polynomial over `K` of `1 ⊗ a`
acting on `M` has coefficients in `k`. Then for every `σ ∈ Gal(K/k)` there is a bijection `M → M`
semilinear over `σ ⊗ id`: `M` is isomorphic to its conjugate `σM`.

Source: G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008,
version of 13 February 2012, Theorem 2.4.6 and its proof, p. 36, with Remark 2.4.7, pp. 36–37,
applied to `M` and its conjugate (Definition 2.2.7, pp. 28–29). -/
theorem IsSemisimpleModule.exists_galoisSemilinearEquiv_of_charpoly_mem {k K A M : Type*}
    [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A] [AddCommGroup M] [Module K M]
    [Module (K ⊗[k] A) M] [IsScalarTower K (K ⊗[k] A) M] [FiniteDimensional K M]
    [IsSemisimpleModule (K ⊗[k] A) M]
    (h : ∀ a : A, (DistribSMul.toLinearMap K M ((1 : K) ⊗ₜ[k] a)).charpoly ∈
      Set.range (Polynomial.map (algebraMap k K)))
    (σ : K ≃ₐ[k] K) :
    Nonempty (M ≃ₛₗ[(galoisRingEquiv (A := A) σ).toRingHom] M) := by
  have : IsSemisimpleModule (K ⊗[k] A) (GaloisConj A σ M) := by
    rw [isSemisimpleModule_iff]
    exact (Submodule.orderIsoMapComap (GaloisConj.equiv σ M)).complementedLattice
  have hspan : Submodule.span K (Set.range fun a : A => (1 : K) ⊗ₜ[k] a) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun x => ?_
    induction x using TensorProduct.inductionOn with
    | tmul c a =>
      have : c ⊗ₜ[k] a = c • ((1 : K) ⊗ₜ[k] a) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    | add x y hx hy => exact add_mem hx hy
  obtain ⟨e⟩ := IsSemisimpleModule.nonempty_linearEquiv_of_charpoly_eq (k := K)
    (M := GaloisConj A σ M) (N := M) hspan (by
      rintro _ ⟨a, rfl⟩
      rw [GaloisConj.charpoly_galoisConj]
      obtain ⟨p, hp⟩ := h a
      rw [← hp, Polynomial.map_map]
      congr 1
      ext c
      exact σ.commutes c)
  exact ⟨(GaloisConj.equiv σ M).trans e⟩
