/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.GaloisDescentFiniteFieldMatrix
public import MathlibExt.RepresentationTheory.BrauerNesbitt

/-!
# Realizability of a semisimple representation over a finite subfield

* `Matrix.GeneralLinearGroup.exists_conj_map_of_charpolyRev_mem`: a semisimple representation
  `φ : G →* GL n K` over a finite field `K`, such that the polynomials `det (1 - φ(s) T)` have
  coefficients in a subfield `k`, is conjugate to a representation `G →* GL n k` followed by the
  inclusion `GL n k → GL n K`. This is Lemme 6.13 of Deligne–Serre.

For each automorphism `σ` of `K` over `k`, `σ ∘ φ` is semisimple and has the same polynomials
`det (1 - φ(s) T)`, so it is isomorphic to `φ` by the Brauer–Nesbitt theorem
(`Matrix.GeneralLinearGroup.exists_conj_eq_of_charpolyRev_eq`). The descent over finite fields
(`Matrix.GeneralLinearGroup.exists_conj_map_of_galoisStable`) then gives the representation over
`k`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, Lemme 6.13 and its proof, p. 523.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial

/-- The reversed characteristic polynomial `det (1 - X • M)` commutes with a ring homomorphism
`f : R →+* S` applied to the entries: `(M.map f).charpolyRev = M.charpolyRev.map f`. -/
theorem Matrix.charpolyRev_map {R S n : Type*} [CommRing R] [CommRing S] [Fintype n]
    [DecidableEq n] (M : Matrix n n R) (f : R →+* S) :
    (M.map f).charpolyRev = M.charpolyRev.map f := by
  rw [Matrix.charpolyRev, Matrix.charpolyRev, ← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij]

namespace Matrix.GeneralLinearGroup

variable {K G n : Type*} [Field K] [Group G] [Fintype n] [DecidableEq n]

private instance (σ : K ≃+* K) : RingHomInvPair (MonoidAlgebra.mapRingEquiv G σ).toRingHom
    (MonoidAlgebra.mapRingEquiv G σ).symm.toRingHom :=
  ⟨RingHom.ext fun x => (MonoidAlgebra.mapRingEquiv G σ).symm_apply_apply x,
    RingHom.ext fun x => (MonoidAlgebra.mapRingEquiv G σ).apply_symm_apply x⟩

private instance (σ : K ≃+* K) : RingHomInvPair (MonoidAlgebra.mapRingEquiv G σ).symm.toRingHom
    (MonoidAlgebra.mapRingEquiv G σ).toRingHom :=
  ⟨RingHom.ext fun x => (MonoidAlgebra.mapRingEquiv G σ).apply_symm_apply x,
    RingHom.ext fun x => (MonoidAlgebra.mapRingEquiv G σ).symm_apply_apply x⟩

-- `σ` on coordinates intertwines the actions of `r` through `φ` and of `σ(r)` through `σ ∘ φ`.
private theorem map_asAlgebraHom (σ : K ≃+* K) (φ : G →* GL n K) (r : MonoidAlgebra K G)
    (x : n → K) :
    (fun i => σ (Representation.asAlgebraHom ((stdRep n K).comp φ) r x i)) =
      Representation.asAlgebraHom ((stdRep n K).comp ((map (σ : K →+* K)).comp φ))
        (MonoidAlgebra.mapRingEquiv G σ r) (fun i => σ (x i)) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => funext i; simp
  | add r r' hr hr' =>
    funext i
    simp only [map_add, LinearMap.add_apply, Pi.add_apply]
    rw [← congrFun hr i, ← congrFun hr' i]
  | single s c =>
    funext i
    rw [MonoidAlgebra.mapRingEquiv_single, Representation.asAlgebraHom_single,
      Representation.asAlgebraHom_single, LinearMap.smul_apply, LinearMap.smul_apply,
      MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, stdRep_apply,
      stdRep_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
    congr 1
    have hM : ((map (σ : K →+* K) (φ s) : GL n K) : Matrix n n K) =
        (φ s : Matrix n n K).map σ := by
      ext a b
      rw [Matrix.GeneralLinearGroup.map_apply, Matrix.map_apply]
      rfl
    rw [hM]
    exact RingHom.map_mulVec (σ : K →+* K) (φ s : Matrix n n K) x i

/- The bijection of the modules of `φ` and `σ ∘ φ` given by `σ` on coordinates, semilinear over
`σ` acting on the coefficients of `K[G]`. -/
private noncomputable def asModuleMapEquiv (σ : K ≃+* K) (φ : G →* GL n K) :
    Representation.asModule ((stdRep n K).comp φ) ≃ₛₗ[(MonoidAlgebra.mapRingEquiv G σ).toRingHom]
      Representation.asModule ((stdRep n K).comp ((map (σ : K →+* K)).comp φ)) where
  toFun m := (Representation.asModuleEquiv ((stdRep n K).comp ((map (σ : K →+* K)).comp φ))).symm
    (fun i => σ (Representation.asModuleEquiv ((stdRep n K).comp φ) m i))
  invFun m := (Representation.asModuleEquiv ((stdRep n K).comp φ)).symm fun i =>
    σ.symm (Representation.asModuleEquiv ((stdRep n K).comp ((map (σ : K →+* K)).comp φ)) m i)
  map_add' m m' := by
    rw [← map_add]
    congr 1
    funext i
    simp
  map_smul' r m := by
    apply (Representation.asModuleEquiv
      ((stdRep n K).comp ((map (σ : K →+* K)).comp φ))).injective
    rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
      Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]
    exact map_asAlgebraHom σ φ r _
  left_inv m := by simp
  right_inv m := by simp

-- `σ ∘ φ` is semisimple when `φ` is.
private theorem isSemisimpleModule_asModule_map (σ : K ≃+* K) (φ : G →* GL n K)
    [IsSemisimpleModule (MonoidAlgebra K G) (Representation.asModule ((stdRep n K).comp φ))] :
    IsSemisimpleModule (MonoidAlgebra K G)
      (Representation.asModule ((stdRep n K).comp ((map (σ : K →+* K)).comp φ))) :=
  (isSemisimpleModule_iff _ _).2
    (Submodule.orderIsoMapComap (asModuleMapEquiv σ φ)).complementedLattice

/-- **Realizability of a semisimple representation over a finite subfield.** Let `G` be a group,
`K` a finite field and `φ : G → GL n K` a semisimple representation: the `K[G]`-module of
`(stdRep n K).comp φ` is semisimple. Let `k` be a subfield of `K` (a field `k` with an embedding
`algebraMap k K`) containing the coefficients of the polynomials `det (1 - φ(s) T)` for all
`s ∈ G`. Then `φ` is realizable over `k`: there is a representation `ρ : G → GL n k` such that
`φ` is isomorphic to `ρ` followed by the inclusion `GL n k → GL n K`, that is, conjugate to it by
an element `g` of `GL n K`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup.
(4) 7 (1974), 507–530, Lemme 6.13 and its proof, p. 523. -/
theorem exists_conj_map_of_charpolyRev_mem {k : Type*} [Field k] [Algebra k K] [Finite K]
    (φ : G →* GL n K)
    [IsSemisimpleModule (MonoidAlgebra K G) (Representation.asModule ((stdRep n K).comp φ))]
    (h : ∀ s : G, (φ s : Matrix n n K).charpolyRev ∈ Set.range (Polynomial.map (algebraMap k K))) :
    ∃ (ρ : G →* GL n k) (g : GL n K), ∀ s : G, φ s = g * map (algebraMap k K) (ρ s) * g⁻¹ := by
  have : Finite k := Finite.of_injective _ (algebraMap k K).injective
  refine exists_conj_map_of_galoisStable φ fun σ => ?_
  have : IsSemisimpleModule (MonoidAlgebra K G)
      (Representation.asModule ((stdRep n K).comp ((map (σ : K →+* K)).comp φ))) :=
    isSemisimpleModule_asModule_map (σ : K ≃+* K) φ
  refine exists_conj_eq_of_charpolyRev_eq φ ((map (σ : K →+* K)).comp φ) fun s => ?_
  obtain ⟨p, hp⟩ := h s
  have hM : (((map (σ : K →+* K)).comp φ) s : Matrix n n K) =
      (φ s : Matrix n n K).map (σ : K →+* K) := by
    ext a b
    rw [MonoidHom.comp_apply, Matrix.GeneralLinearGroup.map_apply, Matrix.map_apply]
  rw [hM, Matrix.charpolyRev_map, ← hp, Polynomial.map_map]
  congr 1
  exact RingHom.ext fun x => (σ.commutes x).symm

end Matrix.GeneralLinearGroup
