/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict

/-!
# Frobenius elements fill the image of a finite Galois representation

* `MetaMathlibExt.FrobeniusFillsImage.ChebotarevFrob`: the consequence of the Chebotarev density
  theorem used here, as a hypothesis: every coset of an open normal subgroup of `Gal(ℚ̄/ℚ)` contains
  an arithmetic Frobenius element at a prime outside any given finite set.
* `MetaMathlibExt.FrobeniusFillsImage.exists_isArithFrobAt_eq_of_chebotarev`: assuming it, every
  element of the image of a representation of `Gal(ℚ̄/ℚ)` with open kernel, unramified outside a
  finite set `S`, is the image of an arithmetic Frobenius element at a prime `p ∉ S`; so the
  polynomials `det(1 - sT)` of the image have coefficients in any subfield containing those of the
  Frobenius elements.

`ChebotarevFrob` is not proved here. For an open normal subgroup `U` and `g ∈ Gal(ℚ̄/ℚ)`, it
follows from the Chebotarev density theorem for the finite Galois extension `L/ℚ` cut out by `U`
(the primes whose Frobenius class in `Gal(ℚ̄/ℚ)/U` contains the image of `g` have positive
density) and the existence of arithmetic Frobenius elements at the maximal ideals of `ℤ̄`.
-/

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.FrobeniusFillsImage

-- The absolute Galois group of `ℚ`, with its Krull topology (`DeligneSerre67.GQ` downstream).
local notation "GQ" => AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

/-- The consequence of the Chebotarev density theorem for `ℚ` used here, as a proposition: for
every open normal subgroup `U` of `GQ = Gal(ℚ̄/ℚ)`, with fixed field `L`, so that `GQ/U` is the
Galois group of the finite extension `L/ℚ`, every finite set `S` of natural numbers and every
`g ∈ GQ`, there are a prime `p ∉ S`, a maximal ideal `𝔭` of `ℤ̄` (the integral closure of `ℤ` in
`ℚ̄`) with `𝔭 ∩ ℤ = pℤ`, and an arithmetic Frobenius element `σ` at `𝔭` (`IsArithFrobAt ℤ σ 𝔭`)
with `σ⁻¹ g ∈ U`, that is `σ ∈ gU`. -/
def ChebotarevFrob : Prop :=
  ∀ U : Subgroup GQ, IsOpen (U : Set GQ) → U.Normal → ∀ (S : Finset ℕ) (g : GQ),
    ∃ p : ℕ, p.Prime ∧ p ∉ S ∧
      ∃ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal ∧
        𝔭.under ℤ = Ideal.span {(p : ℤ)} ∧ ∃ σ : GQ, IsArithFrobAt ℤ σ 𝔭 ∧ σ⁻¹ * g ∈ U

/-- **Frobenius elements fill the image of a finite Galois representation.** Let
`G = Gal(ℚ̄/ℚ)`, let `k` be a field and `φ : G → GL_n(k)` a representation that is continuous for
the discrete topology on `k` (its kernel is open), hence with finite image, and unramified outside a
finite set `S` of primes. Assume the Chebotarev density theorem in the form `ChebotarevFrob`. Then
every element of `φ(G)` is a Frobenius element `F_{φ,p}` for some prime `p ∉ S`: `φ(σ)` for an
arithmetic Frobenius element `σ` at a maximal ideal of `ℤ̄` over `p`. In particular, if the
coefficients of `det(1 - F_{φ,p} T)` (`Matrix.charpolyRev`) lie in a subfield `k₀` of `k` for every
prime `p ∉ S` and every such Frobenius element, then the coefficients of `det(1 - sT)` lie in `k₀`
for every `s ∈ φ(G)`.

Unramified at `p` and the arithmetic Frobenius elements are as in
`ModularForm.exists_galoisRep_trace_det_frob_of_weight_one`: `φ` is trivial on the inertia group of
every maximal ideal `𝔭` of `ℤ̄`, the integral closure of `ℤ` in `ℚ̄`, over `p`, and `σ` satisfies
`IsArithFrobAt ℤ σ 𝔭`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, (6.12.1), p. 523. -/
theorem exists_isArithFrobAt_eq_of_chebotarev (hCheb : ChebotarevFrob) {k : Type*} [Field k]
    {n : ℕ} (φ : GQ →* GL (Fin n) k) (hφ : IsOpen (φ.ker : Set GQ)) (S : Finset ℕ)
    (_hS : ∀ p : ℕ, p.Prime → p ∉ S →
      ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
        𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ ∈ 𝔭.inertia GQ, φ σ = 1) :
    (∀ g : GQ, ∃ p : ℕ, p.Prime ∧ p ∉ S ∧
      ∃ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal ∧
        𝔭.under ℤ = Ideal.span {(p : ℤ)} ∧ ∃ σ : GQ, IsArithFrobAt ℤ σ 𝔭 ∧ φ σ = φ g) ∧
    ∀ k₀ : Subfield k,
      (∀ p : ℕ, p.Prime → p ∉ S →
        ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
          𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
            ∀ i, (φ σ : Matrix (Fin n) (Fin n) k).charpolyRev.coeff i ∈ k₀) →
      ∀ g : GQ, ∀ i, (φ g : Matrix (Fin n) (Fin n) k).charpolyRev.coeff i ∈ k₀ := by
  have hfill : ∀ g : GQ, ∃ p : ℕ, p.Prime ∧ p ∉ S ∧
      ∃ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal ∧
        𝔭.under ℤ = Ideal.span {(p : ℤ)} ∧ ∃ σ : GQ, IsArithFrobAt ℤ σ 𝔭 ∧ φ σ = φ g := by
    intro g
    obtain ⟨p, hp, hpS, 𝔭, h𝔭, hp𝔭, σ, hσ, hσg⟩ :=
      hCheb φ.ker hφ (MonoidHom.normal_ker φ) S g
    refine ⟨p, hp, hpS, 𝔭, h𝔭, hp𝔭, σ, hσ, ?_⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hσg
    exact hσg
  refine ⟨hfill, fun k₀ hk₀ g i ↦ ?_⟩
  obtain ⟨p, hp, hpS, 𝔭, h𝔭, hp𝔭, σ, hσ, hσg⟩ := hfill g
  rw [← hσg]
  exact hk₀ p hp hpS 𝔭 h𝔭 hp𝔭 σ hσ i

end MetaMathlibExt.FrobeniusFillsImage
