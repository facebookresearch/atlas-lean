/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Physlib.Relativity.MinkowskiMatrix
import Mathlib.Basic.Complex.BigOperators

/-!
# Gauge cancellation in the lowest-order Compton amplitude

Replacing one photon polarization by that photon's momentum in the second-order Compton
matrix gives an amplitude whose matrix element between Dirac spinors vanishes: the two
orderings of emission and absorption cancel exactly. This is the tree-level case of the
gauge (Ward) identity. Feynman slash matrices square to the Minkowski square times the
identity by the Clifford relation, so the off-pole denominators are invertible; momentum
conservation writes each photon slash as a difference of a denominator and a Dirac
operator, and the two orderings telescope against the incoming and outgoing Dirac
equations.

## Main results

- `WantedExt.Physics.comptonSlash`: Feynman slash contraction of a four-vector.
- `WantedExt.Physics.compton_gauge_cancellation`: replacing either photon's
  polarization by its momentum makes the sum of the two orderings vanish between
  Dirac spinors, off the propagator poles.

Source: R. P. Feynman, *Space-Time Approach to Quantum Electrodynamics*, Physical Review
76 (1949), 769–789, §4, Eq. (15), p. 776, and §8, pp. 780–781, including Eq. (34),
https://doi.org/10.1103/PhysRev.76.769;
published scan: https://authors.library.caltech.edu/records/ppc9p-p4r89.
J. C. Ward, *An Identity in Quantum Electrodynamics*, Physical Review 78 (1950), 182,
https://doi.org/10.1103/PhysRev.78.182.
-/

open Matrix
open scoped BigOperators

namespace WantedExt.Physics

public noncomputable def comptonSlash
    (γ : (Fin 1 ⊕ Fin 3) → Matrix (Fin 4) (Fin 4) ℂ)
    (a : (Fin 1 ⊕ Fin 3) → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ μ, ∑ ν, ((minkowskiMatrix μ ν : ℂ) * a μ) • γ ν

private theorem slash_diagonal
    (γ : (Fin 1 ⊕ Fin 3) → Matrix (Fin 4) (Fin 4) ℂ)
    (a : (Fin 1 ⊕ Fin 3) → ℂ) :
    comptonSlash γ a = ∑ μ, ((minkowskiMatrix μ μ : ℂ) * a μ) • γ μ := by
  simp only [comptonSlash]
  refine Finset.sum_congr rfl fun μ _ => ?_
  refine Finset.sum_eq_single_of_mem μ (Finset.mem_univ μ) fun ν _ hν => ?_
  have h0 : minkowskiMatrix μ ν = 0 := minkowskiMatrix.off_diag_zero (Ne.symm hν)
  simp only [h0, Complex.ofReal_zero, zero_mul, zero_smul]

private theorem slash_add
    (γ : (Fin 1 ⊕ Fin 3) → Matrix (Fin 4) (Fin 4) ℂ)
    (a b : (Fin 1 ⊕ Fin 3) → ℂ) :
    comptonSlash γ (fun μ => a μ + b μ) = comptonSlash γ a + comptonSlash γ b := by
  simp only [comptonSlash, mul_add, add_smul, Finset.sum_add_distrib]

private theorem slash_square_aux
    (γ : (Fin 1 ⊕ Fin 3) → Matrix (Fin 4) (Fin 4) ℂ)
    (hClifford : ∀ μ ν, γ μ * γ ν + γ ν * γ μ =
      (2 * (minkowskiMatrix μ ν : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ))
    (c : (Fin 1 ⊕ Fin 3) → ℂ) :
    (∑ μ, c μ • γ μ) * (∑ μ, c μ • γ μ) =
      ((∑ μ, ∑ ν, c μ * c ν * (minkowskiMatrix μ ν : ℂ))) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  simp only [Fintype.sum_mul_sum, smul_mul_smul]
  have hswap : (∑ μ, ∑ ν, ((c μ * c ν) • (γ μ * γ ν)))
      = ∑ μ, ∑ ν, ((c ν * c μ) • (γ ν * γ μ)) := Finset.sum_comm
  have hpair : ∀ μ ν, ((c μ * c ν) • (γ μ * γ ν)) + ((c ν * c μ) • (γ ν * γ μ))
      = (2 : ℂ) • (((c μ * c ν * (minkowskiMatrix μ ν : ℂ))) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ)) := fun μ ν => by
    rw [mul_comm (c ν) (c μ), ← smul_add, hClifford μ ν, smul_smul, smul_smul]
    congr 1
    ring
  have hsum : (∑ μ, ∑ ν, ((c μ * c ν) • (γ μ * γ ν)))
      + (∑ μ, ∑ ν, ((c ν * c μ) • (γ ν * γ μ)))
      = (2 : ℂ) • (((∑ μ, ∑ ν, c μ * c ν * (minkowskiMatrix μ ν : ℂ))) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    simp only [← Finset.sum_add_distrib, hpair, ← Finset.smul_sum, ← Finset.sum_smul]
  have h2 : (2 : ℂ) • (∑ μ, ∑ ν, ((c μ * c ν) • (γ μ * γ ν)))
      = (2 : ℂ) • (((∑ μ, ∑ ν, c μ * c ν * (minkowskiMatrix μ ν : ℂ))) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    rw [two_smul]
    nth_rewrite 2 [hswap]
    exact hsum
  have h20 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hcancel : (∑ μ, ∑ ν, ((c μ * c ν) • (γ μ * γ ν)))
      = ((∑ μ, ∑ ν, c μ * c ν * (minkowskiMatrix μ ν : ℂ))) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    calc (∑ μ, ∑ ν, ((c μ * c ν) • (γ μ * γ ν)))
        = (((2 : ℂ)⁻¹ * 2) • (∑ μ, ∑ ν, ((c μ * c ν) • (γ μ * γ ν)))) := by
          rw [inv_mul_cancel₀ h20, one_smul]
      _ = ((2 : ℂ)⁻¹) • ((2 : ℂ) • (∑ μ, ∑ ν, ((c μ * c ν) • (γ μ * γ ν)))) := by
          rw [smul_smul]
      _ = ((2 : ℂ)⁻¹) • ((2 : ℂ) • (((∑ μ, ∑ ν, c μ * c ν *
          (minkowskiMatrix μ ν : ℂ))) • (1 : Matrix (Fin 4) (Fin 4) ℂ))) := by
          rw [h2]
      _ = (((2 : ℂ)⁻¹ * 2) • (((∑ μ, ∑ ν, c μ * c ν *
          (minkowskiMatrix μ ν : ℂ))) • (1 : Matrix (Fin 4) (Fin 4) ℂ))) := by
          rw [smul_smul]
      _ = ((∑ μ, ∑ ν, c μ * c ν * (minkowskiMatrix μ ν : ℂ))) •
          (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
          rw [inv_mul_cancel₀ h20, one_smul]
  exact hcancel

private theorem slash_square
    (γ : (Fin 1 ⊕ Fin 3) → Matrix (Fin 4) (Fin 4) ℂ)
    (hClifford : ∀ μ ν, γ μ * γ ν + γ ν * γ μ =
      (2 * (minkowskiMatrix μ ν : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ))
    (a : (Fin 1 ⊕ Fin 3) → ℝ) :
    comptonSlash γ (fun μ => (a μ : ℂ)) * comptonSlash γ (fun μ => (a μ : ℂ)) =
      ((dotProduct a (minkowskiMatrix *ᵥ a) : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have haux := slash_square_aux γ hClifford
    (fun μ => (minkowskiMatrix μ μ : ℂ) * (a μ : ℂ))
  rw [slash_diagonal, haux]
  congr 1
  have hinner : ∀ μ, (∑ ν, ((minkowskiMatrix μ μ : ℂ) * (a μ : ℂ)) *
      (((minkowskiMatrix ν ν : ℂ) * (a ν : ℂ))) * (minkowskiMatrix μ ν : ℂ))
      = ((minkowskiMatrix μ μ : ℂ) * (a μ : ℂ)) *
        (((minkowskiMatrix μ μ : ℂ) * (a μ : ℂ))) * (minkowskiMatrix μ μ : ℂ) :=
    fun μ => by
      refine Finset.sum_eq_single_of_mem μ (Finset.mem_univ μ) fun ν _ hν => ?_
      have h0 : minkowskiMatrix μ ν = 0 := minkowskiMatrix.off_diag_zero (Ne.symm hν)
      simp only [h0, Complex.ofReal_zero, mul_zero]
  simp only [hinner]
  have hmulVec : ∀ μ, (minkowskiMatrix *ᵥ a) μ = minkowskiMatrix μ μ * a μ := by
    intro μ
    rw [minkowskiMatrix.as_diagonal, Matrix.mulVec_diagonal, Matrix.diagonal_apply_eq]
  simp only [dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hmulVec μ]
  push_cast
  have hη : (minkowskiMatrix μ μ : ℂ) * (minkowskiMatrix μ μ : ℂ) = 1 := by
    exact_mod_cast minkowskiMatrix.η_apply_mul_η_apply_diag μ
  have hrw : ((minkowskiMatrix μ μ : ℂ) * (a μ : ℂ)) *
      (((minkowskiMatrix μ μ : ℂ) * (a μ : ℂ))) * (minkowskiMatrix μ μ : ℂ)
      = ((minkowskiMatrix μ μ : ℂ) * (minkowskiMatrix μ μ : ℂ)) *
        ((a μ : ℂ) * ((minkowskiMatrix μ μ : ℂ) * (a μ : ℂ))) := by
    ring
  rw [hrw, hη, one_mul]

private theorem slash_det
    (γ : (Fin 1 ⊕ Fin 3) → Matrix (Fin 4) (Fin 4) ℂ)
    (hClifford : ∀ μ ν, γ μ * γ ν + γ ν * γ μ =
      (2 * (minkowskiMatrix μ ν : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ))
    (a : (Fin 1 ⊕ Fin 3) → ℝ) (m : ℝ)
    (h : dotProduct a (minkowskiMatrix *ᵥ a) ≠ m ^ 2) :
    IsUnit (comptonSlash γ (fun μ => (a μ : ℂ)) -
      (m : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det := by
  have hSS := slash_square γ hClifford a
  have hmul : (comptonSlash γ (fun μ => (a μ : ℂ)) - (m : ℂ) • 1) *
      (comptonSlash γ (fun μ => (a μ : ℂ)) + (m : ℂ) • 1)
      = (((dotProduct a (minkowskiMatrix *ᵥ a) : ℝ) : ℂ) - (m : ℂ) * (m : ℂ)) • 1 := by
    rw [sub_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, mul_one, mul_one, one_mul, smul_smul]
    rw [hSS, sub_smul]
    abel
  have hc : (((dotProduct a (minkowskiMatrix *ᵥ a) : ℝ) : ℂ) - (m : ℂ) * (m : ℂ)) ≠ 0 := by
    have h1 : (m : ℂ) * (m : ℂ) = (((m ^ 2 : ℝ)) : ℂ) := by
      push_cast
      ring
    rw [h1, ← Complex.ofReal_sub]
    exact_mod_cast sub_ne_zero.mpr h
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
  have hXY : (comptonSlash γ (fun μ => (a μ : ℂ)) - (m : ℂ) • 1).det *
      (comptonSlash γ (fun μ => (a μ : ℂ)) + (m : ℂ) • 1).det ≠ 0 := by
    rw [hdet]
    exact pow_ne_zero _ hc
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hXY)

private theorem ward_cancel
    (A B E P Q : Matrix (Fin 4) (Fin 4) ℂ) (u v : Fin 4 → ℂ)
    (hA : IsUnit A.det) (hB : IsUnit B.det)
    (hP : P *ᵥ u = 0) (hQ : v ᵥ* Q = 0) :
    dotProduct v (((Q - A) * A⁻¹ * E + E * B⁻¹ * (B - P)) *ᵥ u) = 0 := by
  have hA1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hB1 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hB
  have h1 : (Q - A) * A⁻¹ * E = Q * A⁻¹ * E - E := by
    rw [sub_mul, hA1, sub_mul, one_mul]
  have h2 : E * B⁻¹ * (B - P) = E - E * B⁻¹ * P := by
    rw [mul_sub, mul_assoc, hB1, mul_one]
  have hM : (Q - A) * A⁻¹ * E + E * B⁻¹ * (B - P) = Q * A⁻¹ * E - E * B⁻¹ * P := by
    rw [h1, h2]
    abel
  rw [hM, Matrix.sub_mulVec, dotProduct_sub]
  have t1 : dotProduct v ((Q * A⁻¹ * E) *ᵥ u) = 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.vecMul_vecMul, hQ,
      Matrix.zero_vecMul, zero_dotProduct]
  have t2 : dotProduct v ((E * B⁻¹ * P) *ᵥ u) = 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP, Matrix.mulVec_zero,
      Matrix.mulVec_zero, dotProduct_zero]
  rw [t1, t2, sub_self]

private theorem ward_cancel_first
    (A B E P Q S : Matrix (Fin 4) (Fin 4) ℂ) (u v : Fin 4 → ℂ)
    (hA : IsUnit A.det) (hB : IsUnit B.det)
    (hP : P *ᵥ u = 0) (hQ : v ᵥ* Q = 0)
    (hS1 : S = Q - A) (hS2 : S = B - P) :
    dotProduct v ((S * A⁻¹ * E + E * B⁻¹ * S) *ᵥ u) = 0 := by
  nth_rewrite 1 [hS1]
  rw [hS2]
  exact ward_cancel A B E P Q u v hA hB hP hQ

private theorem ward_cancel_second
    (A B E P Q S : Matrix (Fin 4) (Fin 4) ℂ) (u v : Fin 4 → ℂ)
    (hA : IsUnit A.det) (hB : IsUnit B.det)
    (hP : P *ᵥ u = 0) (hQ : v ᵥ* Q = 0)
    (hS1 : S = A - P) (hS2 : S = Q - B) :
    dotProduct v ((E * A⁻¹ * S + S * B⁻¹ * E) *ᵥ u) = 0 := by
  nth_rewrite 1 [hS1]
  rw [hS2, add_comm]
  exact ward_cancel B A E P Q u v hB hA hP hQ

/-- **Gauge cancellation in the lowest-order Compton amplitude.** Let the arbitrary complex
`4 × 4` matrices `γ` satisfy the Clifford relation for `η = diag(1, -1, -1, -1)`.
Four-vector coordinates use `Fin 1 ⊕ Fin 3`, with time coordinate `Sum.inl 0`;
`comptonSlash γ a = ∑ μ, ∑ ν, η μ ν * a μ • γ ν` permits complex polarizations.
Let `m > 0`, let real momenta satisfy `p₁ + q₁ + q₂ = p₂`, and let spinors satisfy
`slash(p₁) u₁ = m u₁` and `bar₂ slash(p₂) = m bar₂`, where `bar₂ = u₂† γ⁰`.
Both photon momenta are counted as absorbed; an emitted momentum `k` has `q = -k`.
Assume `(p₁ + q₁)² ≠ m²` and `(p₁ + q₂)² ≠ m²`, with Minkowski squares.
Set `Dⱼ = slash(p₁) + slash(qⱼ) - m I` and
`M(e₁, e₂) = slash(e₂) D₁⁻¹ slash(e₁) + slash(e₁) D₂⁻¹ slash(e₂)`.
For every complex polarization `e`, both `bar₂ M(e, q₂) u₁ = 0` and
`bar₂ M(q₁, e) u₁ = 0`. No photon mass-shell or transversality assumptions, spin sums,
spinor normalization, or nonzero-spinor assumptions are imposed.

Sources: R. P. Feynman, *Space-Time Approach to Quantum Electrodynamics*, Physical Review
76 (1949), 769–789, §4, Eq. (15), p. 776, and §8, pp. 780–781, including Eq. (34),
https://doi.org/10.1103/PhysRev.76.769;
published scan: https://authors.library.caltech.edu/records/ppc9p-p4r89.
J. C. Ward, *An Identity in Quantum Electrodynamics*, Physical Review 78 (1950), 182,
https://doi.org/10.1103/PhysRev.78.182. -/
public theorem compton_gauge_cancellation
    (γ : (Fin 1 ⊕ Fin 3) → Matrix (Fin 4) (Fin 4) ℂ)
    (hClifford : ∀ μ ν, γ μ * γ ν + γ ν * γ μ =
      (2 * (minkowskiMatrix μ ν : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ))
    (m : ℝ) (hm : 0 < m) (p₁ p₂ q₁ q₂ : (Fin 1 ⊕ Fin 3) → ℝ)
    (hMomentum : p₁ + q₁ + q₂ = p₂) (u₁ u₂ : Fin 4 → ℂ)
    (hDiracIn : comptonSlash γ (fun μ => (p₁ μ : ℂ)) *ᵥ u₁ = (m : ℂ) • u₁)
    (hDiracOut : (star u₂ ᵥ* γ (Sum.inl 0)) ᵥ*
      comptonSlash γ (fun μ => (p₂ μ : ℂ)) =
        (m : ℂ) • (star u₂ ᵥ* γ (Sum.inl 0)))
    (hOffPole₁ : dotProduct (p₁ + q₁) (minkowskiMatrix *ᵥ (p₁ + q₁)) ≠ m ^ 2)
    (hOffPole₂ : dotProduct (p₁ + q₂) (minkowskiMatrix *ᵥ (p₁ + q₂)) ≠ m ^ 2) :
    let bar₂ : Fin 4 → ℂ := star u₂ ᵥ* γ (Sum.inl 0)
    let D₁ := comptonSlash γ (fun μ => (p₁ μ : ℂ)) +
      comptonSlash γ (fun μ => (q₁ μ : ℂ)) - (m : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
    let D₂ := comptonSlash γ (fun μ => (p₁ μ : ℂ)) +
      comptonSlash γ (fun μ => (q₂ μ : ℂ)) - (m : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
    let M := fun e₁ e₂ : (Fin 1 ⊕ Fin 3) → ℂ =>
      comptonSlash γ e₂ * D₁⁻¹ * comptonSlash γ e₁ +
        comptonSlash γ e₁ * D₂⁻¹ * comptonSlash γ e₂
    ∀ e : (Fin 1 ⊕ Fin 3) → ℂ,
      dotProduct bar₂ (M e (fun μ => (q₂ μ : ℂ)) *ᵥ u₁) = 0 ∧
        dotProduct bar₂ (M (fun μ => (q₁ μ : ℂ)) e *ᵥ u₁) = 0 := by
  have _ := hm
  have hcast : ∀ μ, ((p₂ μ : ℝ) : ℂ) = (p₁ μ : ℂ) + (q₁ μ : ℂ) + (q₂ μ : ℂ) := by
    intro μ
    have hμ := congrFun hMomentum μ
    simp only [Pi.add_apply] at hμ
    rw [← hμ]
    push_cast
    ring
  have hslash2 : comptonSlash γ (fun μ => (p₂ μ : ℂ))
      = comptonSlash γ (fun μ => (p₁ μ : ℂ)) + comptonSlash γ (fun μ => (q₁ μ : ℂ))
        + comptonSlash γ (fun μ => (q₂ μ : ℂ)) := by
    have hfun : (fun μ => ((p₂ μ : ℝ) : ℂ))
        = fun μ => ((p₁ μ : ℝ) : ℂ) + ((q₁ μ : ℝ) : ℂ) + ((q₂ μ : ℝ) : ℂ) :=
      funext hcast
    rw [hfun, slash_add, slash_add]
  have hD1 : comptonSlash γ (fun μ => (p₁ μ : ℂ))
      + comptonSlash γ (fun μ => (q₁ μ : ℂ)) - (m : ℂ) • 1
      = comptonSlash γ (fun μ => ((((p₁ + q₁) μ : ℝ)) : ℂ)) - (m : ℂ) • 1 := by
    congr 1
    have hfun : (fun μ => ((((p₁ + q₁) μ : ℝ)) : ℂ))
        = fun μ => ((p₁ μ : ℝ) : ℂ) + ((q₁ μ : ℝ) : ℂ) := by
      funext μ
      rw [Pi.add_apply]
      push_cast
      ring
    rw [hfun]
    exact (slash_add γ _ _).symm
  have hD2 : comptonSlash γ (fun μ => (p₁ μ : ℂ))
      + comptonSlash γ (fun μ => (q₂ μ : ℂ)) - (m : ℂ) • 1
      = comptonSlash γ (fun μ => ((((p₁ + q₂) μ : ℝ)) : ℂ)) - (m : ℂ) • 1 := by
    congr 1
    have hfun : (fun μ => ((((p₁ + q₂) μ : ℝ)) : ℂ))
        = fun μ => ((p₁ μ : ℝ) : ℂ) + ((q₂ μ : ℝ) : ℂ) := by
      funext μ
      rw [Pi.add_apply]
      push_cast
      ring
    rw [hfun]
    exact (slash_add γ _ _).symm
  have hA : IsUnit (comptonSlash γ (fun μ => (p₁ μ : ℂ))
      + comptonSlash γ (fun μ => (q₁ μ : ℂ)) - (m : ℂ) • 1).det := by
    rw [hD1]
    exact slash_det γ hClifford (p₁ + q₁) m hOffPole₁
  have hB : IsUnit (comptonSlash γ (fun μ => (p₁ μ : ℂ))
      + comptonSlash γ (fun μ => (q₂ μ : ℂ)) - (m : ℂ) • 1).det := by
    rw [hD2]
    exact slash_det γ hClifford (p₁ + q₂) m hOffPole₂
  have hP : (comptonSlash γ (fun μ => (p₁ μ : ℂ)) - (m : ℂ) • 1) *ᵥ u₁ = 0 := by
    rw [Matrix.sub_mulVec, hDiracIn, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  have hQ : (star u₂ ᵥ* γ (Sum.inl 0)) ᵥ*
      (comptonSlash γ (fun μ => (p₂ μ : ℂ)) - (m : ℂ) • 1) = 0 := by
    rw [Matrix.vecMul_sub, hDiracOut, Matrix.vecMul_smul, Matrix.vecMul_one, sub_self]
  have hq2a : comptonSlash γ (fun μ => (q₂ μ : ℂ))
      = (comptonSlash γ (fun μ => (p₂ μ : ℂ)) - (m : ℂ) • 1)
        - (comptonSlash γ (fun μ => (p₁ μ : ℂ))
          + comptonSlash γ (fun μ => (q₁ μ : ℂ)) - (m : ℂ) • 1) := by
    rw [hslash2]
    abel
  have hq2b : comptonSlash γ (fun μ => (q₂ μ : ℂ))
      = (comptonSlash γ (fun μ => (p₁ μ : ℂ))
          + comptonSlash γ (fun μ => (q₂ μ : ℂ)) - (m : ℂ) • 1)
        - (comptonSlash γ (fun μ => (p₁ μ : ℂ)) - (m : ℂ) • 1) := by
    abel
  have hq1a : comptonSlash γ (fun μ => (q₁ μ : ℂ))
      = (comptonSlash γ (fun μ => (p₁ μ : ℂ))
          + comptonSlash γ (fun μ => (q₁ μ : ℂ)) - (m : ℂ) • 1)
        - (comptonSlash γ (fun μ => (p₁ μ : ℂ)) - (m : ℂ) • 1) := by
    abel
  have hq1b : comptonSlash γ (fun μ => (q₁ μ : ℂ))
      = (comptonSlash γ (fun μ => (p₂ μ : ℂ)) - (m : ℂ) • 1)
        - (comptonSlash γ (fun μ => (p₁ μ : ℂ))
          + comptonSlash γ (fun μ => (q₂ μ : ℂ)) - (m : ℂ) • 1) := by
    rw [hslash2]
    abel
  refine fun e => And.intro ?_ ?_
  · exact ward_cancel_first _ _ _ _ _ _ _ _ hA hB hP hQ hq2a hq2b
  · exact ward_cancel_second _ _ _ _ _ _ _ _ hA hB hP hQ hq1a hq1b

end WantedExt.Physics
