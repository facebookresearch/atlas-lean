/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Physics.QuantumMechanics.TightBindingImpurityChain
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Physlib.Relativity.PauliMatrices.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Infinite Su–Schrieffer–Heeger chain

One complex amplitude is assigned to each site of a two-sublattice chain indexed by `ℤ`.
The two bond operators are permutations of the sites, hence bounded isometries on `ℓ²`.
There are no ends or wraparound bonds. The Bloch matrix uses the Fourier phase of the cell,
not the phase of each position inside a cell.

## References

* [Asbóth, Oroszlány and Pályi, *A short course on topological insulators*
  (§§1.1–1.2, Eqs. (1.1), (1.6), (1.14), pp. 1–4)][asboth2016topological].
-/

public section

namespace Domains.Physics.QuantumMechanics.SSHChain

open scoped lp InnerProductSpace PauliMatrix
open Matrix

/-- The one-particle Hilbert space of the infinite SSH chain. In each integer-indexed cell,
indices `0` and `1` denote sublattices A and B. This is the component form of
`ℓ²(ℤ; ℂ²)` with the Euclidean norm on each cell, not a finite chain or an open segment.

Source: [Asbóth, Oroszlány and Pályi, *A short course on topological insulators*
(§1.1, Eq. (1.3), p. 2; §1.2, p. 3)][asboth2016topological].
The integer-indexed infinite bulk is the reading here of the finite model. -/
noncomputable abbrev State := ℓ²(ℤ × Fin 2, ℂ)

private def intra : Equiv.Perm (ℤ × Fin 2) :=
  Equiv.prodCongr (Equiv.refl ℤ) (Equiv.swap (0 : Fin 2) 1)

private def interSite (p : ℤ × Fin 2) : ℤ × Fin 2 :=
  if p.2 = 0 then (p.1 - 1, 1) else (p.1 + 1, 0)

private lemma interSite_involutive : Function.Involutive interSite := by
  rintro ⟨n, i⟩
  fin_cases i <;> simp [interSite]

private def inter : Equiv.Perm (ℤ × Fin 2) :=
  ⟨interSite, interSite, interSite_involutive, interSite_involutive⟩

private noncomputable def permuteLinear (e : Equiv.Perm (ℤ × Fin 2)) : State →ₗ[ℂ] State where
  toFun x := ⟨fun i => x (e i), memℓp_gen ((Equiv.summable_iff e).mpr
    (x.property.summable (by norm_num)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma norm_permuteLinear (e : Equiv.Perm (ℤ × Fin 2)) (x : State) :
    ‖permuteLinear e x‖ = ‖x‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
  change (∑' i, ‖x (e i)‖ ^ (2 : ENNReal).toReal) ^ (1 / (2 : ENNReal).toReal) = _
  rw [e.tsum_eq (fun i => ‖x i‖ ^ (2 : ENNReal).toReal)]

private noncomputable def permute (e : Equiv.Perm (ℤ × Fin 2)) : State →L[ℂ] State :=
  (permuteLinear e).mkContinuous 1 (fun x => by rw [one_mul, norm_permuteLinear])

private lemma norm_permute_le (e : Equiv.Perm (ℤ × Fin 2)) : ‖permute e‖ ≤ 1 :=
  (permuteLinear e).mkContinuous_norm_le zero_le_one (fun x => by
    rw [one_mul, norm_permuteLinear])

private lemma adjoint_permute (e : Equiv.Perm (ℤ × Fin 2)) (h : Function.Involutive e) :
    ContinuousLinearMap.adjoint (permute e) = permute e := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  change (∑' i, ⟪x (e i), y i⟫_ℂ) = ∑' i, ⟪x i, y (e i)⟫_ℂ
  calc
    (∑' i, ⟪x (e i), y i⟫_ℂ) = ∑' i, ⟪x (e (e i)), y (e i)⟫_ℂ :=
      (e.tsum_eq (fun i => ⟪x (e i), y i⟫_ℂ)).symm
    _ = _ := by
      congr 1
      funext i
      rw [h i]

/-- The SSH Hamiltonian on the infinite integer-indexed chain, with uniform on-site energy `ε₀`,
intracell hopping `-t₁`, and intercell hopping `-t₂` from B in cell `n` to A in cell `n+1` and
its reverse. The parameters are real, including zero and negative hoppings. This is a bounded
linear operator; the lattice spacing enters the Bloch transform, not its real-space entries.

Source: [Asbóth, Oroszlány and Pályi, *A short course on topological insulators*
(§1.1, Eq. (1.1), pp. 1–2; §1.2, Eq. (1.6), p. 3)][asboth2016topological].
The infinite lattice, hopping sign and uniform energy shift are the reading here. -/
noncomputable def hamiltonian (ε₀ t₁ t₂ : ℝ) : State →L[ℂ] State :=
  (ε₀ : ℂ) • ContinuousLinearMap.id ℂ State -
    (t₁ : ℂ) • permute intra - (t₂ : ℂ) • permute inter

/- The two sublattices see opposite cell shifts. -/
lemma hamiltonian_apply_A (ε₀ t₁ t₂ : ℝ) (ψ : State) (n : ℤ) :
    hamiltonian ε₀ t₁ t₂ ψ (n, 0) =
      (ε₀ : ℂ) * ψ (n, 0) - (t₁ : ℂ) * ψ (n, 1) - (t₂ : ℂ) * ψ (n - 1, 1) := by
  change (ε₀ : ℂ) * ψ (n, 0) - (t₁ : ℂ) * ψ (intra (n, 0)) -
    (t₂ : ℂ) * ψ (interSite (n, 0)) = _
  simp [intra, interSite, Equiv.swap_apply_left]

lemma hamiltonian_apply_B (ε₀ t₁ t₂ : ℝ) (ψ : State) (n : ℤ) :
    hamiltonian ε₀ t₁ t₂ ψ (n, 1) =
      (ε₀ : ℂ) * ψ (n, 1) - (t₁ : ℂ) * ψ (n, 0) - (t₂ : ℂ) * ψ (n + 1, 0) := by
  change (ε₀ : ℂ) * ψ (n, 1) - (t₁ : ℂ) * ψ (intra (n, 1)) -
    (t₂ : ℂ) * ψ (interSite (n, 1)) = _
  simp [intra, interSite, Equiv.swap_apply_right]

lemma isSelfAdjoint_hamiltonian (ε₀ t₁ t₂ : ℝ) : IsSelfAdjoint (hamiltonian ε₀ t₁ t₂) := by
  have h₁ : Function.Involutive intra := by
    rintro ⟨n, i⟩
    fin_cases i <;> simp [intra, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have h₂ : Function.Involutive inter := interSite_involutive
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, hamiltonian,
    map_sub, map_sub, map_smulₛₗ, map_smulₛₗ, map_smulₛₗ,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
    ContinuousLinearMap.adjoint_id, adjoint_permute intra h₁, adjoint_permute inter h₂]

lemma norm_hamiltonian_sub_onsite_le (ε₀ t₁ t₂ : ℝ) :
    ‖hamiltonian ε₀ t₁ t₂ - (ε₀ : ℂ) • ContinuousLinearMap.id ℂ State‖ ≤ |t₁| + |t₂| := by
  have h : hamiltonian ε₀ t₁ t₂ - (ε₀ : ℂ) • ContinuousLinearMap.id ℂ State =
      -((t₁ : ℂ) • permute intra) - (t₂ : ℂ) • permute inter := by
    rw [hamiltonian]
    abel
  rw [h]
  calc
    _ ≤ ‖-((t₁ : ℂ) • permute intra)‖ + ‖(t₂ : ℂ) • permute inter‖ := norm_sub_le _ _
    _ = |t₁| * ‖permute intra‖ + |t₂| * ‖permute inter‖ := by
      simp only [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |t₁| * 1 + |t₂| * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_permute_le intra) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_permute_le inter) (abs_nonneg _))
    _ = _ := by simp

/- Interleave the two sublattices to recover the existing uniform nearest-neighbour chain. -/
lemma hamiltonian_uniform (ε₀ t : ℝ) (ψ : State) (φ : ℤ → ℂ)
    (hφ : ∀ n : ℤ, φ (2 * n) = ψ (n, 0) ∧ φ (2 * n + 1) = ψ (n, 1)) (n : ℤ) :
    let U := TightBindingImpurityChain.tightBindingHamiltonian ε₀ t 0 φ
    hamiltonian ε₀ t t ψ (n, 0) = U (2 * n) ∧
      hamiltonian ε₀ t t ψ (n, 1) = U (2 * n + 1) := by
  have hprev : φ (2 * n - 1) = ψ (n - 1, 1) := by
    rw [show 2 * n - 1 = 2 * (n - 1) + 1 by ring, (hφ (n - 1)).2]
  have hnext : φ (2 * n + 1 + 1) = ψ (n + 1, 0) := by
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, (hφ (n + 1)).1]
  simp only [TightBindingImpurityChain.tightBindingHamiltonian, LinearMap.coe_mk, AddHom.coe_mk,
    Complex.ofReal_zero, zero_mul, add_zero]
  constructor
  · rw [hamiltonian_apply_A, (hφ n).1, (hφ n).2, hprev]
    ring
  · rw [hamiltonian_apply_B, (hφ n).2, hnext, show 2 * n + 1 - 1 = 2 * n by ring, (hφ n).1]
    ring

/-- The Bloch matrix for the page's sign convention. The wave number `k` is physical, so the
phase is `k * (2 * a)` with underlying site spacing `a` and cell spacing `2a`. An upper-right
term represents the amplitude on B in the preceding cell, hence the negative phase.

Source: [Asbóth, Oroszlány and Pályi, *A short course on topological insulators*
(§1.2, Eqs. (1.8), (1.14), pp. 3–4)][asboth2016topological].
The reading here uses the negative hoppings and a uniform energy shift. -/
@[expose] noncomputable def blochMatrix (a ε₀ t₁ t₂ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let z := Complex.exp ((k * (2 * a) : ℝ) * Complex.I)
  !![(ε₀ : ℂ), -((t₁ : ℂ) + (t₂ : ℂ) * star z);
     -((t₁ : ℂ) + (t₂ : ℂ) * z), (ε₀ : ℂ)]

/- The Pauli coefficients use the negative-hopping convention, including the sign of σ₂. -/
lemma blochMatrix_eq_pauli (a ε₀ t₁ t₂ k : ℝ) :
    blochMatrix a ε₀ t₁ t₂ k =
      (ε₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((-(t₁ + t₂ * Real.cos (k * (2 * a))) : ℝ) : ℂ) • σ1 +
        ((-t₂ * Real.sin (k * (2 * a)) : ℝ) : ℂ) • σ2 := by
  let θ := k * (2 * a)
  have hz : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochMatrix, ← show θ = k * (2 * a) from rfl, hz, PauliMatrix.pauliMatrix,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    ring

lemma isHermitian_blochMatrix (a ε₀ t₁ t₂ k : ℝ) : (blochMatrix a ε₀ t₁ t₂ k).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochMatrix, Matrix.conjTranspose_apply]

/- Chiral symmetry is about the on-site energy, not about zero energy before the shift. -/
lemma blochMatrix_chiral (a ε₀ t₁ t₂ k : ℝ) :
    let H₀ := blochMatrix a ε₀ t₁ t₂ k - (ε₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    σ3 * H₀ * σ3 = -H₀ := by
  dsimp only
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [blochMatrix, PauliMatrix.pauliMatrix, Matrix.sub_apply, Matrix.smul_apply]

end Domains.Physics.QuantumMechanics.SSHChain
