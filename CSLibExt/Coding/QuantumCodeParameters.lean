/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.QuantumCodeDistance
public import Mathlib.LinearAlgebra.Matrix.ToLin
import CSLibExt.Coding.QuantumSingleton
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Projection

/-!
# Parameters of a quantum code

`IsNKDQuantumCode` specifies the length, dimension, and exact Pauli distance of a complex
subspace in the `n`-qubit computational basis. It uses the scalar-compression criterion on the
orthogonal projector. For a `2^k`-dimensional subspace with `k ≥ 1`, such a distance exists and
is at most `n` by the quantum Singleton bound. The separate convention for `k = 0` is excluded.

## References

* John Preskill, *Lecture Notes for Physics 229: Quantum Information and Computation*,
  Chapter 7, “Quantum Error Correction” (Caltech, 1998), Section 7.3.1, equation (7.34), and
  Section 7.8.3, equation (7.103). https://www.preskill.caltech.edu/ph229/notes/chap7.pdf
* Daniel Gottesman, *Stabilizer Codes and Quantum Error Correction*, PhD thesis, California
  Institute of Technology (1997), Sections 2.3 and 3.2. https://arxiv.org/abs/quant-ph/9705052
-/

@[expose] public section

open scoped Matrix
open Cslib.CodingTheory.CSS Matrix

namespace Cslib.CodingTheory.QuantumCode

variable {n k d : ℕ}

local notation "Bits" => (Fin n → ZMod 2)
local notation "Operator" => Matrix Bits Bits ℂ

/-- **`[[n, k, d]]` quantum code.** For positive `n`, `k`, and `d`, a subspace `Q` of the complex
amplitudes on the `n`-qubit computational basis is an `[[n, k, d]]` code when it has dimension
`2^k` and its orthogonal projector (the self-adjoint idempotent with range `Q`) has Pauli distance
at least `d` but not at least `d + 1`. The least-weight characterization of John Preskill
(Chapter 7, Section 7.3.1, equation (7.34)) is proved in `isNKDQuantumCode_iff`. The separate
`k = 0` convention of Daniel Gottesman (PhD thesis, Section 3.2) is excluded. -/
def IsNKDQuantumCode (n k d : ℕ) (Q : Submodule ℂ ((Fin n → ZMod 2) → ℂ)) : Prop :=
  1 ≤ n ∧ 1 ≤ k ∧ 1 ≤ d ∧ Module.finrank ℂ Q = 2 ^ k ∧
    ∃ P : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ,
      Pᴴ = P ∧ P * P = P ∧ LinearMap.range (Matrix.toLin' P) = Q ∧
        HasDistanceAtLeast P d ∧ ¬ HasDistanceAtLeast P (d + 1)

/-- **Distance at least one.** For any idempotent matrix `P` on `n` qubits, the only Pauli
operator of weight less than one is the identity, and its compression is `P`. -/
theorem hasDistanceAtLeast_one {P : Operator} (hPP : P * P = P) : HasDistanceAtLeast P 1 := by
  intro a b hw
  have h : (fun i => (a i, b i)) = (0 : Fin n → ZMod 2 × ZMod 2) := by
    apply hammingNorm_lt_one.mp
    rwa [← pauliWeight_eq_hammingNorm]
  have ha : a = 0 := funext fun i => congrArg Prod.fst (congrFun h i)
  have hb : b = 0 := funext fun i => congrArg Prod.snd (congrFun h i)
  have hI : pauli (0 : Bits) 0 = (1 : Operator) := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    funext i
    simp [pauli_mulVec_apply, sign_zero]
  subst a b
  exact ⟨1, by rw [hI, mul_one, hPP, one_smul]⟩

-- An idempotent acts as the identity on its range.
private theorem mul_eq_right_of_range_eq {P R : Operator} (hPP : P * P = P)
    (hr : LinearMap.range (Matrix.toLin' P) = LinearMap.range (Matrix.toLin' R)) : P * R = R := by
  have hp : IsIdempotentElem (Matrix.toLin' P) := by
    change Matrix.toLin' P * Matrix.toLin' P = Matrix.toLin' P
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hPP]
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul]
  exact (LinearMap.IsIdempotentElem.comp_eq_right_iff hp _).mpr hr.symm.le

/-- **Exact distance via a Pauli witness.** For any self-adjoint idempotent `P` with range `Q`,
`Q` is an `[[n, k, d]]` code exactly when `n`, `k` and `d` are positive, `Q` has dimension `2^k`,
every Pauli operator of weight less than `d` compresses to a scalar multiple of `P`, and some
Pauli operator of weight `d` does not (John Preskill, Chapter 7, Section 7.3.1, equation (7.34)). -/
theorem isNKDQuantumCode_iff {Q : Submodule ℂ (Bits → ℂ)} {P : Operator}
    (hP : Pᴴ = P) (hPP : P * P = P) (hQ : LinearMap.range (Matrix.toLin' P) = Q) :
    IsNKDQuantumCode n k d Q ↔
      1 ≤ n ∧ 1 ≤ k ∧ 1 ≤ d ∧ Module.finrank ℂ Q = 2 ^ k ∧
        (∀ a b : Bits, pauliWeight a b < d → ∃ c : ℂ, P * pauli a b * P = c • P) ∧
        ∃ a b : Bits, pauliWeight a b = d ∧ ∀ c : ℂ, P * pauli a b * P ≠ c • P := by
  constructor
  · rintro ⟨hn, hk, hd, hdim, R, hR, hRR, hr, hlo, hhi⟩
    have heq : P = R := calc
      P = R * P := (mul_eq_right_of_range_eq hRR (hr.trans hQ.symm)).symm
      _ = (P * R)ᴴ := by rw [conjTranspose_mul, hP, hR]
      _ = R := by rw [mul_eq_right_of_range_eq hPP (hQ.trans hr.symm), hR]
    subst R
    unfold HasDistanceAtLeast at hhi
    push Not at hhi
    obtain ⟨a, b, hlt, hab⟩ := hhi
    have hge : d ≤ pauliWeight a b := Nat.le_of_not_gt fun h => by
      obtain ⟨c, hc⟩ := hlo a b h
      exact hab c hc
    exact ⟨hn, hk, hd, hdim, hlo, a, b, by omega, hab⟩
  · rintro ⟨hn, hk, hd, hdim, hlo, a, b, hw, hab⟩
    refine ⟨hn, hk, hd, hdim, P, hP, hPP, hQ, hlo, fun hhi => ?_⟩
    obtain ⟨c, hc⟩ := hhi a b (hw ▸ Nat.lt_succ_self _)
    exact hab c hc

/-- **Exact distance is at most the block length.** If `Q` is an `[[n, k, d]]` quantum code,
then `d ≤ n` by the quantum Singleton bound. -/
theorem IsNKDQuantumCode.distance_le {Q : Submodule ℂ (Bits → ℂ)}
    (h : IsNKDQuantumCode n k d Q) : d ≤ n := by
  obtain ⟨_, hk, _, hdim, P, hP, hPP, hQ, hlo, _⟩ := h
  have hs := QuantumSingletonWanted.quantum_singleton_bound P hP hPP hk (hQ ▸ hdim) hlo
  omega

-- Take the matrix of the orthogonal projection in the computational orthonormal basis.
private theorem exists_orthogonalProjector (Q : Submodule ℂ (Bits → ℂ)) :
    ∃ P : Operator, Pᴴ = P ∧ P * P = P ∧ LinearMap.range (Matrix.toLin' P) = Q := by
  classical
  let b := EuclideanSpace.basisFun Bits ℂ
  let e := b.toBasis.equivFun
  let S := Q.comap e.toLinearMap
  let f := S.starProjection.toLinearMap
  let M := LinearMap.toMatrixOrthonormal b
  refine ⟨M f, ?_, ?_, ?_⟩
  · change star (M f) = M f
    rw [← map_star, LinearMap.isSelfAdjoint_iff'.mpr S.starProjection_isSymmetric.adjoint_eq]
  · rw [← map_mul, S.isSymmetricProjection_starProjection.isIdempotentElem.eq]
  have apply_eq (v : EuclideanSpace ℂ Bits) : Matrix.toLin' (M f) (e v) = e (f v) := by
    rw [Matrix.toLin'_apply]
    exact LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis f v
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    rw [← e.apply_symm_apply w, apply_eq]
    exact S.starProjection_apply_mem (e.symm w)
  · intro hv
    refine ⟨v, ?_⟩
    have hs : e.symm v ∈ S := by
      change e (e.symm v) ∈ Q
      rwa [e.apply_symm_apply]
    simpa only [e.apply_symm_apply, show f (e.symm v) = e.symm v from
      Submodule.starProjection_eq_self_iff.mpr hs] using apply_eq (e.symm v)

/-- **Existence of an exact distance.** Any subspace `Q` on `n` qubits of dimension `2^k` with
`k ≥ 1` is an `[[n, k, d]]` quantum code for some `d ≤ n`. The identity is detectable, and the
quantum Singleton bound rules out distance at least `n + 1`. -/
theorem exists_isNKDQuantumCode (Q : Submodule ℂ (Bits → ℂ)) (hk : 1 ≤ k)
    (hdim : Module.finrank ℂ Q = 2 ^ k) : ∃ d ≤ n, IsNKDQuantumCode n k d Q := by
  classical
  obtain ⟨P, hP, hPP, hQ⟩ := exists_orthogonalProjector Q
  have hdim' : Module.finrank ℂ (LinearMap.range (Matrix.toLin' P)) = 2 ^ k := hQ ▸ hdim
  have hone := hasDistanceAtLeast_one hPP
  have hn : 1 ≤ n := by
    have hs := QuantumSingletonWanted.quantum_singleton_bound P hP hPP hk hdim' hone
    omega
  have hfail : ¬ HasDistanceAtLeast P (n + 1) := fun h => by
    have hs := QuantumSingletonWanted.quantum_singleton_bound P hP hPP hk hdim' h
    omega
  have hex : ∃ t, ¬ HasDistanceAtLeast P t := ⟨n + 1, hfail⟩
  let t := Nat.find hex
  have ht : ¬ HasDistanceAtLeast P t := Nat.find_spec hex
  have ht₁ : 1 < t := by
    by_contra! hle
    exact ht fun a b hw => hone a b (hw.trans_le hle)
  have hlo : HasDistanceAtLeast P (t - 1) := by
    by_contra h
    have hmin : t ≤ t - 1 := Nat.find_min' hex h
    omega
  have hsucc : t - 1 + 1 = t := by omega
  have hcode : IsNKDQuantumCode n k (t - 1) Q :=
    ⟨hn, hk, by omega, hdim, P, hP, hPP, hQ, hlo, hsucc.symm ▸ ht⟩
  exact ⟨t - 1, hcode.distance_le, hcode⟩

end Cslib.CodingTheory.QuantumCode
