/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Quantum.VariationalQuantumEigensolverDefs
public import Mathlib.Data.List.MinMax

import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Variational quantum eigensolver

`Quantum.VariationalQuantumEigensolver.variationalQuantumEigensolver` establishes exact-energy
identities, finite sampling and selection, invariant-sector bounds, and the distinction between
exact and sampled minima.

## Main results

- `Quantum.VariationalQuantumEigensolver.variationalQuantumEigensolver`.

## References

- A. Peruzzo et al., *A variational eigenvalue solver on a photonic quantum processor*,
  Nature Communications 5 (2014), 4213, main text and Fig. 1,
  https://doi.org/10.1038/ncomms5213.
- Y. Cao et al., *Quantum Chemistry in the Age of Quantum Computing*, Chemical Reviews 119
  (2019), 10856–10915, Section 5.1, steps 1–4 (arXiv:1812.09976v2),
  https://doi.org/10.1021/acs.chemrev.8b00803.
-/

@[expose] public section

namespace Quantum.VariationalQuantumEigensolver

open Matrix Quantum.FiniteState

private lemma prepared_normalized {q m L : ℕ} (M : Model q m L)
    (θ : Fin m → ℝ) : IsNormalized (prepared M θ) := by
  have h : inner ℂ (prepared M θ) (prepared M θ) = inner ℂ M.reference M.reference := by
    rw [prepared, inner_mulVec_left, WithLp.ofLp_toLp, mulVec_mulVec,
      ← star_eq_conjTranspose, Unitary.coe_star_mul_self, one_mulVec, WithLp.toLp_ofLp]
  have hnorm := congrArg RCLike.re h
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hnorm
  rw [M.normalized] at hnorm
  change ‖prepared M θ‖ = 1
  nlinarith [norm_nonneg (prepared M θ)]

private lemma energy_expansion {q m L : ℕ} (M : Model q m L) (θ : Fin m → ℝ) :
    energy M θ = ∑ l, M.weights l * expectationValue (M.pauli l) (prepared M θ) := by
  classical
  simp only [energy, expectationValue, M.expansion, sum_mulVec, smul_mulVec,
    WithLp.toLp_sum, WithLp.toLp_smul, inner_sum, inner_smul_right,
    ← RCLike.re_eq_complex_re, map_sum, RCLike.mul_re,
    ← RCLike.ofReal_eq_complex_ofReal, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]

private lemma experiment_length {q m L : ℕ} (M : Model q m L) (shots : Fin L → ℕ)
    (θ₀ : Fin m → ℝ) (update : List ((Fin m → ℝ) × ℝ) → (Fin m → ℝ))
    (xs : List (Samples q L shots)) : (experiment M shots θ₀ update xs).1.length = xs.length := by
  have h (acc : List ((Fin m → ℝ) × ℝ) × ℝ) :
      (xs.foldl (fun acc x =>
        let θ := if acc.1.isEmpty then θ₀ else update acc.1
        (acc.1 ++ [(θ, sampledEnergy M shots x)], acc.2 * batchMass M shots θ x))
        acc).1.length = acc.1.length + xs.length := by
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons, ih]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  simpa [experiment] using h ([], 1)

private lemma sector_least {q m L : ℕ} (M : Model q m L)
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin (2 ^ q))))
    (hne : ∃ ψ ∈ S, IsNormalized ψ) :
    IsLeast (sectorEnergies M S) (sInf (sectorEnergies M S)) := by
  have hc : Continuous (expectationValue M.hamiltonian) := by
    exact Complex.continuous_re.comp
      (continuous_id.inner (Matrix.toEuclideanLin M.hamiltonian).continuous_of_finiteDimensional)
  have hs : IsCompact {ψ : EuclideanSpace ℂ (Fin (2 ^ q)) | ψ ∈ S ∧ IsNormalized ψ} := by
    convert (isCompact_sphere (0 : EuclideanSpace ℂ (Fin (2 ^ q))) 1).inter_left
      S.isClosed_of_finiteDimensional using 1
    ext ψ
    simp [IsNormalized]
  exact (hs.image hc).isLeast_sInf (by
    obtain ⟨ψ, hψ, hn⟩ := hne
    exact ⟨expectationValue M.hamiltonian ψ, ⟨ψ, ⟨hψ, hn⟩, rfl⟩⟩)

private lemma restricted_expectation {q m L k : ℕ} (M : Model q m L)
    (B : Matrix (Fin k) (Fin k) ℂ)
    (j : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ q)))
    (hj : ∀ φ, WithLp.toLp 2 (M.hamiltonian *ᵥ (j φ).ofLp) =
      j (WithLp.toLp 2 (B *ᵥ φ.ofLp))) (φ : EuclideanSpace ℂ (Fin k)) :
    expectationValue M.hamiltonian (j φ) = expectationValue B φ := by
  rw [expectationValue, hj, j.inner_map_map]
  rfl


private def coordinates : (Fin 1 → ZMod 2) ≃ Fin (2 ^ 1) :=
  (Equiv.funUnique (Fin 1) (ZMod 2)).trans (ZMod.finEquiv 2).toEquiv.symm

private lemma coordinates_symm (i : Fin 2) :
    coordinates.symm i = fun _ => (ZMod.finEquiv 2) i := by
  change (Equiv.funUnique (Fin 1) (ZMod 2)).symm ((ZMod.finEquiv 2) i) = _
  rw [Equiv.funUnique_symm_apply]
  rfl

private def px : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def pz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

private lemma px_hermitian : px.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [px, conjTranspose_apply]

private lemma pz_hermitian : pz.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pz, conjTranspose_apply]

private lemma px_string : px = Matrix.reindex coordinates coordinates
    (MathlibExt.Quantum.PauliExpansion.hermPauli (fun _ => 1) (fun _ => 0)) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, coordinates_symm, coordinates_symm]
  fin_cases i <;> fin_cases j <;>
    norm_num [px, MathlibExt.Quantum.PauliExpansion.hermPauli,
      MathlibExt.Quantum.PauliXZ.pauliXZ_apply, dotProduct, Fin.sum_univ_succ,
      Pi.add_def, funext_iff]
  all_goals decide

private lemma pz_string : pz = Matrix.reindex coordinates coordinates
    (MathlibExt.Quantum.PauliExpansion.hermPauli (fun _ => 0) (fun _ => 1)) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, coordinates_symm, coordinates_symm]
  fin_cases i <;> fin_cases j <;>
    norm_num [pz, MathlibExt.Quantum.PauliExpansion.hermPauli,
      MathlibExt.Quantum.PauliXZ.pauliXZ_apply, dotProduct, Fin.sum_univ_succ,
      Pi.add_def, funext_iff]
  norm_num [ZMod.val]
  change (-1 : ℂ) = (-1 : ℂ) ^ 1
  rw [pow_one]

private lemma qubit_hermitian (a b : ℝ) : ((a : ℂ) • px + (b : ℂ) • pz).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply, px, pz]

private lemma term_hermitian (l : Fin 2) : (![px, pz] l).IsHermitian := by
  fin_cases l
  · exact px_hermitian
  · exact pz_hermitian

private noncomputable def qubitModel (a b : ℝ) : Model 1 1 2 where
  coordinates := coordinates
  pauli := ![px, pz]
  pauliStrings := by
    intro l
    fin_cases l
    · exact ⟨(fun _ => 1), (fun _ => 0), px_string⟩
    · exact ⟨(fun _ => 0), (fun _ => 1), pz_string⟩
  weights := ![a, b]
  hamiltonian := (a : ℂ) • px + (b : ℂ) • pz
  expansion := by simp [Fin.sum_univ_two]
  hermitian := qubit_hermitian a b
  reference := EuclideanSpace.single 1 1
  normalized := by simp [IsNormalized]
  circuit := fun _ => 1
  basis := fun l => (term_hermitian l).eigenvectorBasis
  outcomes := fun l => (term_hermitian l).eigenvalues
  eigenbasis := by
    intro l i
    have h : (![px, pz] l).IsHermitian := by
      fin_cases l
      · exact px_hermitian
      · exact pz_hermitian
    exact congrArg (WithLp.toLp 2) (h.mulVec_eigenvectorBasis i)

private lemma x_negative : ∃ i, px_hermitian.eigenvalues i = -1 := by
  have hv : Module.End.HasEigenvector (Matrix.toEuclideanLin px) (-1 : ℂ)
      (WithLp.toLp 2 ![1, -1]) := by
    constructor
    · rw [Module.End.mem_eigenspace_iff]
      ext i
      fin_cases i <;> norm_num [Matrix.toLpLin_apply, px, mulVec, dotProduct, Fin.sum_univ_two]
    · intro hz
      have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) hz
      norm_num at this
  have hs := (Module.End.hasEigenvalue_of_hasEigenvector hv).mem_spectrum
  rw [Matrix.spectrum_toLpLin 2, px_hermitian.spectrum_eq_image_range] at hs
  obtain ⟨r, ⟨i, rfl⟩, hi⟩ := hs
  refine ⟨i, ?_⟩
  have := congrArg RCLike.re hi
  simpa only [RCLike.ofReal_re, map_neg, RCLike.one_re] using this

private lemma x_component_nonzero (i : Fin 2) :
    (px_hermitian.eigenvectorBasis i).ofLp 1 ≠ 0 := by
  let v : Fin 2 → ℂ := (px_hermitian.eigenvectorBasis i).ofLp
  change v 1 ≠ 0
  intro h1
  have h : v 0 = (px_hermitian.eigenvalues i : ℂ) * v 1 := by
    simpa [px, mulVec, dotProduct, Fin.sum_univ_two, v] using
      congrArg (fun w : Fin 2 → ℂ => w 1) (px_hermitian.mulVec_eigenvectorBasis i)
  have h0 : v 0 = 0 := by rw [h, h1, mul_zero]
  have hz : px_hermitian.eigenvectorBasis i = 0 := by
    apply PiLp.ext
    intro j
    change v j = 0
    fin_cases j <;> assumption
  exact px_hermitian.eigenvectorBasis.orthonormal.ne_zero i hz

private lemma eigenvalue_square {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℂ)
    (hH : H.IsHermitian) (c : ℝ) (hs : H * H = (c : ℂ) • 1) (i : Fin n) :
    hH.eigenvalues i ^ 2 = c := by
  let v : Fin n → ℂ := (hH.eigenvectorBasis i).ofLp
  have hv : H *ᵥ v = (hH.eigenvalues i : ℂ) • v := hH.mulVec_eigenvectorBasis i
  have h : (c : ℂ) • v = ((hH.eigenvalues i : ℂ) ^ 2) • v := by
    calc
      (c : ℂ) • v = (H * H) *ᵥ v := by rw [hs, smul_mulVec, one_mulVec]
      _ = H *ᵥ (H *ᵥ v) := (mulVec_mulVec v H H).symm
      _ = ((hH.eigenvalues i : ℂ) ^ 2) • v := by
        rw [hv, mulVec_smul, hv, smul_smul, pow_two]
  have hn : v ≠ 0 := by
    intro hz
    apply hH.eigenvectorBasis.orthonormal.ne_zero i
    exact PiLp.ext (fun j => congrFun hz j)
  have he := smul_left_injective ℂ hn h
  have hr := congrArg RCLike.re he
  simpa only [← RCLike.ofReal_eq_complex_ofReal, ← RCLike.ofReal_pow,
    RCLike.ofReal_re] using hr.symm

private lemma sum_ground_strict :
    -2 < Finset.univ.inf' Finset.univ_nonempty (qubitModel 1 1).hermitian.eigenvalues := by
  have hs : ((qubitModel 1 1).hamiltonian * (qubitModel 1 1).hamiltonian) = (2 : ℂ) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [qubitModel, px, pz, mul_apply, Fin.sum_univ_two]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (qubitModel 1 1).hermitian.eigenvalues
  rw [hi]
  have h := eigenvalue_square (qubitModel 1 1).hamiltonian (qubitModel 1 1).hermitian 2 hs i
  nlinarith

private lemma z_negative : ∃ i, pz_hermitian.eigenvalues i = -1 := by
  have hv : Module.End.HasEigenvector (Matrix.toEuclideanLin pz) (-1 : ℂ)
      (EuclideanSpace.single 1 1) := by
    constructor
    · rw [Module.End.mem_eigenspace_iff]
      ext i
      fin_cases i <;> norm_num [Matrix.toLpLin_apply, pz, mulVec, dotProduct, Fin.sum_univ_two]
    · simp
  have hs := (Module.End.hasEigenvalue_of_hasEigenvector hv).mem_spectrum
  rw [Matrix.spectrum_toLpLin 2, pz_hermitian.spectrum_eq_image_range] at hs
  obtain ⟨r, ⟨i, rfl⟩, hi⟩ := hs
  refine ⟨i, ?_⟩
  have := congrArg RCLike.re hi
  simpa only [RCLike.ofReal_re, map_neg, RCLike.one_re] using this

private lemma z_component_nonzero (i : Fin 2) (hi : pz_hermitian.eigenvalues i = -1) :
    (pz_hermitian.eigenvectorBasis i).ofLp 1 ≠ 0 := by
  let v : Fin 2 → ℂ := (pz_hermitian.eigenvectorBasis i).ofLp
  change v 1 ≠ 0
  intro h1
  have h : v 0 = (pz_hermitian.eigenvalues i : ℂ) * v 0 := by
    simpa [pz, mulVec, dotProduct, Fin.sum_univ_two, v] using
      congrArg (fun w : Fin 2 → ℂ => w 0) (pz_hermitian.mulVec_eigenvectorBasis i)
  rw [hi] at h
  have h0 : v 0 = 0 := by
    have hr := congrArg Complex.re h
    have him := congrArg Complex.im h
    apply Complex.ext
    · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, Complex.neg_re,
        Complex.zero_re] at hr ⊢
      linarith
    · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, Complex.neg_im,
        Complex.zero_im] at him ⊢
      linarith
  have hz : pz_hermitian.eigenvectorBasis i = 0 := by
    apply PiLp.ext
    intro j
    change v j = 0
    fin_cases j <;> assumption
  exact pz_hermitian.eigenvectorBasis.orthonormal.ne_zero i hz

private lemma x_probability (i : Fin 2) :
    0 < bornProb px_hermitian.eigenvectorBasis (EuclideanSpace.single 1 1) i := by
  simpa [bornProb, EuclideanSpace.inner_single_right] using
    sq_pos_of_pos (norm_pos_iff.mpr (x_component_nonzero i))

private lemma z_probability (i : Fin 2) (hi : pz_hermitian.eigenvalues i = -1) :
    0 < bornProb pz_hermitian.eigenvectorBasis (EuclideanSpace.single 1 1) i := by
  simpa [bornProb, EuclideanSpace.inner_single_right] using
    sq_pos_of_pos (norm_pos_iff.mpr (z_component_nonzero i hi))

private lemma sampling_witness :
    ∃ (q m L : ℕ) (M : Model q m L) (shots : Fin L → ℕ),
      (∀ l, 0 < shots l) ∧
      ∃ (θ₀ : Fin m → ℝ) (update : List ((Fin m → ℝ) × ℝ) → (Fin m → ℝ))
          (steps : ℕ) (x : Fin steps → Samples q L shots),
        0 < steps ∧ 0 < (experiment M shots θ₀ update (List.ofFn x)).2 ∧
        ∃ r, List.argmin Prod.snd (experiment M shots θ₀ update (List.ofFn x)).1 = some r ∧
          r.2 < Finset.univ.inf' Finset.univ_nonempty M.hermitian.eigenvalues := by
  classical
  obtain ⟨i, hi⟩ := x_negative
  obtain ⟨j, hj⟩ := z_negative
  let shots : Fin 2 → ℕ := fun _ => 1
  let x : Samples 1 2 shots := fun l _ => if l = 0 then i else j
  let θ : Fin 1 → ℝ := fun _ => 0
  have he : sampledEnergy (qubitModel 1 1) shots x = -2 := by
    norm_num [sampledEnergy, pauliEstimate, qubitModel, shots, x, Fin.sum_univ_two,
      Fin.sum_univ_one, term_hermitian, hi, hj]
  have hstate : prepared (qubitModel 1 1) θ = EuclideanSpace.single 1 1 := by
    simp only [prepared, qubitModel, Matrix.UnitaryGroup.one_val, one_mulVec, WithLp.toLp_ofLp]
  have hx : 0 < batchMass (qubitModel 1 1) shots θ x := by
    simp only [batchMass, Fin.prod_univ_two, shots, Fin.prod_univ_one, hstate]
    change 0 < bornProb px_hermitian.eigenvectorBasis (EuclideanSpace.single 1 1) i *
      bornProb pz_hermitian.eigenvectorBasis (EuclideanSpace.single 1 1) j
    exact mul_pos (x_probability i) (z_probability j hj)
  have ht : experiment (qubitModel 1 1) shots θ (fun _ => θ) [x] =
      ([(θ, -2)], batchMass (qubitModel 1 1) shots θ x) := by
    simp [experiment, he]
  refine ⟨1, 1, 2, qubitModel 1 1, shots, by simp [shots], θ, fun _ => θ, 1,
    fun _ => x, by decide, ?_, ?_⟩
  · simpa only [List.ofFn_const, List.replicate_one, ht] using hx
  · refine ⟨(θ, -2), ?_, sum_ground_strict⟩
    simp only [List.ofFn_const, List.replicate_one, ht, List.argmin_singleton]

private def number : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

private lemma z_ground :
    Finset.univ.inf' Finset.univ_nonempty (qubitModel 0 1).hermitian.eigenvalues = -1 := by
  have hs : ((qubitModel 0 1).hamiltonian * (qubitModel 0 1).hamiltonian) = (1 : ℂ) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [qubitModel, px, pz, mul_apply, Fin.sum_univ_two]
  apply le_antisymm
  · have h := inf'_eigenvalues_le_expectationValue (qubitModel 0 1).hermitian
      (ψ := EuclideanSpace.single 1 1) (by simp [IsNormalized])
    simpa [qubitModel, expectationValue, EuclideanSpace.inner_eq_star_dotProduct,
      pz, mulVec, dotProduct, Fin.sum_univ_two] using h
  · rw [Finset.le_inf'_iff]
    intro i _
    have h := eigenvalue_square (qubitModel 0 1).hamiltonian (qubitModel 0 1).hermitian 1 hs i
    nlinarith

private lemma z_expectation (i : Fin 2) :
    expectationValue (qubitModel 0 1).hamiltonian (EuclideanSpace.single i 1) =
      if i = 0 then 1 else -1 := by
  have hH : (qubitModel 0 1).hamiltonian = pz := by norm_num [qubitModel]
  rw [hH]
  fin_cases i <;> norm_num [expectationValue, EuclideanSpace.inner_single_left,
    pz, mulVec, dotProduct, Fin.sum_univ_two]

private lemma sector_singleton : sectorEnergies (qubitModel 0 1)
    (Module.End.eigenspace (Matrix.toEuclideanLin number) (0 : ℂ)) = {1} := by
  ext e
  constructor
  · rintro ⟨ψ, ⟨hψ, hn⟩, rfl⟩
    rw [Module.End.mem_eigenspace_iff] at hψ
    have h1 : ψ.ofLp 1 = 0 := by
      simpa [number, Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two] using
        congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v.ofLp 1) hψ
    have he : pz *ᵥ ψ.ofLp = ψ.ofLp := by
      funext i
      fin_cases i <;> norm_num [pz, mulVec, dotProduct, Fin.sum_univ_two, h1] <;>
        first | rfl | exact h1.symm
    have hH : (qubitModel 0 1).hamiltonian = pz := by norm_num [qubitModel]
    change expectationValue (qubitModel 0 1).hamiltonian ψ = 1
    rw [hH, expectationValue, he, WithLp.toLp_ofLp]
    have hi : inner ℂ ψ ψ = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hn]
      simp only [RCLike.ofReal_one, one_pow]
    rw [hi]
    rfl
  · rintro rfl
    refine ⟨EuclideanSpace.single 0 1, ⟨?_, by simp [IsNormalized]⟩, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      ext i
      fin_cases i <;> norm_num [number, Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]
    · simpa using z_expectation 0

private lemma sector_witness :
    ∃ (q m L : ℕ) (M : Model q m L)
        (number : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ) (N : ℕ),
      number.IsHermitian ∧ Commute M.hamiltonian number ∧
      let S := Module.End.eigenspace (Matrix.toEuclideanLin number) (N : ℂ)
      (∃ ψ ∈ S, IsNormalized ψ) ∧
      ∃ ψ, ψ ∉ S ∧ IsNormalized ψ ∧
        expectationValue M.hamiltonian ψ =
          Finset.univ.inf' Finset.univ_nonempty M.hermitian.eigenvalues ∧
        expectationValue M.hamiltonian ψ < sInf (sectorEnergies M S) := by
  refine ⟨1, 1, 2, qubitModel 0 1, number, 0, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [number, conjTranspose_apply]
  · change (qubitModel 0 1).hamiltonian * number = number * (qubitModel 0 1).hamiltonian
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [qubitModel, number, pz, mul_apply, Fin.sum_univ_two]
  · refine ⟨EuclideanSpace.single 0 1, ?_, by simp [IsNormalized]⟩
    rw [Module.End.mem_eigenspace_iff]
    ext i
    fin_cases i <;> norm_num [number, Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨EuclideanSpace.single 1 1, ?_, by simp [IsNormalized], ?_, ?_⟩
    · intro hm
      rw [Module.End.mem_eigenspace_iff] at hm
      have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) hm
      norm_num [number, Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two] at h
    · rw [z_ground]
      simpa using z_expectation 1
    · simp only [Nat.cast_zero]
      rw [sector_singleton, csInf_singleton]
      rw [z_expectation]
      norm_num


/-- **Variational quantum eigensolver.** For a real-weighted Pauli Hamiltonian, VQE prepares
parametrized circuit states, measures each term in an eigenbasis on independent copies, combines
the sample means and updates the parameters with a classical optimizer. After any positive
finite number of batches it returns the best sampled estimate and its parameters. The exact
energy equals the conjugated expectation and the weighted sum of Pauli expectations, and is
bounded below by the full Hamiltonian's smallest eigenvalue. Selecting the best observation does
not give an upper bound, as witnessed by a positive-probability experiment below the smallest
eigenvalue.

For any invariant sector containing a unit vector, its minimum energy bounds the energy of every
prepared state when all prepared states lie in the sector. An electron-number reference and an
ansatz commuting with the number observable suffice. Expressing the restricted Hamiltonian in
orthonormal sector coordinates gives that same minimum. Without sector confinement the full-matrix
bound applies, and its minimum can occur outside the chosen sector.

Positive shot counts and a positive stopping count express actual finite sampling and a nonempty set
of observations, not optimizer convergence. `circuit` is the unitary denotation of the parametrized
circuit; no specific gate set or optimization routine is prescribed. Hermiticity is a certificate
for the real-weighted Pauli expansion. Returning the first minimum of the history on ties is a
convention of this model.

Sources: A. Peruzzo et al., *A variational eigenvalue solver on a photonic quantum processor*,
Nature Communications 5 (2014), 4213, main text and Fig. 1, https://doi.org/10.1038/ncomms5213;
Y. Cao et al., *Quantum Chemistry in the Age of Quantum Computing*, Chemical Reviews 119 (2019),
10856–10915, Section 5.1, steps 1–4 (arXiv:1812.09976v2),
https://doi.org/10.1021/acs.chemrev.8b00803. -/
public theorem variationalQuantumEigensolver {q m L : ℕ} (M : Model q m L)
    (shots : Fin L → ℕ) (hshots : ∀ l, 0 < shots l) (θ₀ : Fin m → ℝ)
    (update : List ((Fin m → ℝ) × ℝ) → (Fin m → ℝ)) (steps : ℕ) (hsteps : 0 < steps) :
    (∀ θ,
      IsNormalized (prepared M θ) ∧
      inner ℂ M.reference
          (WithLp.toLp 2 (((M.circuit θ : Matrix _ _ ℂ)ᴴ * M.hamiltonian *
            (M.circuit θ : Matrix _ _ ℂ)) *ᵥ M.reference.ofLp)) = (energy M θ : ℂ) ∧
      energy M θ = ∑ l, M.weights l * expectationValue (M.pauli l) (prepared M θ) ∧
      Finset.univ.inf' Finset.univ_nonempty M.hermitian.eigenvalues ≤ energy M θ) ∧
    (∀ x : Fin steps → Samples q L shots,
        let trial := experiment M shots θ₀ update (List.ofFn x)
        trial.1.length = steps ∧
        ∃ r, List.argmin Prod.snd trial.1 = some r ∧ r ∈ trial.1 ∧ ∀ s ∈ trial.1, r.2 ≤ s.2) ∧
    (∀ S : Submodule ℂ (EuclideanSpace ℂ (Fin (2 ^ q))),
      (∀ ψ ∈ S, WithLp.toLp 2 (M.hamiltonian *ᵥ ψ.ofLp) ∈ S) →
      (∃ ψ ∈ S, IsNormalized ψ) →
      IsLeast (sectorEnergies M S) (sInf (sectorEnergies M S)) ∧
      ((∀ θ, prepared M θ ∈ S) → ∀ θ, sInf (sectorEnergies M S) ≤ energy M θ) ∧
      (∀ (number : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ) (N : ℕ),
        S = Module.End.eigenspace (Matrix.toEuclideanLin number) (N : ℂ) →
        M.reference ∈ S →
        (∀ θ, Commute (M.circuit θ : Matrix _ _ ℂ) number) →
        ∀ θ, prepared M θ ∈ S) ∧
      (∀ (k : ℕ) [NeZero k] (B : Matrix (Fin k) (Fin k) ℂ) (hB : B.IsHermitian)
          (j : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ q))),
        LinearMap.range j.toLinearMap = S →
        (∀ φ, WithLp.toLp 2 (M.hamiltonian *ᵥ (j φ).ofLp) =
          j (WithLp.toLp 2 (B *ᵥ φ.ofLp))) →
        Finset.univ.inf' Finset.univ_nonempty hB.eigenvalues = sInf (sectorEnergies M S) ∧
        ∀ φ, IsNormalized φ → sInf (sectorEnergies M S) ≤ expectationValue B φ)) ∧
    (∃ (q' m' L' : ℕ) (M' : Model q' m' L') (shots' : Fin L' → ℕ),
      (∀ l, 0 < shots' l) ∧
      ∃ (θ₀' : Fin m' → ℝ) (update' : List ((Fin m' → ℝ) × ℝ) → (Fin m' → ℝ))
          (steps' : ℕ) (x : Fin steps' → Samples q' L' shots'),
        0 < steps' ∧ 0 < (experiment M' shots' θ₀' update' (List.ofFn x)).2 ∧
        ∃ r, List.argmin Prod.snd (experiment M' shots' θ₀' update' (List.ofFn x)).1 = some r ∧
          r.2 < Finset.univ.inf' Finset.univ_nonempty M'.hermitian.eigenvalues) ∧
    (∃ (q' m' L' : ℕ) (M' : Model q' m' L')
        (number : Matrix (Fin (2 ^ q')) (Fin (2 ^ q')) ℂ) (N : ℕ),
      number.IsHermitian ∧ Commute M'.hamiltonian number ∧
      let S := Module.End.eigenspace (Matrix.toEuclideanLin number) (N : ℂ)
      (∃ ψ ∈ S, IsNormalized ψ) ∧
      ∃ ψ, ψ ∉ S ∧ IsNormalized ψ ∧
        expectationValue M'.hamiltonian ψ =
          Finset.univ.inf' Finset.univ_nonempty M'.hermitian.eigenvalues ∧
        expectationValue M'.hamiltonian ψ < sInf (sectorEnergies M' S))
    := by
  classical
  have _positiveShots := hshots
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro θ
    refine ⟨prepared_normalized M θ, ?_, energy_expansion M θ,
      inf'_eigenvalues_le_expectationValue M.hermitian (prepared_normalized M θ)⟩
    change _ = (expectationValue M.hamiltonian (prepared M θ) : ℂ)
    rw [← inner_mulVec_self_eq_expectationValue M.hermitian]
    simp only [prepared, inner_mulVec_left, WithLp.ofLp_toLp, mulVec_mulVec, mul_assoc]
  · intro x
    dsimp only
    have hlen : (experiment M shots θ₀ update (List.ofFn x)).1.length = steps := by
      rw [experiment_length, List.length_ofFn]
    refine ⟨hlen, ?_⟩
    cases ha : List.argmin Prod.snd (experiment M shots θ₀ update (List.ofFn x)).1 with
    | none =>
      have he := List.argmin_eq_none.mp ha
      rw [he] at hlen
      simp only [List.length_nil] at hlen
      omega
    | some r =>
      exact ⟨r, rfl, List.argmin_mem ha, fun s hs => List.le_of_mem_argmin hs ha⟩
  · intro S _ hne
    have hl := sector_least M S hne
    refine ⟨hl, ?_, ?_, ?_⟩
    · intro hS θ
      exact hl.2 ⟨prepared M θ, ⟨hS θ, prepared_normalized M θ⟩, rfl⟩
    · intro number N hS href hcomm θ
      rw [hS] at href ⊢
      rw [Module.End.mem_eigenspace_iff] at href ⊢
      change WithLp.toLp 2 (number *ᵥ (prepared M θ).ofLp) = (N : ℂ) • prepared M θ
      rw [prepared, WithLp.ofLp_toLp, mulVec_mulVec, ← (show (M.circuit θ : Matrix _ _ ℂ) * number =
        number * (M.circuit θ : Matrix _ _ ℂ) from (hcomm θ).eq), ← mulVec_mulVec]
      have hr := congrArg WithLp.ofLp href
      simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul,
        mulVec_smul, WithLp.toLp_smul] using congrArg
          (fun v : Fin (2 ^ q) → ℂ => WithLp.toLp 2
            ((M.circuit θ : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ) *ᵥ v)) hr
    · intro k _ B hB j hr hj
      have he : sectorEnergies M S =
          expectationValue B '' {φ : EuclideanSpace ℂ (Fin k) | IsNormalized φ} := by
        ext e
        constructor
        · rintro ⟨ψ, ⟨hψ, hn⟩, rfl⟩
          rw [← hr] at hψ
          obtain ⟨φ, rfl⟩ := hψ
          refine ⟨φ, ?_, (restricted_expectation M B j hj φ).symm⟩
          simpa only [Set.mem_ofPred_eq, IsNormalized, LinearIsometry.coe_toLinearMap,
            j.norm_map] using hn
        · rintro ⟨φ, hn, rfl⟩
          refine ⟨j φ, ⟨?_, ?_⟩, restricted_expectation M B j hj φ⟩
          · rw [← hr]
            exact ⟨φ, rfl⟩
          · simpa only [Set.mem_ofPred_eq, IsNormalized, LinearIsometry.coe_toLinearMap,
            j.norm_map] using hn
      have hlow : ∀ φ, IsNormalized φ →
          Finset.univ.inf' Finset.univ_nonempty hB.eigenvalues ≤ expectationValue B φ :=
        fun φ hn => inf'_eigenvalues_le_expectationValue hB hn
      obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hB.eigenvalues
      have hmem : Finset.univ.inf' Finset.univ_nonempty hB.eigenvalues ∈ sectorEnergies M S := by
        rw [he]
        refine ⟨hB.eigenvectorBasis i, hB.eigenvectorBasis.norm_eq_one i, ?_⟩
        rw [expectationValue, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp,
          dotProduct_comm, ← RCLike.re_eq_complex_re, ← hB.eigenvalues_eq i]
        exact hmin.symm
      have hleast : IsLeast (sectorEnergies M S)
          (Finset.univ.inf' Finset.univ_nonempty hB.eigenvalues) := by
        refine ⟨hmem, ?_⟩
        rw [he]
        rintro _ ⟨φ, hn, rfl⟩
        exact hlow φ hn
      have heq := hleast.unique hl
      exact ⟨heq, fun φ hn => heq ▸ hlow φ hn⟩
  · exact sampling_witness
  · exact sector_witness


end Quantum.VariationalQuantumEigensolver
