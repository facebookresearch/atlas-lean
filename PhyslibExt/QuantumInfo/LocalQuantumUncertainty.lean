/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Mixed.MState
public import QuantumInfo.States.Pure.Qubit
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Local quantum uncertainty for a qubit and a qudit

## i. Local observables

Alice's normalized local observables are all unitary conjugates of the Pauli $Z$ operator.
The associated Wigner–Yanase skew informations have an attained minimum.

## ii. The zero set

A vanishing minimum is equivalent to a classical mixture in some Alice basis, with density
matrices on Bob. A zero-probability block need not determine a unique conditional state.
-/

noncomputable section
open Matrix
open scoped Matrix MatrixOrder ComplexOrder Kronecker
namespace PhyslibExt.QuantumInfo.LocalQuantumUncertainty

variable {d : Type*} [Fintype d] [DecidableEq d]
/-- Qubit matrices in the computational basis. -/
private abbrev O := Matrix Qubit Qubit ℂ
/-- Real Bloch directions. -/
private abbrev V := Fin 3 → ℝ
/-- Choice of an ordered orthonormal basis on Alice. -/
private abbrev U := unitaryGroup Qubit ℂ
/-- The ordered Pauli triple. -/
private abbrev σ : Fin 3 → O := ![Qubit.X.val, Qubit.Y.val, Qubit.Z.val]
private lemma pH (i : Fin 3) : (σ i).IsHermitian := by
  ext j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [σ, Qubit.X, Qubit.Y, Qubit.Z, conjTranspose_apply]
/-- Local sign operator in the chosen basis. -/
private def sign (u : U) := u.val * Qubit.Z.val * u.valᴴ
private lemma sign_H (u : U) : (sign u).IsHermitian := isHermitian_mul_mul_conjTranspose _ (pH 2)
private lemma sign_sq (u : U) : sign u * sign u = 1 := by
  have eq : Qubit.Z.val * Qubit.Z.val = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have l : u.valᴴ * u.val = 1 := mem_unitaryGroup_iff'.mp u.2
  have r : u.val * u.valᴴ = 1 := mem_unitaryGroup_iff.mp u.2
  calc _ = u.val * Qubit.Z.val * (u.valᴴ * u.val) * Qubit.Z.val * u.valᴴ := by
           simp only [sign, Matrix.mul_assoc]
       _ = u.val * (Qubit.Z.val * Qubit.Z.val) * u.valᴴ := by
           rw [l, Matrix.mul_one, Matrix.mul_assoc u.val]
       _ = _ := by rw [eq, Matrix.mul_one, r]
private lemma sign_tr (u : U) : (sign u).trace = 0 := by
  have l : u.valᴴ * u.val = 1 := mem_unitaryGroup_iff'.mp u.2
  rw [sign, trace_mul_cycle, l, Matrix.one_mul]; norm_num [Qubit.Z, Matrix.trace, Fin.sum_univ_two]
/-- Localize Alice's matrix by tensoring with Bob's identity. -/
private abbrev loc (A : O) : Matrix (Qubit × d) (Qubit × d) ℂ := A ⊗ₖ (1 : Matrix d d ℂ)
omit [Fintype d] in
private lemma loc_H {A : O} (h : A.IsHermitian) : (loc (d := d) A).IsHermitian := by
  change _ᴴ = _; rw [loc, conjTranspose_kronecker, h.eq, conjTranspose_one]
private lemma loc_sq (u : U) : loc (d := d) (sign u) * loc (sign u) = 1 := by
  rw [loc, ← mul_kronecker_mul, sign_sq, Matrix.one_mul, one_kronecker_one]

/-- **Wigner–Yanase skew information.** For a density state and a Hermitian observable, this is
$\operatorname{tr}(\rho K^2)-\operatorname{tr}(\sqrt\rho K\sqrt\rho K)$.

Source: D. Girolami, T. Tufarelli and G. Adesso, *Characterizing Nonclassical Correlations via
Local Quantum Uncertainty*, Phys. Rev. Lett. 110 (2013), 240402,
[DOI](https://doi.org/10.1103/PhysRevLett.110.240402), read in
[arXiv:1212.2214v5, Eq. (1), p. 2](https://arxiv.org/pdf/1212.2214v5#page=2), following
Wigner and Yanase [17] as cited there. Equation (1) uses the equivalent squared commutator. -/
@[expose] public def skewInformation (ρ : MState d) (K : HermitianMat d ℂ) : ℝ :=
  (ρ.m * (K.mat * K.mat)).trace.re - ((ρ.M.sqrt.mat * K.mat) * (ρ.M.sqrt.mat * K.mat)).trace.re
-- Twice the skew information is the squared Hilbert–Schmidt norm of the commutator.
private lemma hs (ρ : MState d) (K : HermitianMat d ℂ) :
    let C := ρ.M.sqrt.mat * K.mat - K.mat * ρ.M.sqrt.mat
    (Cᴴ * C).trace.re = 2 * skewInformation ρ K := by
  let R := ρ.M.sqrt.mat; let A := K.mat
  have hR : Rᴴ = R := ρ.M.sqrt.H
  have hA : Aᴴ = A := K.H
  have rr : R * R = ρ.m := HermitianMat.sqrt_sq ρ.nonneg
  have t1 : (A * R * (R * A)).trace = (ρ.m * (A * A)).trace := by
    rw [← Matrix.mul_assoc (A * R), trace_mul_cycle]
    rw [← rr, trace_mul_comm (R * R)]; simp only [Matrix.mul_assoc]
  have t2 : (R * A * (A * R)).trace = (ρ.m * (A * A)).trace := by
    rw [← Matrix.mul_assoc (R * A), trace_mul_cycle, ← rr]; simp only [Matrix.mul_assoc]
  have t3 : (A * R * (A * R)).trace = (R * A * (R * A)).trace := by
    rw [← Matrix.mul_assoc (A * R), trace_mul_cycle]; simp only [Matrix.mul_assoc]
  change (((R * A - A * R)ᴴ * (R * A - A * R)).trace).re =
    2 * ((ρ.m * (A * A)).trace.re - ((R * A) * (R * A)).trace.re)
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hR, hA,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.trace_sub, Complex.sub_re, t1, t2, t3]; ring
private lemma skew_nonneg (ρ : MState d) (K : HermitianMat d ℂ) : 0 ≤ skewInformation ρ K := by
  let C := ρ.M.sqrt.mat * K.mat - K.mat * ρ.M.sqrt.mat
  have h := hs ρ K
  have p := (RCLike.nonneg_iff.mp (posSemidef_conjTranspose_mul_self C).trace_nonneg).1
  change 0 ≤ (Cᴴ * C).trace.re at p
  change (Cᴴ * C).trace.re = 2 * skewInformation ρ K at h; linarith
private lemma skew_zero (ρ : MState d) (K : HermitianMat d ℂ) :
    skewInformation ρ K = 0 ↔ Commute ρ.m K.mat := by
  let C := ρ.M.sqrt.mat * K.mat - K.mat * ρ.M.sqrt.mat
  have h : (Cᴴ * C).trace.re = 2 * skewInformation ρ K := hs ρ K
  have t := (posSemidef_conjTranspose_mul_self C).1.re_trace_eq_trace
  have eq : skewInformation ρ K = 0 ↔ C = 0 := by
    rw [← trace_conjTranspose_mul_self_eq_zero_iff]; constructor
    · intro z; rw [← t]; change ((Cᴴ * C).trace.re : ℂ) = 0
      exact_mod_cast (show (Cᴴ * C).trace.re = 0 by linarith)
    · intro z; rw [z] at h; norm_num at h; linarith
  rw [eq]; change ρ.M.sqrt.mat * K.mat - K.mat * ρ.M.sqrt.mat = 0 ↔ _; rw [sub_eq_zero]
  constructor
  · intro c; have cm : Commute ρ.M.sqrt.mat K.mat := c
    have t := cm.mul_left cm; rwa [HermitianMat.sqrt_sq ρ.nonneg] at t
  · intro c; exact HermitianMat.commute_sqrt_left (A := ρ.M) (B := K) c

/-- **Local skew informations with fixed spectrum.** The allowed qubit observables are the full
unitary orbit of $Z$, with eigenvalues $+1,-1$; all act as the identity on Bob.

Source: Girolami, Tufarelli and Adesso, Phys. Rev. Lett. 110 (2013), 240402,
[DOI](https://doi.org/10.1103/PhysRevLett.110.240402), read in
[arXiv:1212.2214v5, (2), p. 2](https://arxiv.org/pdf/1212.2214v5#page=2).
-/
@[expose] public def localValues (ρ : MState (Qubit × d)) : Set ℝ :=
  Set.range fun u : unitaryGroup Qubit ℂ ↦
    skewInformation ρ ⟨(u.val * Qubit.Z.val * u.valᴴ) ⊗ₖ (1 : Matrix d d ℂ), by
      have hz : Qubit.Z.val.IsHermitian := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [Qubit.Z, conjTranspose_apply]
      change _ᴴ = _; rw [conjTranspose_kronecker, conjTranspose_one,
        (isHermitian_mul_mul_conjTranspose u.val hz).eq]⟩
/-- The real part of the Pauli trace pairing. -/
private def pairing (ρ : MState (Qubit × d)) (L R : O) :=
  ((ρ.M.sqrt.mat * loc L) * (ρ.M.sqrt.mat * loc R)).trace.re
/-- **Pauli correlation matrix for local uncertainty.** Entry $(i,j)$ is the real trace of
$\sqrt\rho(\sigma_i\otimes I)\sqrt\rho(\sigma_j\otimes I)$, in $X,Y,Z$ order.

Source: Girolami, Tufarelli and Adesso, Phys. Rev. Lett. 110 (2013), 240402,
[DOI](https://doi.org/10.1103/PhysRevLett.110.240402), read in
[arXiv:1212.2214v5, (3), p. 3](https://arxiv.org/pdf/1212.2214v5#page=3). -/
public def pauliGram (ρ : MState (Qubit × d)) : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j ↦ pairing ρ (σ i) (σ j)
/-- **Symmetry of the Pauli trace matrix.** This real matrix is symmetric for every state.

Source: Girolami, Tufarelli and Adesso, Phys. Rev. Lett. 110 (2013), 240402,
[DOI](https://doi.org/10.1103/PhysRevLett.110.240402), read in
[arXiv:1212.2214v5, following (3), p. 3](https://arxiv.org/pdf/1212.2214v5#page=3). -/
public lemma pauliGram_isHermitian (ρ : MState (Qubit × d)) : (pauliGram ρ).IsHermitian := by
  ext i j; change ((ρ.M.sqrt.mat * loc (σ j)) * (ρ.M.sqrt.mat * loc (σ i))).trace.re = _
  rw [trace_mul_comm]; rfl
/-- **The Pauli trace entries are real.** Taking a real part does not change the complex trace.

Source: Girolami, Tufarelli and Adesso, Phys. Rev. Lett. 110 (2013), 240402,
[DOI](https://doi.org/10.1103/PhysRevLett.110.240402), read in
[arXiv:1212.2214v5, following (3), p. 3](https://arxiv.org/pdf/1212.2214v5#page=3). -/
public lemma pauliGram_entry (ρ : MState (Qubit × d)) (i j : Fin 3) :
    let s := ![Qubit.X.val, Qubit.Y.val, Qubit.Z.val]
    let L := fun k ↦ s k ⊗ₖ (1 : Matrix d d ℂ)
    ((pauliGram ρ i j) : ℂ) = ((ρ.M.sqrt.mat * L i) * (ρ.M.sqrt.mat * L j)).trace := by
  dsimp only; let R := ρ.M.sqrt.mat; let P := loc (d := d) (σ i); let Q := loc (d := d) (σ j)
  change ((((R * P) * (R * Q)).trace.re : ℝ) : ℂ) = _; apply Complex.conj_eq_iff_re.mp
  change star ((R * P) * (R * Q)).trace = ((R * P) * (R * Q)).trace
  have hr : Rᴴ = R := ρ.M.sqrt.H
  have hp : Pᴴ = P := loc_H (pH i); have hq : Qᴴ = Q := loc_H (pH j)
  rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, hr, hp, hq]
  rw [← Matrix.mul_assoc (Q * R), trace_mul_cycle, trace_mul_comm (R * P) (R * Q)]
  simp only [Matrix.mul_assoc]

/-- Traceless Pauli observable $n\cdot\sigma$. -/
private def spin (n : V) : O := !![(n 2 : ℂ), (n 0 : ℂ) - Complex.I * n 1;
  (n 0 : ℂ) + Complex.I * n 1, -(n 2 : ℂ)]
private lemma spin_H (n : V) : (spin n).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spin, conjTranspose_apply]; ring
private lemma spin_tr (n : V) : (spin n).trace = 0 := by simp [spin, Matrix.trace, Fin.sum_univ_two]
private lemma spin_sq (n : V) : spin n * spin n = (n ⬝ᵥ n) • (1 : O) := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [spin, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul,
      dotProduct, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im] <;> ring
private lemma spin_sum (n : V) : spin n = ∑ j, n j • σ j := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spin, σ, Qubit.X, Qubit.Y, Qubit.Z, Fin.sum_univ_three,
    Matrix.smul_apply, Complex.real_smul] <;> ring
private lemma from_basis (u : U) : ∃ n : V, n ⬝ᵥ n = 1 ∧ sign u = spin n := by
  let A := sign u; let n : V := ![(A 0 1).re, -(A 0 1).im, (A 0 0).re]
  have eq (i j) := congrFun₂ (sign_H u).eq i j
  have real (i) : (A i i).im = 0 := by
    have a := congrArg Complex.im (eq i i); dsimp [A]; simp [conjTranspose_apply] at a; linarith
  have off := eq 0 1; change (starRingEnd ℂ) (A 1 0) = A 0 1 at off
  have tr : A 0 0 + A 1 1 = 0 := by
    simpa only [Matrix.trace, Fin.sum_univ_two, diag_apply] using sign_tr u
  have tr' := congrArg Complex.re tr
  have re := congrArg Complex.re off; have im := congrArg Complex.im off
  simp only [Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.zero_re] at re im tr'
  have e : A = spin n := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [spin, n, Complex.mul_re, Complex.mul_im, real] <;> linarith
  refine ⟨n, ?_, e⟩; have sq : A * A = 1 := sign_sq u
  rw [e, spin_sq] at sq; have z := congrArg Complex.re (congrFun₂ sq 0 0)
  simpa [Complex.real_smul] using z
private lemma to_basis (n : V) (hn : n ⬝ᵥ n = 1) : ∃ u : U, sign u = spin n ∨ sign u = -spin n := by
  let H := spin_H n; let u := H.eigenvectorUnitary; let d := H.eigenvalues
  have dec : spin n = u.val * diagonal (fun i ↦ (d i : ℂ)) * u.valᴴ := H.spectral_theorem
  have tr := congrArg Complex.re H.trace_eq_sum_eigenvalues; rw [spin_tr] at tr
  change 0 = (∑ j : Qubit, (d j : ℂ)).re at tr
  simp only [Fin.sum_univ_two, Complex.add_re, Complex.ofReal_re] at tr
  have det : (spin n).det.re = -1 := by
    have e : (spin n).det.re = -(n ⬝ᵥ n) := by
      simp [spin, Matrix.det_fin_two, dotProduct, Fin.sum_univ_three,
        Complex.mul_re, Complex.mul_im]
      ring
    rw [e, hn]
  have mul := congrArg Complex.re H.det_eq_prod_eigenvalues; rw [det] at mul
  change - 1 = (∏ j : Qubit, (d j : ℂ)).re at mul
  rw [Fin.prod_univ_two, ← Complex.ofReal_mul, Complex.ofReal_re] at mul
  have z : d 0 = 1 ∨ d 0 = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq; nlinarith [mul, tr, congrArg (d 0 * ·) tr]
  refine ⟨u, ?_⟩; rcases z with h | h
  · left; rw [dec, sign]; congr 2; ext i j
    fin_cases i <;> fin_cases j <;> simp [Qubit.Z, h, show d 1 = -1 by linarith]
  · right; rw [dec, sign, ← Matrix.neg_mul, ← Matrix.mul_neg]; congr 2; ext i j
    fin_cases i <;> fin_cases j <;> simp [Qubit.Z, h, show d 1 = 1 by linarith]

-- A real symmetric 3-by-3 matrix attains its maximum Rayleigh quotient.
private lemma rayleigh (K : Matrix (Fin 3) (Fin 3) ℝ) (hK : K.IsHermitian) :
    let top := Finset.univ.sup' Finset.univ_nonempty hK.eigenvalues
    (∀ n : V, n ⬝ᵥ n = 1 → n ⬝ᵥ (K *ᵥ n) ≤ top) ∧ ∃ n : V, n ⬝ᵥ n = 1 ∧ K *ᵥ n = top • n := by
  intro c
  have le (i) : hK.eigenvalues i ≤ c := Finset.le_sup' _ (Finset.mem_univ i)
  constructor
  · intro n hn; have e := (Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff hK c).mp le
    have z := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr e)).dotProduct_mulVec_nonneg n
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      hn, sub_nonneg] using z
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hK.eigenvalues
    let n : V := ⇑(hK.eigenvectorBasis i)
    have hn : n ⬝ᵥ n = 1 := by
      have ht := congrFun₂ ((mem_orthogonalGroup_iff' _ _).mp hK.eigenvectorUnitary.2) i i
      exact ht.trans (Matrix.one_apply_eq ..)
    refine ⟨n, hn, ?_⟩; change c = hK.eigenvalues i at hi
    rw [hi]; exact hK.mulVec_eigenvectorBasis i

private lemma pair_spin (ρ : MState (Qubit × d)) (n : V) :
    pairing ρ (spin n) (spin n) = n ⬝ᵥ (pauliGram ρ *ᵥ n) := by
  let R := ρ.M.sqrt.mat; let P (i) := loc (d := d) (σ i)
  have E : loc (d := d) (spin n) = ∑ i, n i • P i := by
    rw [spin_sum]; ext a b
    simp only [loc, P, Matrix.sum_apply, kroneckerMap_apply,
      Finset.sum_mul, Matrix.smul_apply, Complex.real_smul]
    apply Finset.sum_congr rfl; intro i _; ring
  change ((R * loc (spin n)) * (R * loc (spin n))).trace.re = _; rw [E]
  simp only [Matrix.mul_smul, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul,
    Complex.re_sum, Complex.real_smul, Complex.re_ofReal_mul, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  change _ = n i * (pairing ρ (σ i) (σ j) * n j); unfold pairing; ring
private lemma pair_neg (ρ : MState (Qubit × d)) (A : O) : pairing ρ (-A) (-A) = pairing ρ A A := by
  have eq : loc (d := d) (-A) = -loc A := by ext i j; simp [loc, kroneckerMap_apply]
  simp only [pairing, eq, Matrix.mul_neg, neg_mul_neg]
private lemma score (ρ : MState (Qubit × d)) (u : U) :
    skewInformation ρ ⟨loc (sign u), loc_H (sign_H u)⟩=1 - pairing ρ (sign u) (sign u) := by
  change (ρ.m * (loc (sign u) * loc (sign u))).trace.re - _ = _
  rw [loc_sq, Matrix.mul_one, ρ.tr']; rfl

/-- **Least local skew information.** For a qubit–qudit state $\rho$, put $K_i=\sigma_i\otimes I_B$
for $i=X,Y,Z$, and let $W_{ij}=\operatorname{tr}(\sqrt\rho\,K_i\sqrt\rho\,K_j)$. The minimum
Wigner–Yanase skew information over observables $(UZU^*)\otimes I_B$ is $1-\lambda_{\max}(W)$,
and some unitary $U$ attains it.

Source: Girolami, Tufarelli and Adesso, *Characterizing Nonclassical Correlations via Local
Quantum Uncertainty*, Phys. Rev. Lett. 110 (2013), 240402,
[DOI](https://doi.org/10.1103/PhysRevLett.110.240402), read in
[arXiv:1212.2214v5, (2), p. 2 and (3), p. 3](https://arxiv.org/pdf/1212.2214v5#page=3). -/
public theorem isLeast_skew (ρ : MState (Qubit × d)) :
    IsLeast (localValues ρ) (1 - Finset.univ.sup' Finset.univ_nonempty
      (pauliGram_isHermitian ρ).eigenvalues) := by
  let h := pauliGram_isHermitian ρ; let c := Finset.univ.sup' Finset.univ_nonempty h.eigenvalues
  obtain ⟨all, n, hn, top⟩ := rayleigh _ h
  constructor
  · obtain ⟨u, hu⟩ := to_basis n hn
    refine ⟨u, ?_⟩; change skewInformation ρ ⟨loc (sign u), loc_H (sign_H u)⟩=1 - c
    rw [score]; rcases hu with hp | hp
    · rw [hp, pair_spin, top, dotProduct_smul, hn]; simp [c]
    · rw [hp, pair_neg, pair_spin, top, dotProduct_smul, hn]; simp [c]
  · rintro _ ⟨u, rfl⟩; change 1 - c ≤ skewInformation ρ ⟨loc (sign u), loc_H (sign_H u)⟩
    obtain ⟨n, hn, hu⟩ := from_basis u; rw [score, hu, pair_spin]
    exact sub_le_sub_left (all n hn) 1

/-- Alice's basis projectors. -/
private abbrev proj (u : U) (k : Qubit) := vecMulVec (u.val.col k) (star (u.val.col k))
private lemma proj_sum (u : U) : ∑ k, proj u k = 1 := by
  ext i j; exact congrFun₂ (mem_unitaryGroup_iff.mp u.2) i j
private lemma sign_eq_sub (u : U) : sign u = proj u 0 - proj u 1 := by
  ext i j; simp [sign, proj, Qubit.Z, Matrix.mul_apply, vecMulVec_apply,
    Fin.sum_univ_two, conjTranspose_apply]; ring
private lemma proj_mul (u : U) (i j : Qubit) :
    proj u i * proj u j = if i = j then proj u i else 0 := by
  rw [vecMulVec_mul_vecMulVec]; have h : star (u.val.col i) ⬝ᵥ u.val.col j = (1 : O) i j :=
    congrFun₂ (mem_unitaryGroup_iff'.mp u.2) i j
  rw [h, Matrix.one_apply]; split_ifs <;> simp_all only [one_smul, zero_smul, vecMulVec_zero]
/-- The isometry embedding Bob's space in Alice's $k$th block. -/
private def E (u : U) (k : Qubit) : Matrix (Qubit × d) d ℂ :=
  of fun p j ↦ if p.2 = j then u.val p.1 k else 0
private lemma E_outer (u : U) (k) (A : Matrix d d ℂ) :
    E (d := d) u k * A * (E (d := d) u k)ᴴ = proj u k ⊗ₖ A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, E, of_apply, apply_ite, star_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_zero,
    kroneckerMap_apply, vecMulVec_apply, Pi.star_apply, Matrix.col_apply]; ring
-- The commuting sign operator splits the joint state into two positive diagonal blocks.
private lemma fixed_blocks (u : U) (A : Matrix (Qubit × d) (Qubit × d) ℂ)
    (h : Commute A (loc (sign u))) :
    A = ∑ k, proj u k ⊗ₖ ((E (d := d) u k)ᴴ * A * E (d := d) u k) := by
  let P := loc (d := d) (proj u 0); let Q := loc (d := d) (proj u 1); let S := loc (d := d) (sign u)
  have plus : P + Q = 1 := by
    change _ ⊗ₖ _ + _ ⊗ₖ _ = _
    rw [← add_kronecker, ← Fin.sum_univ_two, proj_sum, one_kronecker_one]
  have minus : S = P - Q := by
    ext i j; simp [S, P, Q, loc, sign_eq_sub, kroneckerMap_apply, sub_mul]
  have fix : S * A * S = A := by rw [← h.eq, Matrix.mul_assoc, loc_sq, Matrix.mul_one]
  have full : (P + Q) * A * (P + Q) = A := by rw [plus, Matrix.one_mul, Matrix.mul_one]
  have diag : A = P * A * P + Q * A * Q := by
    rw [minus] at fix
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub] at full fix
    ext i j; have p := congrFun₂ full i j; have q := congrFun₂ fix i j
    simp only [Matrix.add_apply, Matrix.sub_apply] at *; linear_combination - (p + q) / 2
  have eq (k : Qubit) : proj u k ⊗ₖ ((E (d := d) u k)ᴴ * A * E (d := d) u k) =
        loc (proj u k) * A * loc (proj u k) := by
    have o : E (d := d) u k * (E (d := d) u k)ᴴ = loc (d := d) (proj u k) := by
      simpa using E_outer u k (1 : Matrix d d ℂ)
    rw [← E_outer, ← o]; simp only [Matrix.mul_assoc]
  simpa only [eq, Fin.sum_univ_two] using diag
private lemma normalized_block [Nonempty d] (A : Matrix d d ℂ) (hp : A.PosSemidef) :
    ∃ τ : MState d, A = A.trace.re • τ.m := by
  have hn : 0 ≤ A.trace.re := (RCLike.nonneg_iff.mp hp.trace_nonneg).1
  by_cases z : A.trace.re = 0
  · have e : A.trace = 0 :=
      (hp.1.re_trace_eq_trace).symm.trans (by rw [show RCLike.re A.trace = 0 from z]; simp)
    exact ⟨MState.uniform, by rw [z, zero_smul, hp.trace_eq_zero_iff.mp e]⟩
  · let H : HermitianMat d ℂ := ⟨A, hp.1⟩; let t := A.trace.re
    let τ : MState d := ⟨t⁻¹ • H, HermitianMat.zero_le_iff.mpr (hp.smul (inv_nonneg.mpr hn)), by
      rw [HermitianMat.trace_smul]; change t⁻¹ * t = 1; simp [t, z]⟩
    refine ⟨τ, ?_⟩; change A = t • (t⁻¹ • A); rw [smul_smul]; simp [t, z]
private lemma block_criterion [Nonempty d] (ρ : MState (Qubit × d)) (u : U) :
    Commute ρ.m (loc (sign u)) ↔ ∃ (p : Qubit → ℝ) (τ : Qubit → MState d),
      (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧ ρ.m = ∑ k, p k • (proj u k ⊗ₖ (τ k).m) := by
  constructor
  · intro h; let A (k : Qubit) := (E (d := d) u k)ᴴ * ρ.m * E (d := d) u k
    have hp k : (A k).PosSemidef := ρ.psd.conjTranspose_mul_mul_same _
    choose τ hτ using fun k ↦ normalized_block (A k) (hp k)
    have eq : ρ.m = ∑ k, (A k).trace.re • (proj u k ⊗ₖ (τ k).m) := by
      rw [fixed_blocks u ρ.m h]; apply Finset.sum_congr rfl; intro k _
      change _ ⊗ₖ A k = _; nth_rw 1 [hτ k]; rw [kronecker_smul]
    have tr (k) : (proj u k).trace = 1 := by
      rw [proj, trace_vecMulVec, dotProduct_comm]
      exact (congrFun₂ (mem_unitaryGroup_iff'.mp u.2) k k).trans (Matrix.one_apply_eq ..)
    refine ⟨_, τ, fun k ↦ (RCLike.nonneg_iff.mp (hp k).trace_nonneg).1, ?_, eq⟩
    have z := congrArg (fun A : Matrix (Qubit × d) (Qubit × d) ℂ ↦ A.trace.re) eq
    simpa [trace_sum, Complex.re_sum, trace_smul, trace_kronecker,
      tr, (τ _).tr', ρ.tr', Complex.real_smul] using z.symm
  · rintro ⟨p, τ, _, _, eq⟩; change ρ.m * loc (sign u) = loc (sign u) * ρ.m
    rw [eq, Matrix.sum_mul, Matrix.mul_sum]
    apply Finset.sum_congr rfl; intro k _; rw [Matrix.smul_mul, Matrix.mul_smul]; congr 1
    rw [loc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]; congr 1
    fin_cases k <;> simp [sign_eq_sub, Matrix.mul_sub, Matrix.sub_mul, proj_mul]

/-- **Vanishing local uncertainty.** The least skew information is zero exactly for states
classical on Alice: in some orthonormal qubit basis the state is a probability-weighted sum of
its basis projectors tensored with arbitrary Bob density matrices. Either weight may be zero.

Source: Girolami, Tufarelli and Adesso, Phys. Rev. Lett. 110 (2013), 240402,
[DOI](https://doi.org/10.1103/PhysRevLett.110.240402), read in
[arXiv:1212.2214v5, supplemental material, p. 1](https://arxiv.org/pdf/1212.2214v5#page=6). -/
public theorem zero_iff_classical [Nonempty d] (ρ : MState (Qubit × d)) :
    IsLeast (localValues ρ) 0 ↔ ∃ (u : unitaryGroup Qubit ℂ) (p : Qubit → ℝ) (τ : Qubit → MState d),
      (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧
        ρ.m = ∑ k, p k • (vecMulVec (u.val.col k) (star (u.val.col k)) ⊗ₖ (τ k).m) := by
  constructor
  · rintro ⟨⟨u, hu⟩, _⟩; refine ⟨u, (block_criterion ρ u).mp ?_⟩
    let K : HermitianMat (Qubit × d) ℂ := ⟨loc (sign u), loc_H (sign_H u)⟩
    change skewInformation ρ K = 0 at hu; exact (skew_zero ρ K).mp hu
  · rintro ⟨u, p, τ, hp, hs, he⟩; refine ⟨⟨u, ?_⟩, ?_⟩
    · let K : HermitianMat (Qubit × d) ℂ := ⟨loc (sign u), loc_H (sign_H u)⟩
      change skewInformation ρ K = 0
      exact (skew_zero ρ K).mpr ((block_criterion ρ u).mpr ⟨p, τ, hp, hs, he⟩)
    · rintro _ ⟨v, rfl⟩; exact skew_nonneg ρ ⟨loc (sign v), loc_H (sign_H v)⟩

end PhyslibExt.QuantumInfo.LocalQuantumUncertainty
