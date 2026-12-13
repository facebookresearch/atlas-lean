/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Entropy.VonNeumann
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.FinCases

/-!
# Six maximally entangled two-qutrit states from an icosahedron

The six states span the symmetric tensors, and their three-dimensional complement contains no
maximally entangled state.

## i. Overview

The six real lines through antipodal icosahedron vertices have squared normalized pairwise
overlap $1/5$. For their rank-one orthogonal projectors $P_k$, put
$U_k=I+(z-1)P_k$ with $z=(-7+i\sqrt{15})/8$. Each $U_k$ acts by $z$ on its line and by one
on its orthogonal plane. The chosen phase makes $\operatorname{tr}(U_j^*U_k)=3\delta_{jk}$.
Acting with $I\otimes U_k$ on $|\Phi_3\rangle=\sum_a|aa\rangle/\sqrt3$ gives a normalized
ket with amplitude matrix $M_k=U_k/\sqrt3$: transposing $U_k$ does not change it. Both
reduced states are $I/3$.

The $M_k$ form a basis of the complex symmetric $3\times3$ matrices. Their Hilbert–Schmidt
orthogonal complement consists of skew-symmetric matrices and has dimension three. In odd
dimension such a matrix has determinant zero; it cannot be proportional to a unitary or give
a maximally mixed one-qutrit marginal. Bravyi and Smolin call a family with this obstruction
an unextendible maximally entangled basis. It is a basis of its span, not of the full space.

## ii. Key results

* `IcosahedralQutrit.frame_geometry` gives the normalized overlaps of the six lines.
* `IcosahedralQutrit.orthonormal_family` identifies the preparation and the ket Gram matrix.
* `IcosahedralQutrit.maximal_marginals` gives the scaled unitaries and both uniform marginals.
* `IcosahedralQutrit.symmetric_span` and `IcosahedralQutrit.skew_complement` identify the spaces.
* `IcosahedralQutrit.no_maximally_entangled` rules out a maximally entangled ket in the complement.

## iii. Table of contents

* A. The six lines and their phase gates
* B. Normalized kets and reduced states
* C. Symmetric span and skew-symmetric complement

## iv. References

S. Bravyi and J. A. Smolin, *Unextendible maximally entangled bases*, Phys. Rev. A 84
(2011), no. 4, 042306, [DOI](https://doi.org/10.1103/PhysRevA.84.042306), read in
[arXiv:0911.4090v2](https://arxiv.org/pdf/0911.4090v2),
Definition 1 and (1) on p. 1; Example 1 (ICOSAHEDRON), (2)–(6), pp. 1–2. The construction
below concerns the qutrit example, not the separate four-dimensional construction.
-/

@[expose] public section

noncomputable section

open Matrix Complex Finset
open scoped Matrix Kronecker ComplexOrder

namespace IcosahedralQutrit

/-! ## A. The six lines and their phase gates -/

/-- Computational labels of one qutrit. -/
private abbrev Q :=
  Fin 3

/-- The six line labels. -/
private abbrev K :=
  Fin 6

/-- Square complex matrices on one qutrit. -/
private abbrev A :=
  Matrix Q Q ℂ

/-- The golden ratio as a complex number. -/
private def g : ℂ :=
  Real.goldenRatio

/-- Common squared length of an unnormalized line vector. -/
private def L : ℂ :=
  1 + g ^ 2

private lemma g2 : g ^ 2 = g + 1 := by unfold g; exact_mod_cast Real.goldenRatio_sq

private lemma lnz : L ≠ 0 := by unfold L g; norm_cast; positivity

/-- **The six icosahedral directions.** With $g=(1+\sqrt5)/2$, take the real coordinate
vectors $(1,\pm g,0)$, $(0,1,\pm g)$ and $(\pm g,0,1)$, in that order with the positive
sign first within each pair. These unnormalized vectors, viewed over $\mathbb C$, represent
the six lines through opposite vertices of an icosahedron.

Source: S. Bravyi and J. A. Smolin, *Unextendible maximally entangled bases*, Phys. Rev. A 84
(2011), no. 4, 042306, [DOI](https://doi.org/10.1103/PhysRevA.84.042306), read in
[arXiv:0911.4090v2](https://arxiv.org/pdf/0911.4090v2#page=1),
Example 1, (2)–(3), pp. 1–2. -/
def axisVector (k : Fin 6) : Fin 3 → ℂ :=
  let g : ℂ := Real.goldenRatio
  ![![1, g, 0], ![1, -g, 0], ![0, 1, g], ![0, 1, -g], ![g, 0, 1], ![-g, 0, 1]] k

private lemma axisEq (k : K) : axisVector k =
    ![![1, g, 0], ![1, -g, 0], ![0, 1, g], ![0, 1, -g], ![g, 0, 1], ![-g, 0, 1]] k := rfl

/-- The orthogonal projector onto one icosahedral line. -/
private def pin (k : K) : A :=
  L⁻¹ • vecMulVec (axisVector k) (axisVector k)

private lemma rg (i : K) (j : Q) : star (axisVector i j) = axisVector i j := by
  fin_cases i <;> fin_cases j <;> simp [axisEq, g]

private lemma dots (i : K) : axisVector i ⬝ᵥ axisVector i = L := by
  fin_cases i <;> simp [axisEq, L, dotProduct, Fin.sum_univ_three] <;> ring

private lemma cross (i j : K) (hne : i ≠ j) : (axisVector i ⬝ᵥ axisVector j) ^ 2 = L ^ 2 / 5 := by
  have g4 : g ^ 4 = 3 * g + 2 := by linear_combination (g ^ 2 + g + 2) * g2
  fin_cases i <;> fin_cases j <;>
    first
    | contradiction
    | (simp [axisEq, L, dotProduct, Fin.sum_univ_three]; ring_nf; rw [g4, g2]; ring)

/-- **Equiangular lines.** Write $r_i$ for the six real icosahedral coordinate vectors and
$L=1+g^2$, where $g$ is the golden ratio. Each $r_i$ has squared length $L$, and for distinct
indices $(r_i^{\mathsf T}r_j)^2/L^2=1/5$. The bilinear dot product here agrees with the
Hermitian inner product because these coordinates are real.

Source: S. Bravyi and J. A. Smolin, *Unextendible maximally entangled bases*, Phys. Rev. A 84
(2011), no. 4, 042306, [DOI](https://doi.org/10.1103/PhysRevA.84.042306), read in
[arXiv:0911.4090v2](https://arxiv.org/pdf/0911.4090v2#page=1),
Example 1, (2)–(3), pp. 1–2. -/
lemma frame_geometry (i : Fin 6) :
    let L := 1 + (Real.goldenRatio : ℂ) ^ 2
    axisVector i ⬝ᵥ axisVector i = L ∧
    ∀ j, i ≠ j → (axisVector i ⬝ᵥ axisVector j) ^ 2 / L ^ 2 = 1 / 5 := by
  refine ⟨dots i, ?_⟩; intro j h
  change (axisVector i ⬝ᵥ axisVector j) ^ 2 / L ^ 2 = 1 / 5
  rw [cross i j h]; field_simp [lnz]

private lemma pt (i : K) : (pin i)ᵀ = pin i := by
  ext a b
  change L⁻¹ * (axisVector i b * axisVector i a) = _; rw [mul_comm (axisVector i b)]; rfl

private lemma ph (i : K) : (pin i)ᴴ = pin i := by
  ext a b
  simp [pin, Matrix.conjTranspose_apply, vecMulVec_apply, rg, L, g, mul_comm]

private lemma trp (i : K) : (pin i).trace = 1 := by
  rw [pin, Matrix.trace_smul, Matrix.trace_vecMulVec, dots, smul_eq_mul,
    inv_mul_cancel₀ lnz]

private lemma pid (i : K) : pin i * pin i = pin i := by
  rw [pin, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, dots,
    Matrix.vecMulVec_smul, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ lnz,
    mul_one]

private lemma trcross (i j : K) (ne : i ≠ j) : (pin i * pin j).trace = 1 / 5 := by
  rw [pin, pin, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec,
    Matrix.vecMulVec_smul]
  simp only [Matrix.trace_smul, Matrix.trace_vecMulVec, smul_eq_mul]
  rw [← pow_two, cross i j ne]; field_simp [lnz]

/-- Unit complex phase with real part $-7/8$ and positive imaginary part. -/
private def z : ℂ :=
  (-7 + (Real.sqrt 15 : ℂ) * I) / 8

private lemma zsum : star z + z = -7 / 4 := by simp [z]; ring

private lemma zunit : star z * z = 1 := by
  simp [z]; ring_nf
  norm_num [← Complex.ofReal_pow, Real.sq_sqrt]

/-- One plus the phase correction on the chosen line. -/
private def U (i : K) : A :=
  1 + (z - 1) • pin i

private lemma adj (i : K) : (U i)ᴴ = 1 + (star z - 1) • pin i := by
  simp [U, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, ph]

private lemma ut (i : K) : (U i)ᵀ = U i := by simp [U, Matrix.transpose_add, pt]

private lemma uni (i : K) : U i ∈ Matrix.unitaryGroup Q ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr; change (U i)ᴴ * U i = 1; rw [adj, U]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, pid]
  have c : (z - 1) + (star z - 1) + (star z - 1) * (z - 1) = 0 := by
    linear_combination zunit
  calc
    _ = 1 + ((z - 1) + (star z - 1) + (star z - 1) * (z - 1)) • pin i := by module
    _ = _ := by rw [c, zero_smul, add_zero]

/-- **Icosahedral line phase gate.** For the orthogonal projector $P_k$ onto the $k$th
icosahedral line, the qutrit unitary $U_k=I+(z-1)P_k$ acts by $z$ on that line and fixes
its orthogonal complement. Here $z=(-7+i\sqrt{15})/8$ has modulus one and real part $-7/8$.

Source: S. Bravyi and J. A. Smolin, *Unextendible maximally entangled bases*, Phys. Rev. A 84
(2011), no. 4, 042306, [DOI](https://doi.org/10.1103/PhysRevA.84.042306), read in
[arXiv:0911.4090v2](https://arxiv.org/pdf/0911.4090v2#page=2),
Example 1, (3)–(4), p. 2.
The paper fixes the cosine; the positive-imaginary phase is chosen here. -/
def phaseGate (k : Fin 6) : Matrix.unitaryGroup (Fin 3) ℂ :=
  let v := axisVector k
  let P := (1 + (Real.goldenRatio : ℂ) ^ 2)⁻¹ • vecMulVec v v
  let z : ℂ := (-7 + (Real.sqrt 15 : ℂ) * I) / 8
  ⟨1 + (z - 1) • P, by exact uni k⟩

private lemma gramU (i j : K) : ((U i)ᴴ * U j).trace = if i = j then 3 else 0 := by
  by_cases eq : i = j
  · subst j; rw [show (U i)ᴴ * U i = 1 from Matrix.mem_unitaryGroup_iff'.mp (uni i)]
    simp
  · rw [ite_eq_right eq, adj, U, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
      Fintype.card_fin, trp, trcross i j eq]
    push_cast; linear_combination (1 / 5 : ℂ) * zunit + (4 / 5 : ℂ) * zsum

/-! ## B. Normalized kets and reduced states -/

/-- Positive normalization amplitude of the standard two-qutrit entangled pair. -/
private def s : ℂ :=
  ((Real.sqrt 3 : ℝ) : ℂ)⁻¹

private lemma ss : s * s = 1 / 3 := by
  rw [s, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private lemma sb : star s = s := by simp [s]

/-- Coefficient matrix of the normalized two-qutrit state. -/
private def M (i : K) : A :=
  s • U i

private lemma mt (i : K) : (M i)ᵀ = M i := by simp [M, ut]

private lemma gram (i j : K) : ((M i)ᴴ * M j).trace = if i = j then 1 else 0 := by
  simp only [M, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    sb, ss, Matrix.trace_smul, smul_eq_mul, gramU]
  split <;> norm_num

private lemma inner (X Y : A) :
    (Xᴴ * Y).trace = ∑ u : Q × Q, star (X u.1 u.2) * Y u.1 u.2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]

private lemma normM (i : K) : (∑ x : Q × Q, ‖M i x.1 x.2‖ ^ 2) = 1 := by
  have eq := gram i i; rw [inner, ite_eq_left rfl] at eq
  apply Complex.ofReal_injective; push_cast; rw [← eq]; apply sum_congr rfl; intro x _
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; rfl

/-- **Two-qutrit state from a phase gate.** The ket $|\Psi_k\rangle=(I\otimes U_k)|\Phi_3\rangle$
has amplitude matrix $U_k/\sqrt3$, where $|\Phi_3\rangle=(|00\rangle+|11\rangle+|22\rangle)/\sqrt3$.
The amplitude row indexes the first qutrit and the column indexes the second; the matrix is
symmetric in this construction.

Source: S. Bravyi and J. A. Smolin, *Unextendible maximally entangled bases*, Phys. Rev. A 84
(2011), no. 4, 042306, [DOI](https://doi.org/10.1103/PhysRevA.84.042306), read in
[arXiv:0911.4090v2](https://arxiv.org/pdf/0911.4090v2#page=2),
Definition 1, (1), p. 1, and (4)–(5), p. 2. -/
def basisKet (k : Fin 6) : Ket (Fin 3 × Fin 3) where
  vec x := (Real.sqrt 3 : ℂ)⁻¹ * (phaseGate k).val x.1 x.2
  normalized' := by exact normM k

private lemma vmat (i : K) : vecToMat (basisKet i).vec = M i :=
  rfl

private lemma ip (x y : Ket (Q × Q)) :
    Braket.dot (x : Bra (Q × Q)) y = ((vecToMat x.vec)ᴴ * vecToMat y.vec).trace := by
  rw [inner]; rfl

private lemma pureA (x : Ket (Q × Q)) :
    (MState.pure x).traceRight.m = vecToMat x.vec * (vecToMat x.vec)ᴴ := by ext a b; rfl

private lemma pureB (x : Ket (Q × Q)) :
    (MState.pure x).traceLeft.m = ((vecToMat x.vec)ᴴ * vecToMat x.vec)ᵀ := by
  rw [show (MState.pure x).traceLeft.m = _ from traceLeft_eq_transpose_mul_conj x,
    Matrix.transpose_mul]
  rfl

private lemma uniform : (MState.uniform (d := Q)).m = (1 / 3 : ℂ) • 1 := by
  ext i j
  by_cases h : i = j <;>
    simp [MState.uniform, MState.ofClassical, MState.m, HermitianMat.diagonal,
      ProbDistribution.uniform_def, h]

private lemma maxim (i : K) :
    ((Real.sqrt 3 : ℂ) • M i) ∈ Matrix.unitaryGroup Q ℂ ∧
      (MState.pure (basisKet i)).traceRight = MState.uniform ∧
        (MState.pure (basisKet i)).traceLeft = MState.uniform := by
  have e : ((Real.sqrt 3 : ℂ) * s) = 1 := by simp [s]
  refine ⟨by simpa [M, smul_smul, e] using uni i, ?_, ?_⟩ <;> apply MState.ext_m
  · rw [pureA, vmat, M, Matrix.conjTranspose_smul, sb, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ss, show U i * (U i)ᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp (uni i),
      uniform]
  · rw [pureB, vmat, M, Matrix.conjTranspose_smul, sb, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ss, show (U i)ᴴ * U i = 1 from Matrix.mem_unitaryGroup_iff'.mp (uni i),
      uniform]
    simp

private lemma circuit (i : K) : (basisKet i).vec = ((1 : A) ⊗ₖ U i) *ᵥ (Ket.MES Q).vec := by
  funext x; rcases x with ⟨a, b⟩; change s * U i a b = _
  simp only [s, mulVec, dotProduct, Q, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, Ket.MES, Fintype.card_fin, Nat.cast_ofNat, one_div, mul_ite, mul_zero,
    Fintype.sum_prod_type, sum_ite_eq, mem_univ, ite_true]
  rw [show U i b a = U i a b from congrFun₂ (ut i) a b]; ring

/-- **Orthonormal phase-gate family.** Applying the $k$th gate on the second half of the
standard qutrit maximally entangled pair prepares $|\Psi_k\rangle$. Writing $M_i$ for the
amplitude matrix of the $i$th state, the ket overlap $\langle\Psi_i|\Psi_j\rangle$ equals
$\operatorname{tr}(M_i^* M_j)=\delta_{ij}$.

Source: S. Bravyi and J. A. Smolin, *Unextendible maximally entangled bases*, Phys. Rev. A 84
(2011), no. 4, 042306, [DOI](https://doi.org/10.1103/PhysRevA.84.042306), read in
[arXiv:0911.4090v2](https://arxiv.org/pdf/0911.4090v2#page=2),
Definition 1, (1), p. 1, and (4)–(5), p. 2. -/
theorem orthonormal_family (i j : Fin 6) :
    (basisKet i).vec = ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (phaseGate i).val) *ᵥ
      (Ket.MES (Fin 3)).vec ∧
    Braket.dot (basisKet i : Bra (Fin 3 × Fin 3)) (basisKet j) =
      ((vecToMat (basisKet i).vec)ᴴ * vecToMat (basisKet j).vec).trace ∧
    ((vecToMat (basisKet i).vec)ᴴ * vecToMat (basisKet j).vec).trace =
      (if i = j then 1 else 0) :=
  ⟨circuit i, ip _ _, gram i j⟩

/-- **Maximal entanglement of all six kets.** For every icosahedral state with amplitude
matrix $M_i$, the scaled matrix $\sqrt3\,M_i$ is unitary. Tracing out either of the two
qutrits leaves the uniform qutrit density matrix $I/3$.

Source: S. Bravyi and J. A. Smolin, *Unextendible maximally entangled bases*, Phys. Rev. A 84
(2011), no. 4, 042306, [DOI](https://doi.org/10.1103/PhysRevA.84.042306), read in
[arXiv:0911.4090v2](https://arxiv.org/pdf/0911.4090v2#page=2),
Definition 1, (1), p. 1, and (4)–(5), p. 2.
The two marginal identities for these kets are proved here. -/
lemma maximal_marginals (i : Fin 6) :
    ((Real.sqrt 3 : ℂ) • vecToMat (basisKet i).vec) ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
    (MState.pure (basisKet i)).traceRight = MState.uniform ∧
    (MState.pure (basisKet i)).traceLeft = MState.uniform := maxim i

/-! ## C. Symmetric span and skew-symmetric complement -/

private lemma indep : LinearIndependent ℂ M := by
  apply Fintype.linearIndependent_iff.mpr; intro a h i
  have e := congrArg (fun X : A ↦ ((M i)ᴴ * X).trace) h
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, gram, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ,
    ite_true, Matrix.trace_zero] at e
  simpa using e

/-- Complex subspace fixed by transposition. -/
private def sy : Submodule ℂ A :=
  LinearMap.ker ((Matrix.transposeLinearEquiv Q Q ℂ ℂ).toLinearMap - LinearMap.id)

/-- Complex subspace negated by transposition. -/
private def sk : Submodule ℂ A :=
  LinearMap.ker ((Matrix.transposeLinearEquiv Q Q ℂ ℂ).toLinearMap + LinearMap.id)

private lemma symem (X : A) : X ∈ sy ↔ X.IsSymm := by
  change Xᵀ - X = 0 ↔ Xᵀ = X
  exact sub_eq_zero

private lemma skmem (X : A) : X ∈ sk ↔ Xᵀ = -X := by
  change Xᵀ + X = 0 ↔ _
  exact add_eq_zero_iff_eq_neg

/-- Six independent upper-triangular coordinates of a symmetric qutrit matrix. -/
private def upper : sy →ₗ[ℂ] (Fin 6 → ℂ) where
  toFun X := ![X.val 0 0, X.val 1 1, X.val 2 2, X.val 0 1, X.val 0 2, X.val 1 2]
  map_add' _ _ := by ext k; fin_cases k <;> rfl
  map_smul' _ _ := by ext k; fin_cases k <;> rfl

private lemma syspan : Submodule.span ℂ (Set.range M) = sy := by
  have inj : Function.Injective upper := by
    intro X Y h; have xx : X.val.IsSymm := (symem _).mp X.property
    have yy : Y.val.IsSymm := (symem _).mp Y.property
    have a := congrFun h 0; have b := congrFun h 1; have c := congrFun h 2
    have d := congrFun h 3; have e := congrFun h 4; have f := congrFun h 5
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      first | exact a | exact b | exact c | exact d | exact e | exact f |
        (rw [xx.apply, yy.apply]; first | exact d | exact e | exact f)
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr; rintro _ ⟨i, rfl⟩; exact (symem _).mpr (mt i)
  · have h := LinearMap.finrank_le_finrank_of_injective (f := upper) inj
    rw [finrank_span_eq_card indep]; simpa using h

/-- **Basis of the symmetric matrices.** The six two-qutrit amplitude matrices are linearly
independent over $\mathbb C$. Their span has complex dimension six and consists of exactly
the symmetric $3\times3$ complex matrices. Symmetry uses transpose, not conjugate transpose.

Source: S. Bravyi and J. A. Smolin, *Unextendible maximally entangled bases*, Phys. Rev. A 84
(2011), no. 4, 042306, [DOI](https://doi.org/10.1103/PhysRevA.84.042306), read in
[arXiv:0911.4090v2](https://arxiv.org/pdf/0911.4090v2#page=2),
Example 1, (5)–(6) and the following paragraph, p. 2. -/
theorem symmetric_span :
    let F := fun i : Fin 6 ↦ vecToMat (basisKet i).vec
    LinearIndependent ℂ F ∧ Module.finrank ℂ (Submodule.span ℂ (Set.range F)) = 6 ∧
    ∀ X : Matrix (Fin 3) (Fin 3) ℂ, X ∈ Submodule.span ℂ (Set.range F) ↔ X.IsSymm := by
  refine ⟨indep, ?_, ?_⟩
  · change Module.finrank ℂ (Submodule.span ℂ (Set.range M)) = 6
    rw [finrank_span_eq_card indep]; rfl
  · intro X; change X ∈ Submodule.span ℂ (Set.range M) ↔ X.IsSymm; rw [syspan, symem]

/-- Skew-symmetric matrix specified by its three strict upper-triangular entries. -/
private def skewCoord (v : Q → ℂ) : A :=
  !![0, v 0, v 1; -v 0, 0, v 2; -v 1, -v 2, 0]

/-- The strict upper triangle identifies skew matrices with three complex coordinates. -/
private def coordEquiv : sk ≃ₗ[ℂ] (Q → ℂ) where
  toFun X := ![X.val 0 1, X.val 0 2, X.val 1 2]
  invFun v :=
    ⟨skewCoord v,
      (skmem _).mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp [skewCoord])⟩
  left_inv X := by
    have h := (skmem _).mp X.property
    have h' (i j : Q) : X.val j i = -X.val i j := congrFun₂ h i j
    have d (i : Q) : X.val i i = 0 := by linear_combination (1 / 2 : ℂ) * h' i i
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [skewCoord, d, h' 0 1, h' 0 2, h' 1 2]
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

private lemma skdim : Module.finrank ℂ sk = 3 := by rw [coordEquiv.finrank_eq]; simp

private lemma orth (X : A) : (∀ k, ((M k)ᴴ * X).trace = 0) ↔ Xᵀ = -X := by
  constructor
  · intro h
    have extn (Y : A) (hy : Y ∈ Submodule.span ℂ (Set.range M)) : (Yᴴ * X).trace = 0 := by
      induction hy using Submodule.span_induction with
      | mem x hx => obtain ⟨k, rfl⟩ := hx; exact h k
      | zero => simp
      | add x y _ _ hx hy =>
        simp [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, hx, hy]
      | smul a x _ hx => simp [Matrix.conjTranspose_smul, Matrix.trace_smul, hx]
    ext i j; let T : A := Matrix.single i j 1 + Matrix.single j i 1
    have e := extn T (by
      rw [syspan, symem]; change Tᵀ = T
      simp [T, Matrix.transpose_add, add_comm])
    simp [T, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add,
      Matrix.trace_single_mul] at e
    change X j i = -X i j; linear_combination e
  · intro h k
    have hh : ((M k)ᴴ)ᵀ = (M k)ᴴ := by
      ext i j; change star (M k i j) = star (M k j i)
      rw [show M k i j = M k j i from congrFun₂ (mt k) j i]
    have e := Matrix.trace_transpose ((M k)ᴴ * X)
    rw [Matrix.transpose_mul, hh, h, Matrix.neg_mul, Matrix.trace_neg,
      Matrix.trace_mul_comm] at e
    linear_combination (-1 / 2 : ℂ) * e

private lemma singular (X : A) (h : Xᵀ = -X) : X.det = 0 := by
  have e := congrArg Matrix.det h; rw [Matrix.det_transpose, Matrix.det_neg] at e
  norm_num [Q] at e; linear_combination (1 / 2 : ℂ) * e

private lemma obstruction (x : Ket (Q × Q))
    (h : ∀ k, Braket.dot (basisKet k : Bra (Q × Q)) x = 0) :
    (vecToMat x.vec).det = 0 ∧
      (Real.sqrt 3 : ℂ) • vecToMat x.vec ∉ Matrix.unitaryGroup Q ℂ ∧
        (MState.pure x).traceRight ≠ MState.uniform := by
  let X := vecToMat x.vec
  have hz : X.det = 0 :=
    singular X ((orth X).mp (fun k ↦ by simpa only [ip, vmat] using h k))
  refine ⟨hz, ?_, ?_⟩
  · intro hu; have e := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.mp hu)
    change (((Real.sqrt 3 : ℂ) • X) * _).det = _ at e; simp [Matrix.det_mul, hz] at e
  · intro hu; have e := congrArg MState.m hu; rw [pureA, uniform] at e
    change X * Xᴴ = (1 / 3 : ℂ) • 1 at e; have hd := congrArg Matrix.det e
    norm_num [Matrix.det_mul, Matrix.det_smul, Q, hz] at hd

/-- **Hilbert–Schmidt complement of the icosahedral family.** This space consists of the
complex qutrit amplitude matrices $X$ for which $\operatorname{tr}(M_i^* X)=0$ for all six
icosahedral matrices $M_i$. The pairing conjugates the first matrix, not the second.

Source: S. Bravyi and J. A. Smolin, *Unextendible maximally entangled bases*, Phys. Rev. A 84
(2011), no. 4, 042306, [DOI](https://doi.org/10.1103/PhysRevA.84.042306), read in
[arXiv:0911.4090v2](https://arxiv.org/pdf/0911.4090v2#page=2),
Example 1, (5)–(6) and the following paragraph, p. 2. -/
def orthogonalMatrices : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) where
  carrier := {X | ∀ i, ((vecToMat (basisKet i).vec)ᴴ * X).trace = 0}
  zero_mem' := by simp
  add_mem' := by intro X Y hx hy k; rw [Matrix.mul_add, Matrix.trace_add, hx k, hy k, add_zero]
  smul_mem' := by intro c X hx k; rw [Matrix.mul_smul, Matrix.trace_smul, hx k, smul_zero]

private lemma annsk : orthogonalMatrices = sk := by ext X; exact (orth X).trans (skmem X).symm

/-- **Three-dimensional skew-symmetric complement.** A complex $3\times3$ matrix is
Hilbert–Schmidt orthogonal to all six icosahedral amplitude matrices exactly when
$X^{\mathsf T}=-X$. This space has complex dimension three. It uses ordinary skew-symmetry,
not the skew-Hermitian condition $X^*=-X$.

Source: S. Bravyi and J. A. Smolin, *Unextendible maximally entangled bases*, Phys. Rev. A 84
(2011), no. 4, 042306, [DOI](https://doi.org/10.1103/PhysRevA.84.042306), read in
[arXiv:0911.4090v2](https://arxiv.org/pdf/0911.4090v2#page=2),
Example 1, (5)–(6) and the following paragraph, p. 2. -/
theorem skew_complement : Module.finrank ℂ orthogonalMatrices = 3 ∧
    ∀ X : Matrix (Fin 3) (Fin 3) ℂ, X ∈ orthogonalMatrices ↔ Xᵀ = -X := by
  refine ⟨?_, orth⟩
  rw [annsk, skdim]

/-- **No maximally entangled ket in the complement.** If a normalized pure two-qutrit
state is orthogonal to each of the six icosahedral states, its amplitude matrix is singular,
and scaling it by $\sqrt3$ cannot give a unitary. The first qutrit's reduced density is not
$I/3$, so the state is not maximally entangled.

Source: S. Bravyi and J. A. Smolin, *Unextendible maximally entangled bases*, Phys. Rev. A 84
(2011), no. 4, 042306, [DOI](https://doi.org/10.1103/PhysRevA.84.042306), read in
[arXiv:0911.4090v2](https://arxiv.org/pdf/0911.4090v2#page=2),
Example 1, (5)–(6) and the following paragraph, p. 2. -/
theorem no_maximally_entangled (x : Ket (Fin 3 × Fin 3))
    (h : ∀ i, Braket.dot (basisKet i : Bra (Fin 3 × Fin 3)) x = 0) :
    (vecToMat x.vec).det = 0 ∧
    (Real.sqrt 3 : ℂ) • vecToMat x.vec ∉ Matrix.unitaryGroup (Fin 3) ℂ ∧
    (MState.pure x).traceRight ≠ MState.uniform := obstruction x h

end IcosahedralQutrit
