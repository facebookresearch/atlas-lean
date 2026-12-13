/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Entropy.VonNeumann
public import QuantumInfo.ForMathlib.Isometry
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.FinCases

/-!
# Four pure qubit states that cannot be masked

## i. Overview

An isometry masks a family of pure inputs in two output registers if neither reduced density
state depends on which input was chosen. The joint state need not be constant. Four qubit
inputs suffice to rule out such an isometry: the two computational basis states, the real
superposition $|+\rangle$, and the superposition $|+i\rangle$ with relative phase $i$.

Write $M,N$ for the two rectangular amplitude matrices of the encoded basis states. The
second marginals give $M^*M=N^*N$. The two superpositions, together with equality of the first
basis-state marginals, give $MN^*=0$. Consequently $(MM^*)^2=M(N^*N)M^*=0$. Since $MM^*$ is
Hermitian it must vanish, contradicting its trace one. The argument does not assume that the
two output registers have the same dimension or that either reduced density matrix is invertible.

The copying isometry $|j\rangle\mapsto|jj\rangle$ gives a positive example: it hides all
relative phases within a family with fixed basis probabilities. Both marginals are the diagonal
matrix of those probabilities, so no set with varying probabilities is masked by this isometry.
The statements concern pure isometric encodings, not noisy channels that discard information.

## ii. Key results

* `QuantumMasking.no_four_state_masker` gives a four-input obstruction for finite complex outputs.
* `QuantumMasking.no_universal_masker` rules out masking every pure state of a qubit.
* `QuantumMasking.copy_marginals` computes both reductions of a copied input ket.
* `QuantumMasking.copy_masks_iff` characterizes the sets masked by that particular encoding.

## iii. Table of contents

* A. Pure encodings and masking
* B. The four-state obstruction
* C. Masking relative phases with the copying isometry

## iv. References

K. Modi, A. K. Pati, A. Sen(De) and U. Sen, *Masking Quantum Information Is Impossible*, Phys.
Rev. Lett. 120 (2018), 230501, [DOI](https://doi.org/10.1103/PhysRevLett.120.230501), read in
[arXiv:1608.01695v3](https://arxiv.org/pdf/1608.01695v3), Definition 1, (1)–(6) and Theorem 2,
p. 2; Theorems 3–4, (15)–(22) and the fixed-moduli paragraph, p. 3.
-/

@[expose] public section

noncomputable section

open Matrix Complex Finset
open scoped Matrix ComplexOrder

namespace QuantumMasking

/-! ## A. Pure encodings and masking -/

/-- Labels of the qubit computational basis. -/
private abbrev Q :=
  Fin 2

private lemma normc {d : Type*} [Fintype d] (v : d → ℂ) :
    star v ⬝ᵥ v = (∑ i, ‖v i‖ ^ 2 : ℝ) := by
  push_cast
  simp only [dotProduct, Pi.star_apply]; apply sum_congr rfl; intro i _
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self]
  rfl

/-- **Isometric encoding of a pure state.** An isometry $V$ between finite complex registers
sends the normalized amplitude vector $x$ to the normalized vector $Vx$. A bipartite output
register includes the case of a unitary acting on an input and a fixed pure ancillary state.

Source: K. Modi, A. K. Pati, A. Sen(De) and U. Sen, *Masking Quantum Information Is Impossible*,
Phys. Rev. Lett. 120 (2018), 230501, [DOI](https://doi.org/10.1103/PhysRevLett.120.230501), read in
[arXiv:1608.01695v3, Definition 1 and (1)–(2), p. 2](https://arxiv.org/pdf/1608.01695v3#page=2).
This rectangular-isometry formulation is defined here. -/
def encodedKet {d e : Type*} [Fintype d] [Fintype e] [DecidableEq d]
    (V : Matrix e d ℂ) (hV : V.Isometry) (x : Ket d) : Ket e where
  vec := V *ᵥ x.vec
  normalized' := by
    have h : star (V *ᵥ x.vec) ⬝ᵥ (V *ᵥ x.vec) = star x.vec ⬝ᵥ x.vec := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        show Vᴴ * V = 1 from hV, Matrix.one_mulVec]
    rw [normc, normc] at h; exact (Complex.ofReal_injective h).trans x.normalized'

/-- **Masking on a set of pure states.** For finite complex registers, a bipartite isometry
masks $S$ when each pair of inputs in $S$ has equal reduced states on the first output and
equal reduced states on the second. This is pairwise constancy, so it applies also to an empty
set or a singleton. Equality between the two registers' marginals is not required.

Source: K. Modi, A. K. Pati, A. Sen(De) and U. Sen, *Masking Quantum Information Is Impossible*,
Phys. Rev. Lett. 120 (2018), 230501, [DOI](https://doi.org/10.1103/PhysRevLett.120.230501), read in
[arXiv:1608.01695v3, Definition 1 and (1)–(2), p. 2](https://arxiv.org/pdf/1608.01695v3#page=2). -/
def Masks {A B d : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype d] [DecidableEq d] (V : Matrix (A × B) d ℂ) (hV : V.Isometry)
    (S : Set (Ket d)) : Prop :=
  ∀ x ∈ S,
    ∀ y ∈ S,
      (MState.pure (encodedKet V hV x)).traceRight =
          (MState.pure (encodedKet V hV y)).traceRight ∧
        (MState.pure (encodedKet V hV x)).traceLeft =
          (MState.pure (encodedKet V hV y)).traceLeft

/-! ## B. The four-state obstruction -/

/-- Common amplitude magnitude of the balanced test states. -/
private def c : ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private lemma cc : c * c = 1 / 2 := by
  rw [c, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma sc : star c = c := by simp [c]

/-- Normalized balanced superposition with the indicated relative phase. -/
private def equator (t : ℂ) (ht : ‖t‖ = 1) : Ket Q where
  vec i := c * (if i = 0 then 1 else t)
  normalized' := by norm_num [c, ht, Fin.sum_univ_two, inv_pow, Real.sq_sqrt]

private lemma equate (t : ℂ) (ht : ‖t‖ = 1) :
    Ket.normalize ![(1 : ℂ), t] (by exact ⟨0, by simp⟩) = equator t ht := by
  apply Ket.ext; intro i
  fin_cases i <;>
    norm_num [Ket.normalize, Ket.apply, equator, Fin.sum_univ_two, ht, c, div_eq_mul_inv,
      mul_comm]

/-- **Four qubit inputs for the masking test.** Use $|0\rangle$, $|1\rangle$,
$|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$ and $|+i\rangle=(|0\rangle+i|1\rangle)/\sqrt2$.
The real and imaginary superpositions test different components of the reduced cross term.

Source: K. Modi, A. K. Pati, A. Sen(De) and U. Sen, *Masking Quantum Information Is Impossible*,
Phys. Rev. Lett. 120 (2018), 230501, [DOI](https://doi.org/10.1103/PhysRevLett.120.230501), read in
[arXiv:1608.01695v3, Theorem 2 and (3)–(6), p. 2](https://arxiv.org/pdf/1608.01695v3#page=2).
This four-state witness is defined here. -/
def fourInputs : Set (Ket (Fin 2)) :=
  {Ket.basis 0, Ket.basis 1, Ket.normalize ![(1 : ℂ), 1] (by exact ⟨0, by simp⟩),
    Ket.normalize ![(1 : ℂ), I] (by exact ⟨0, by simp⟩)}

/-- The four witness kets in a form convenient for amplitude calculations. -/
private def four : Set (Ket Q) :=
  {Ket.basis 0, Ket.basis 1, equator 1 (by simp), equator I (by simp)}

/-- One isometry column reshaped as a rectangular matrix of bipartite amplitudes. -/
private def col {A B : Type*} (V : Matrix (A × B) Q ℂ) (k : Q) : Matrix A B ℂ :=
  .of fun i j ↦ V (i, j) k

private lemma basisMat {A B : Type*} [Fintype A] [Fintype B] (V : Matrix (A × B) Q ℂ)
    (hV : V.Isometry) (i : Q) : vecToMat (encodedKet V hV (Ket.basis i)).vec = col V i := by
  ext a b; simp [encodedKet, vecToMat, col, Matrix.mulVec, dotProduct, Ket.basis, mul_ite]

private lemma superMat {A B : Type*} [Fintype A] [Fintype B] (V : Matrix (A × B) Q ℂ)
    (hV : V.Isometry) (t : ℂ) (ht : ‖t‖ = 1) :
    vecToMat (encodedKet V hV (equator t ht)).vec = c • (col V 0 + t • col V 1) := by
  ext i j
  change
    (∑ k : Q, V (i, j) k * (c * (if k = 0 then 1 else t))) =
      c * (V (i, j) 0 + t * V (i, j) 1)
  simp [Fin.sum_univ_two]; ring

private lemma rA {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (x : Ket (A × B)) :
    (MState.pure x).traceRight.m = vecToMat x.vec * (vecToMat x.vec)ᴴ := by ext i j; rfl

private lemma rB {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (x : Ket (A × B)) :
    (MState.pure x).traceLeft.m = ((vecToMat x.vec)ᴴ * vecToMat x.vec)ᵀ := by
  rw [show (MState.pure x).traceLeft.m = (vecToMat x.vec)ᵀ * (vecToMat x.vec).map star
      from traceLeft_eq_transpose_mul_conj x,
    Matrix.transpose_mul]
  rfl

private lemma expand {A B : Type*} [Fintype B] (M N : Matrix A B ℂ) (t : ℂ)
    (ht : star t * t = 1) :
    (c • (M + t • N)) * (c • (M + t • N))ᴴ =
      (1 / 2 : ℂ) • (M * Mᴴ + N * Nᴴ + star t • (M * Nᴴ) + t • (N * Mᴴ)) := by
  rw [Matrix.conjTranspose_smul, sc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, cc]
  apply congrArg (fun r : Matrix A A ℂ ↦ (1 / 2 : ℂ) • r)
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.mul_add,
    Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, ht, one_smul]
  abel

private lemma vanish {A B : Type*} [Fintype B] (M N : Matrix A B ℂ)
    (h0 : M * Mᴴ = N * Nᴴ)
    (h : ∀ t : ℂ, t = 1 ∨ t = I → (c • (M + t • N)) * (c • (M + t • N))ᴴ = M * Mᴴ) :
    M * Nᴴ = 0 := by
  have h1 := h 1 (Or.inl rfl); have hi := h I (Or.inr rfl)
  rw [expand _ _ _ (by simp), ← h0, star_one, one_smul] at h1
  rw [expand _ _ _ (by simp), ← h0] at hi
  ext i j; have f := congrFun₂ h1 i j; have g := congrFun₂ hi i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Complex.star_def,
    Complex.conj_I] at f g
  change (M * Nᴴ) i j = 0
  linear_combination (norm := (ring_nf; norm_num)) f + I * g

/-- **Four-state no-masking theorem.** No isometry from one qubit to a pair of finite
complex registers can keep both output marginals independent of the input even on the four
states $|0\rangle, |1\rangle, |+\rangle, |+i\rangle$. The output register dimensions may differ.

Source: K. Modi, A. K. Pati, A. Sen(De) and U. Sen, *Masking Quantum Information Is Impossible*,
Phys. Rev. Lett. 120 (2018), 230501, [DOI](https://doi.org/10.1103/PhysRevLett.120.230501), read in
[arXiv:1608.01695v3, Theorem 2 and (3)–(6), p. 2](https://arxiv.org/pdf/1608.01695v3#page=2).
The four-state witness and rectangular Gram-matrix proof are derived here. -/
theorem no_four_state_masker {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (V : Matrix (A × B) (Fin 2) ℂ) (hV : V.Isometry) : ¬Masks V hV fourInputs := by
  rw [show fourInputs = four by
    unfold fourInputs four; rw [equate 1 (by simp), equate I (by simp)]]
  intro hm
  let M := col V 0; let N := col V 1
  have h0 : Ket.basis (0 : Q) ∈ four := by simp [four]
  have h1 : Ket.basis (1 : Q) ∈ four := by simp [four]
  obtain ⟨eA, eB⟩ := hm _ h0 _ h1
  have ga := congrArg MState.m eA; have gb := congrArg MState.m eB
  simp only [rA, basisMat] at ga; simp only [rB, basisMat] at gb
  have g : Mᴴ * M = Nᴴ * N := Matrix.transpose_injective gb
  -- The real and imaginary probes force the cross term in the first marginal to vanish.
  have hz : M * Nᴴ = 0 := by
    apply vanish M N ga
    intro t ht; rcases ht with rfl | rfl
    · have hh := congrArg MState.m (hm (equator 1 (by simp)) (by simp [four]) _ h0).1
      simpa only [rA, superMat, basisMat] using hh
    · have hh := congrArg MState.m (hm (equator I (by simp)) (by simp [four]) _ h0).1
      simpa only [rA, superMat, basisMat] using hh
  -- The second marginal equates the two right Gram matrices.
  have sq : (M * Mᴴ) * (M * Mᴴ) = 0 :=
    calc
      _ = M * (Mᴴ * M) * Mᴴ := by simp [Matrix.mul_assoc]
      _ = (M * Nᴴ) * (N * Mᴴ) := by rw [g]; simp [Matrix.mul_assoc]
      _ = 0 := by rw [hz, Matrix.zero_mul]
  have hH : (M * Mᴴ)ᴴ = M * Mᴴ := by simp [Matrix.conjTranspose_mul]
  have zz : M * Mᴴ = 0 :=
    Matrix.conjTranspose_mul_self_eq_zero.mp (hH.symm ▸ sq : (M * Mᴴ)ᴴ * (M * Mᴴ) = 0)
  have tr := ((MState.pure (encodedKet V hV (Ket.basis (0 : Q)))).traceRight).tr'
  rw [rA, basisMat] at tr; change (M * Mᴴ).trace = 1 at tr
  rw [zz, Matrix.trace_zero] at tr; exact zero_ne_one tr

/-- **No universal pure-state masker for a qubit.** For any fixed isometry from one qubit
into two finite complex registers, at least one of the two reduced states varies with the
input. The conclusion concerns isometric encodings into joint pure states.

Source: K. Modi, A. K. Pati, A. Sen(De) and U. Sen, *Masking Quantum Information Is Impossible*,
Phys. Rev. Lett. 120 (2018), 230501, [DOI](https://doi.org/10.1103/PhysRevLett.120.230501), read in
[arXiv:1608.01695v3, Theorem 2 and (3)–(6), p. 2](https://arxiv.org/pdf/1608.01695v3#page=2).
See also Theorem 3 and (15)–(20), p. 3. -/
theorem no_universal_masker {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (V : Matrix (A × B) (Fin 2) ℂ) (hV : V.Isometry) : ¬Masks V hV Set.univ := by
  intro h; apply no_four_state_masker V hV; intro x _ y _
  exact h x (Set.mem_univ x) y (Set.mem_univ y)

/-! ## C. Masking relative phases with the copying isometry -/

/-- **Computational-basis copying map.** On a finite register this linear map takes each
basis ket $|j\rangle$ to $|jj\rangle$. Thus an input with amplitudes $x_j$ has output
$\sum_j x_j|jj\rangle$, not two independent copies of the input.

Source: K. Modi, A. K. Pati, A. Sen(De) and U. Sen, *Masking Quantum Information Is Impossible*,
Phys. Rev. Lett. 120 (2018), 230501, [DOI](https://doi.org/10.1103/PhysRevLett.120.230501), read in
[arXiv:1608.01695v3, Theorem 4 and (21)–(22), p. 3](https://arxiv.org/pdf/1608.01695v3#page=3). -/
def copyingMap (d : Type*) [DecidableEq d] : Matrix (d × d) d ℂ :=
  .of fun p j ↦ if p = (j, j) then 1 else 0

/-- **The copying map is isometric.** On a finite register, the linear encoding
$|j\rangle\mapsto|jj\rangle$ preserves inner products. Its matrix $C$ satisfies $C^*C=I$.

Source: K. Modi, A. K. Pati, A. Sen(De) and U. Sen, *Masking Quantum Information Is Impossible*,
Phys. Rev. Lett. 120 (2018), 230501, [DOI](https://doi.org/10.1103/PhysRevLett.120.230501), read in
[arXiv:1608.01695v3, Theorem 4 and (21)–(22), p. 3](https://arxiv.org/pdf/1608.01695v3#page=3).
This matrix identity is proved here. -/
lemma copying_isometry (d : Type*) [Fintype d] [DecidableEq d] : (copyingMap d).Isometry := by
  change (copyingMap d)ᴴ * copyingMap d = 1; ext i j
  simp [Matrix.mul_apply, copyingMap, Matrix.conjTranspose_apply, Matrix.one_apply, mul_ite,
    eq_comm]

private lemma copied {d : Type*} [Fintype d] [DecidableEq d] (x : Ket d) :
    vecToMat (encodedKet (copyingMap d) (copying_isometry d) x).vec = Matrix.diagonal x.vec := by
  ext i j; change (∑ k : d, (if (i, j) = (k, k) then (1 : ℂ) else 0) * x k) = _
  by_cases h : i = j
  · subst j; simp [ite_mul, Ket.apply]
  · simp [h,
      show ∀ k : d, (i, j) ≠ (k, k) from fun k e ↦
          h ((congrArg Prod.fst e).trans (congrArg Prod.snd e).symm)]

/-- **Marginals of a copied pure state.** For amplitudes $x_j$ on any finite complex
register, tracing out either half of $\sum_j x_j|jj\rangle$ leaves the diagonal density
matrix with entries $|x_j|^2$. Neither marginal retains any relative phase.

Source: K. Modi, A. K. Pati, A. Sen(De) and U. Sen, *Masking Quantum Information Is Impossible*,
Phys. Rev. Lett. 120 (2018), 230501, [DOI](https://doi.org/10.1103/PhysRevLett.120.230501), read in
[arXiv:1608.01695v3, Theorem 4 and (21)–(22), p. 3](https://arxiv.org/pdf/1608.01695v3#page=3).
See the fixed-moduli family in the paragraph following Theorem 4. -/
theorem copy_marginals {d : Type*} [Fintype d] [DecidableEq d] (x : Ket d) :
    (MState.pure (encodedKet (copyingMap d) (copying_isometry d) x)).traceRight.m =
        Matrix.diagonal (fun j ↦ (Complex.normSq (x j) : ℂ)) ∧
      (MState.pure (encodedKet (copyingMap d) (copying_isometry d) x)).traceLeft.m =
        Matrix.diagonal (fun j ↦ (Complex.normSq (x j) : ℂ)) := by
  rw [rA, rB, copied]
  simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_transpose]
  constructor <;> congr 1 <;> funext j <;> rw [Complex.normSq_eq_conj_mul_self] <;>
    first
    | rfl
    | exact mul_comm _ _

/-- **Exact criterion for this copying masker.** The copying isometry masks a set $S$ of
pure states on a finite register if and only if every pair of inputs in $S$ has identical
computational-basis probabilities. Those probabilities may be nonuniform or zero. This
characterizes $S$ for the specified isometry, not for other encodings.

Source: K. Modi, A. K. Pati, A. Sen(De) and U. Sen, *Masking Quantum Information Is Impossible*,
Phys. Rev. Lett. 120 (2018), 230501, [DOI](https://doi.org/10.1103/PhysRevLett.120.230501), read in
[arXiv:1608.01695v3, Theorem 4 and (21)–(22), p. 3](https://arxiv.org/pdf/1608.01695v3#page=3).
The fixed-moduli family is stated after Theorem 4; the biconditional for an arbitrary
set of pure inputs is derived here. -/
theorem copy_masks_iff {d : Type*} [Fintype d] [DecidableEq d] (S : Set (Ket d)) :
    Masks (copyingMap d) (copying_isometry d) S ↔
      ∀ x ∈ S, ∀ y ∈ S, ∀ j, Complex.normSq (x j) = Complex.normSq (y j) := by
  constructor
  · intro h x hx y hy j; have hh := congrArg MState.m (h x hx y hy).1
    rw [(copy_marginals x).1, (copy_marginals y).1] at hh
    exact Complex.ofReal_injective (by simpa using congrFun₂ hh j j)
  · intro h x hx y hy
    have eq :
      (fun j ↦ (Complex.normSq (x j) : ℂ)) = (fun j ↦ (Complex.normSq (y j) : ℂ)) := by
      funext j; rw [h x hx y hy j]
    constructor <;> apply MState.ext_m
    · rw [(copy_marginals x).1, (copy_marginals y).1, eq]
    · rw [(copy_marginals x).2, (copy_marginals y).2, eq]

end QuantumMasking
