/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix representations on Hilbert bases and Schrödinger–Heisenberg picture equivalence

Given a Hilbert basis `(b i)_{i : ι}` of a complex Hilbert space `H`, every bounded linear
operator `A : H →L[ℂ] H` is faithfully represented by its infinite matrix
`M_{m,n} = ⟪b m, A (b n)⟫_ℂ`, with operator application given by summable matrix–vector
multiplication, composition by summable matrix multiplication, adjoints by conjugate
transposition, and self-adjointness by Hermitian symmetry. Unitary transport via
`b.repr : H ≃ₗᵢ[ℂ] ℓ²(ι, ℂ)` gives the isometric `⋆`-algebra isomorphism
`b.repr.conjStarAlgEquiv : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ))`.

For a one-parameter unitary group `U : ℝ → (H ≃ₗᵢ[ℂ] H)`, Schrödinger-picture state evolution
`ψ(t) = U(t) ψ` and Heisenberg-picture observable evolution `A_H(t) = U(t)⁻¹ A U(t)` yield
identical expectation values, transition amplitudes, Born probabilities, and commutator algebra
at every time `t`. For a diagonal unitary group `U_E(t) c_n = e^{-i E_n t / ℏ} c_n` on
`ℓ²(ι, ℂ)`, we establish strong continuity, the time-dependent Schrödinger equation on the
maximal energy domain `{c ∈ ℓ²(ι, ℂ) | (E_n c_n) ∈ ℓ²(ι, ℂ)}`, Heisenberg's Ritz frequency law
`(A_H(t))_{m,n} = e^{i (E_m - E_n) t / ℏ} A_{m,n}`, and Heisenberg's matrix equation of motion.

## References

- J. von Neumann, *Mathematische Grundlagen der Quantenmechanik*, Springer (1932),
  Chapters I–III.
- M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Chapters II and VI.
- B. C. Hall, *Quantum Theory for Mathematicians*, Springer (2013), Chapters 3 and 9.
-/

@[expose] public section

open Filter Topology InnerProductSpace ContinuousLinearMap
open scoped ComplexConjugate ENNReal InnerProductSpace lp

namespace MathlibExt.Analysis.InnerProductSpace.HilbertBasisMatrix

section MatrixRepresentation


/-- **Matrix entry of a bounded operator in a Hilbert basis.** Let $H$ be a complex inner product
space, $(b_i)_{i \in \iota}$ a Hilbert basis of $H$, and $A : H \to H$ a bounded linear operator.
The $(m, n)$ matrix element of $A$ with respect to $b$ is
$$
M_b(A)_{m,n} = \langle b_m, A b_n \rangle,
$$
where the inner product is conjugate-linear in the first argument and linear in the second. -/
noncomputable def matrixEntry {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) (m n : ι) : ℂ :=
  ⟪b m, A (b n)⟫_ℂ

/-- **Additivity of matrix entries.** For a Hilbert basis $(b_i)_{i \in \iota}$ of a complex inner
product space $H$ and bounded linear operators $A, B : H \to H$,
$M_b(A + B)_{m,n} = M_b(A)_{m,n} + M_b(B)_{m,n}$ for all $m, n \in \iota$. -/
@[simp]
theorem matrixEntry_add {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (A B : H →L[ℂ] H) (m n : ι) :
    matrixEntry b (A + B) m n = matrixEntry b A m n + matrixEntry b B m n := by
  simp [matrixEntry, inner_add_right]

/-- **Scalar homogeneity of matrix entries.** For a Hilbert basis $(b_i)_{i \in \iota}$ of a
complex inner product space $H$, a scalar $c \in \mathbb{C}$, and a bounded linear operator
$A : H \to H$, $M_b(c A)_{m,n} = c \, M_b(A)_{m,n}$ for all $m, n \in \iota$. -/
@[simp]
theorem matrixEntry_smul {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (c : ℂ) (A : H →L[ℂ] H) (m n : ι) :
    matrixEntry b (c • A) m n = c * matrixEntry b A m n := by
  simp [matrixEntry, inner_smul_right]

/-- **Matrix entries of the identity operator.** For a Hilbert basis $(b_i)_{i \in \iota}$ of a
complex inner product space $H$ with decidable equality on $\iota$, the identity operator has
Kronecker-delta matrix entries $M_b(\mathrm{id})_{m,n} = \delta_{m,n}$. -/
@[simp]
theorem matrixEntry_id {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [DecidableEq ι]
    (b : HilbertBasis ι ℂ H) (m n : ι) :
    matrixEntry b (ContinuousLinearMap.id ℂ H) m n = if m = n then 1 else 0 := by
  simpa [matrixEntry] using orthonormal_iff_ite.mp b.orthonormal m n

/-- **Matrix-vector multiplication for bounded operators (summability form).** Let $H$ be a
complex inner product space with Hilbert basis $(b_i)_{i \in \iota}$ and let $A : H \to H$ be a
bounded linear operator. For every $\psi \in H$ and $m \in \iota$, the family
$n \mapsto M_b(A)_{m,n} \, (b.\mathrm{repr}\,\psi)_n$ is unconditionally summable with sum
$(b.\mathrm{repr}(A\psi))_m = \langle b_m, A\psi \rangle$. -/
theorem hasSum_matrixEntry_mul_repr {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H)
    (ψ : H) (m : ι) :
    HasSum (fun n => matrixEntry b A m n * b.repr ψ n) (b.repr (A ψ) m) := by
  have h1 : HasSum (fun n => b.repr ψ n • A (b n)) (A ψ) := by
    have h := (b.hasSum_repr ψ).mapL A
    simpa only [map_smul] using h
  have h2 := h1.mapL (innerSL ℂ (b m))
  rw [innerSL_apply_apply, ← b.repr_apply_apply (A ψ) m] at h2
  refine h2.congr_fun fun n => ?_
  rw [innerSL_apply_apply, inner_smul_right, mul_comm, matrixEntry]

/-- **Matrix-vector multiplication for bounded operators.** For a Hilbert basis
$(b_i)_{i \in \iota}$ of a complex inner product space $H$, a bounded linear operator
$A : H \to H$, a vector $\psi \in H$, and an index $m \in \iota$,
$$
(b.\mathrm{repr}(A\psi))_m = \sum_{n \in \iota} M_b(A)_{m,n} \, (b.\mathrm{repr}\,\psi)_n.
$$ -/
theorem repr_apply_eq_tsum_matrixEntry {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H)
    (ψ : H) (m : ι) :
    b.repr (A ψ) m = ∑' n, matrixEntry b A m n * b.repr ψ n :=
  (hasSum_matrixEntry_mul_repr b A ψ m).tsum_eq.symm

/-- **Matrix multiplication for operator composition (summability form).** Let $H$ be a complex
inner product space with Hilbert basis $(b_i)_{i \in \iota}$, and let $A, B : H \to H$ be bounded
linear operators. For all $m, n \in \iota$, the family
$k \mapsto M_b(A)_{m,k} \, M_b(B)_{k,n}$ is unconditionally summable with sum
$M_b(A \circ B)_{m,n}$. -/
theorem hasSum_matrixEntry_comp {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (A B : H →L[ℂ] H) (m n : ι) :
    HasSum (fun k => matrixEntry b A m k * matrixEntry b B k n)
      (matrixEntry b (A.comp B) m n) := by
  have h := hasSum_matrixEntry_mul_repr b A (B (b n)) m
  rw [b.repr_apply_apply] at h
  refine h.congr_fun fun k => ?_
  rw [b.repr_apply_apply]
  rfl

/-- **Matrix multiplication for operator composition.** For a Hilbert basis $(b_i)_{i \in \iota}$
of a complex inner product space $H$ and bounded linear operators $A, B : H \to H$,
$$
M_b(A \circ B)_{m,n} = \sum_{k \in \iota} M_b(A)_{m,k} \, M_b(B)_{k,n}
$$
for all $m, n \in \iota$. -/
theorem matrixEntry_comp_eq_tsum {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (A B : H →L[ℂ] H) (m n : ι) :
    matrixEntry b (A.comp B) m n = ∑' k, matrixEntry b A m k * matrixEntry b B k n :=
  (hasSum_matrixEntry_comp b A B m n).tsum_eq.symm

/-- **Matrix commutator identity.** For a Hilbert basis $(b_i)_{i \in \iota}$ of a complex inner
product space $H$ and bounded linear operators $A, B : H \to H$,
$$
M_b(AB - BA)_{m,n} = \sum_{k \in \iota} \bigl(M_b(A)_{m,k} M_b(B)_{k,n}
  - M_b(B)_{m,k} M_b(A)_{k,n}\bigr)
$$
for all $m, n \in \iota$. -/
theorem matrixEntry_commutator_eq_tsum {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (A B : H →L[ℂ] H) (m n : ι) :
    matrixEntry b (A.comp B - B.comp A) m n =
      ∑' k, (matrixEntry b A m k * matrixEntry b B k n -
        matrixEntry b B m k * matrixEntry b A k n) := by
  have h1 := hasSum_matrixEntry_comp b A B m n
  have h2 := hasSum_matrixEntry_comp b B A m n
  have hsub : matrixEntry b (A.comp B - B.comp A) m n =
      matrixEntry b (A.comp B) m n - matrixEntry b (B.comp A) m n := by
    simp [matrixEntry, inner_sub_right]
  rw [hsub, (h1.sub h2).tsum_eq]

/-- **Faithfulness of the Hilbert-basis matrix representation.** Two bounded linear operators
$A, B : H \to H$ on a complex inner product space with Hilbert basis $(b_i)_{i \in \iota}$ are
equal if and only if they have the same matrix entries $M_b(A)_{m,n} = M_b(B)_{m,n}$ for all
$m, n \in \iota$. -/
theorem ext_matrixEntry_iff {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (A B : H →L[ℂ] H) :
    A = B ↔ ∀ m n, matrixEntry b A m n = matrixEntry b B m n := by
  constructor
  · rintro rfl _ _; rfl
  · intro h
    ext ψ
    apply b.repr.injective
    ext m
    rw [repr_apply_eq_tsum_matrixEntry b A ψ m, repr_apply_eq_tsum_matrixEntry b B ψ m]
    congr 1
    funext n
    rw [h m n]

/-- **Matrix entries of the Hilbert-space adjoint.** Let $H$ be a complex Hilbert space with
Hilbert basis $(b_i)_{i \in \iota}$ and let $A : H \to H$ be a bounded linear operator. The matrix
of the adjoint $A^\dagger$ is the conjugate transpose of the matrix of $A$:
$M_b(A^\dagger)_{m,n} = \overline{M_b(A)_{n,m}}$ for all $m, n \in \iota$. -/
@[simp]
theorem matrixEntry_adjoint {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H)
    (m n : ι) :
    matrixEntry b (ContinuousLinearMap.adjoint A) m n = starRingEnd ℂ (matrixEntry b A n m) := by
  rw [matrixEntry, matrixEntry, ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

/-- **Self-adjoint bounded operators correspond to Hermitian matrices.** Let $H$ be a complex
Hilbert space with Hilbert basis $(b_i)_{i \in \iota}$. A bounded linear operator $A : H \to H$ is
self-adjoint ($A^\dagger = A$) if and only if its matrix is Hermitian,
$M_b(A)_{m,n} = \overline{M_b(A)_{n,m}}$ for all $m, n \in \iota$. -/
theorem isSelfAdjoint_iff_matrixEntry_hermitian {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) :
    IsSelfAdjoint A ↔ ∀ m n, matrixEntry b A m n = starRingEnd ℂ (matrixEntry b A n m) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, ext_matrixEntry_iff b]
  simp only [matrixEntry_adjoint]
  constructor
  · intro h m n; exact (h m n).symm
  · intro h m n; exact (h m n).symm

/-- **Invariance of matrix entries under unitary transport to $\ell^2$.** Conjugating a bounded
operator $A : H \to H$ by the unitary representation
$b.\mathrm{repr} : H \simeq_{\ell i} \ell^2(\iota, \mathbb{C})$ yields an operator on
$\ell^2(\iota, \mathbb{C})$ with the exact same matrix entries in the standard basis of
$\ell^2(\iota, \mathbb{C})$. -/
theorem matrixEntry_conjStarAlgEquiv {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    (A : H →L[ℂ] H) (m n : ι) :
    matrixEntry (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (ℓ²(ι, ℂ))))
      (b.repr.conjStarAlgEquiv A) m n = matrixEntry b A m n := by
  classical
  let e : HilbertBasis ι ℂ (ℓ²(ι, ℂ)) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (ℓ²(ι, ℂ)))
  have he : ∀ k, e k = lp.single 2 k (1 : ℂ) := fun k =>
    (e.repr_symm_single k).symm
  rw [matrixEntry, he m, he n, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    b.repr_symm_single, ← b.repr_self m, b.repr.inner_map_map, matrixEntry]

/-- **Transition amplitudes and expectation values are preserved under `b.repr`.** For any
Hilbert basis $(b_i)_{i \in \iota}$ of a complex Hilbert space $H$, bounded operator
$A : H \to H$, and vectors $\phi, \psi \in H$,
$$
\langle b.\mathrm{repr}\,\phi,\,
  (b.\mathrm{repr} \circ A \circ b.\mathrm{repr}^{-1})(b.\mathrm{repr}\,\psi) \rangle_{\ell^2}
  = \langle \phi, A\psi \rangle_H.
$$ -/
theorem inner_conjStarAlgEquiv {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    (A : H →L[ℂ] H) (φ ψ : H) :
    ⟪b.repr φ, b.repr.conjStarAlgEquiv A (b.repr ψ)⟫_ℂ = ⟪φ, A ψ⟫_ℂ := by
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, b.repr.symm_apply_apply,
    b.repr.inner_map_map]

/-- **Operator-norm preservation under unitary transport to $\ell^2$.** Conjugation
$A \mapsto b.\mathrm{repr} \circ A \circ b.\mathrm{repr}^{-1}$ preserves the operator norm:
$\|b.\mathrm{repr}.\mathrm{conjStarAlgEquiv}\,A\| = \|A\|$. -/
theorem norm_conjStarAlgEquiv {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    (A : H →L[ℂ] H) :
    ‖b.repr.conjStarAlgEquiv A‖ = ‖A‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun c => ?_
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, b.repr.norm_map]
    calc ‖A (b.repr.symm c)‖ ≤ ‖A‖ * ‖b.repr.symm c‖ := A.le_opNorm _
      _ = ‖A‖ * ‖c‖ := by rw [b.repr.symm.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have h := (b.repr.conjStarAlgEquiv A).le_opNorm (b.repr x)
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, b.repr.symm_apply_apply,
      b.repr.norm_map, b.repr.norm_map] at h
    exact h

/-- **Squared transition amplitudes in a Hilbert basis match $\ell^2$ coordinate squared moduli.**
For any Hilbert basis $(b_i)_{i \in \iota}$ of a complex inner product space $H$, vector
$\psi \in H$, and index $k \in \iota$,
$\|\langle b_k, \psi \rangle\|^2 = \|(b.\mathrm{repr}\,\psi)_k\|^2$
(giving the Born outcome probability when $\|\psi\| = 1$). -/
theorem bornProb_eq_norm_repr_sq {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (ψ : H) (k : ι) :
    ‖⟪b k, ψ⟫_ℂ‖ ^ 2 = ‖b.repr ψ k‖ ^ 2 := by
  rw [b.repr_apply_apply]

end MatrixRepresentation

section SchrodingerHeisenbergPictures


/-- **Schrödinger-picture evolved state.** Given a family of unitary operators
$U : \mathbb{R} \to (H \simeq_{\ell i} H)$, the Schrödinger-picture state at time $t$ evolved
from $\psi \in H$ is $\psi_S(t) = U(t)\psi$. -/
def schrodingerState {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (t : ℝ) (ψ : H) : H :=
  U t ψ

/-- **Heisenberg-picture evolved observable.** Given a family of unitary operators
$U : \mathbb{R} \to (H \simeq_{\ell i} H)$ on a complex Hilbert space $H$, the Heisenberg-picture
operator at time $t$ corresponding to a bounded observable $A : H \to H$ is
$$
A_H(t) = U(t)^{-1} A U(t).
$$ -/
noncomputable def heisenbergOp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (t : ℝ)
    (A : H →L[ℂ] H) : H →L[ℂ] H :=
  (U t).symm.conjStarAlgEquiv A

/-- Pointwise evaluation of the Heisenberg-picture observable:
$A_H(t)\psi = U(t)^{-1} A (U(t)\psi)$. -/
@[simp]
theorem heisenbergOp_apply {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (t : ℝ)
    (A : H →L[ℂ] H) (ψ : H) :
    heisenbergOp U t A ψ = (U t).symm (A (U t ψ)) :=
  rfl

/-- **Equivalence of Schrödinger and Heisenberg transition amplitudes and expectation values.**
For any unitary family $U : \mathbb{R} \to (H \simeq_{\ell i} H)$ on a complex Hilbert space $H$,
bounded operator $A : H \to H$, states $\phi, \psi \in H$, and time $t \in \mathbb{R}$,
$$
\langle U(t)\phi,\, A (U(t)\psi) \rangle = \langle \phi,\, A_H(t)\psi \rangle.
$$
Taking $\phi = \psi$ gives exact agreement of expectation values in the two pictures at all
times. -/
theorem inner_schrodingerState_eq_heisenbergOp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (t : ℝ) (A : H →L[ℂ] H) (φ ψ : H) :
    ⟪schrodingerState U t φ, A (schrodingerState U t ψ)⟫_ℂ =
      ⟪φ, heisenbergOp U t A ψ⟫_ℂ := by
  rw [schrodingerState, schrodingerState, heisenbergOp_apply,
    ← (U t).inner_map_map φ, (U t).apply_symm_apply]

/-- **Equivalence of Schrödinger and Heisenberg squared transition amplitudes.** For any unitary
family $U : \mathbb{R} \to (H \simeq_{\ell i} H)$, vectors $\phi, \psi \in H$, and time $t$,
$$
|\langle \phi, U(t)\psi \rangle|^2 = |\langle U(t)^{-1}\phi, \psi \rangle|^2
$$
(giving identical Born transition probabilities when $\|\phi\| = \|\psi\| = 1$). -/
theorem bornProb_schrodinger_eq_heisenberg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (t : ℝ) (φ ψ : H) :
    ‖⟪φ, schrodingerState U t ψ⟫_ℂ‖ ^ 2 = ‖⟪(U t).symm φ, ψ⟫_ℂ‖ ^ 2 := by
  rw [schrodingerState, ← (U t).symm.inner_map_map, (U t).symm_apply_apply]

/-- **Heisenberg evolution preserves self-adjointness of bounded observables.** For any unitary
family $U$ on a complex Hilbert space $H$, time $t \in \mathbb{R}$, and $A : H \to H$,
$A_H(t)$ is self-adjoint if and only if $A$ is self-adjoint. -/
theorem isSelfAdjoint_heisenbergOp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (t : ℝ) (A : H →L[ℂ] H) :
    IsSelfAdjoint (heisenbergOp U t A) ↔ IsSelfAdjoint A := by
  unfold heisenbergOp
  constructor
  · intro h
    have h' : (U t).symm.conjStarAlgEquiv.symm (star ((U t).symm.conjStarAlgEquiv A)) =
        (U t).symm.conjStarAlgEquiv.symm ((U t).symm.conjStarAlgEquiv A) :=
      congrArg ((U t).symm.conjStarAlgEquiv.symm) h
    rw [map_star, StarAlgEquiv.symm_apply_apply] at h'
    exact h'
  · intro h
    simpa [IsSelfAdjoint, map_star] using congrArg ((U t).symm.conjStarAlgEquiv) h

/-- **Heisenberg evolution preserves commutators of bounded observables.** For any unitary family
$U$ on a complex Hilbert space $H$, bounded operators $A, B : H \to H$, and time $t \in \mathbb{R}$,
$$
(AB - BA)_H(t) = A_H(t) B_H(t) - B_H(t) A_H(t).
$$ -/
theorem heisenbergOp_commutator {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (t : ℝ) (A B : H →L[ℂ] H) :
    heisenbergOp U t (A.comp B - B.comp A) =
      (heisenbergOp U t A).comp (heisenbergOp U t B) -
        (heisenbergOp U t B).comp (heisenbergOp U t A) := by
  ext ψ
  simp [heisenbergOp_apply]

/-- **Heisenberg evolution at $t = 0$ is the identity** when $U(0) = \mathrm{id}$. -/
theorem heisenbergOp_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : ℝ → (H ≃ₗᵢ[ℂ] H))
    (h0 : ∀ v, U 0 v = v) (A : H →L[ℂ] H) :
    heisenbergOp U 0 A = A := by
  ext ψ
  have hsymm : ∀ v, (U 0).symm v = v := fun v => by
    apply (U 0).injective
    rw [(U 0).apply_symm_apply, h0]
  simp [heisenbergOp_apply, h0, hsymm]

/-- **Group composition law for Heisenberg evolution** when $U$ is a one-parameter group
($U(s + t) = U(s) \circ U(t)$): $A_H(s + t) = (A_H(s))_H(t)$. -/
theorem heisenbergOp_add {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : ℝ → (H ≃ₗᵢ[ℂ] H))
    (hadd : ∀ s t v, U (s + t) v = U s (U t v)) (s t : ℝ) (A : H →L[ℂ] H) :
    heisenbergOp U (s + t) A = heisenbergOp U t (heisenbergOp U s A) := by
  ext ψ
  have hsymm : ∀ v, (U (s + t)).symm v = (U t).symm ((U s).symm v) := fun v => by
    apply (U (s + t)).injective
    rw [(U (s + t)).apply_symm_apply, hadd, (U t).apply_symm_apply, (U s).apply_symm_apply]
  simp [heisenbergOp_apply, hadd, hsymm]

end SchrodingerHeisenbergPictures

section DiagonalUnitaryEvolution


/-- Phase factor $e^{-i E_n t / \hbar}$ for diagonal unitary evolution on
$\ell^2(\iota, \mathbb{C})$. -/
private noncomputable def phase (E : ℝ) (ℏ t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ) / (ℏ : ℂ))

private lemma norm_phase (E ℏ t : ℝ) : ‖phase E ℏ t‖ = 1 := by
  unfold phase
  have h : -Complex.I * (E : ℂ) * (t : ℂ) / (ℏ : ℂ) = (((-(E * t / ℏ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma phase_zero (E ℏ : ℝ) : phase E ℏ 0 = 1 := by
  simp [phase]

private lemma phase_add (E ℏ s t : ℝ) :
    phase E ℏ (s + t) = phase E ℏ s * phase E ℏ t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma phase_neg (E ℏ t : ℝ) :
    phase E ℏ (-t) = starRingEnd ℂ (phase E ℏ t) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp [mul_assoc, neg_mul]

/-- **Diagonal unitary time-evolution operator on $\ell^2(\iota, \mathbb{C})$.** Given real energy
eigenvalues $E : \iota \to \mathbb{R}$, a real parameter $\hbar$, and a time $t \in \mathbb{R}$,
`diagUnitary E ℏ t` is the unitary operator on $\ell^2(\iota, \mathbb{C})$ multiplying the $n$-th
coordinate by $e^{-i E_n t / \hbar}$. -/
noncomputable def diagUnitary {ι : Type*} (E : ι → ℝ) (ℏ t : ℝ) : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(ι, ℂ) where
  toFun c := ⟨fun n => Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ) / (ℏ : ℂ)) * c n, by
    refine c.2.mono' fun n => ?_
    have h1 : ‖Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ) / (ℏ : ℂ))‖ = 1 := by
      have h : -Complex.I * (E n : ℂ) * (t : ℂ) / (ℏ : ℂ) =
          (((-(E n * t / ℏ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, h1, one_mul]⟩
  invFun c := ⟨fun n => Complex.exp (-Complex.I * (E n : ℂ) * ((-t : ℝ) : ℂ) / (ℏ : ℂ)) * c n, by
    refine c.2.mono' fun n => ?_
    have h1 : ‖Complex.exp (-Complex.I * (E n : ℂ) * ((-t : ℝ) : ℂ) / (ℏ : ℂ))‖ = 1 := by
      have h : -Complex.I * (E n : ℂ) * ((-t : ℝ) : ℂ) / (ℏ : ℂ) =
          (((-(E n * (-t) / ℏ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, h1, one_mul]⟩
  map_add' c d := by
    ext n
    simp only [lp.coeFn_add, Pi.add_apply]
    ring
  map_smul' a c := by
    ext n
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv c := by
    ext n
    change Complex.exp _ * (Complex.exp _ * c n) = c n
    rw [← mul_assoc, ← Complex.exp_add]
    have h0 : -Complex.I * (E n : ℂ) * ((-t : ℝ) : ℂ) / (ℏ : ℂ) +
        -Complex.I * (E n : ℂ) * (t : ℂ) / (ℏ : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  right_inv c := by
    ext n
    change Complex.exp _ * (Complex.exp _ * c n) = c n
    rw [← mul_assoc, ← Complex.exp_add]
    have h0 : -Complex.I * (E n : ℂ) * (t : ℂ) / (ℏ : ℂ) +
        -Complex.I * (E n : ℂ) * ((-t : ℝ) : ℂ) / (ℏ : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  norm_map' c := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    congr 1
    refine tsum_congr fun n => ?_
    have h1 : ‖Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ) / (ℏ : ℂ))‖ = 1 := by
      have h : -Complex.I * (E n : ℂ) * (t : ℂ) / (ℏ : ℂ) =
          (((-(E n * t / ℏ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I]
    change ‖Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ) / (ℏ : ℂ)) * c n‖ ^
      (2 : ℝ≥0∞).toReal = ‖c n‖ ^ (2 : ℝ≥0∞).toReal
    rw [norm_mul, h1, one_mul]

/-- Coordinate formula for `diagUnitary`: $(U_E(t)c)_n = e^{-i E_n t / \hbar} c_n$. -/
@[simp]
theorem diagUnitary_apply {ι : Type*} (E : ι → ℝ) (ℏ t : ℝ) (c : ℓ²(ι, ℂ)) (n : ι) :
    diagUnitary E ℏ t c n = Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ) / (ℏ : ℂ)) * c n :=
  rfl

/-- Inverse of `diagUnitary`: $U_E(t)^{-1} = U_E(-t)$. -/
@[simp]
theorem diagUnitary_symm {ι : Type*} (E : ι → ℝ) (ℏ t : ℝ) :
    (diagUnitary E ℏ t).symm = diagUnitary E ℏ (-t) := by
  ext c n
  rfl

/-- Identity law for `diagUnitary`: $U_E(0) = \mathrm{id}$. -/
@[simp]
theorem diagUnitary_zero {ι : Type*} (E : ι → ℝ) (ℏ : ℝ) (c : ℓ²(ι, ℂ)) :
    diagUnitary E ℏ 0 c = c := by
  ext n
  simp [diagUnitary_apply]

/-- Group law for `diagUnitary`: $U_E(s + t) = U_E(s) \circ U_E(t)$. -/
theorem diagUnitary_add {ι : Type*} (E : ι → ℝ) (ℏ s t : ℝ) (c : ℓ²(ι, ℂ)) :
    diagUnitary E ℏ (s + t) c = diagUnitary E ℏ s (diagUnitary E ℏ t c) := by
  ext n
  change phase (E n) ℏ (s + t) * c n = phase (E n) ℏ s * (phase (E n) ℏ t * c n)
  rw [phase_add, mul_assoc]

/-- **Strong continuity of diagonal unitary evolution on $\ell^2(\iota, \mathbb{C})$.** For any
real eigenvalue family $E : \iota \to \mathbb{R}$, real $\hbar$, and fixed
$c \in \ell^2(\iota, \mathbb{C})$, the orbit $t \mapsto U_E(t) c$ is continuous from $\mathbb{R}$
to $\ell^2(\iota, \mathbb{C})$. -/
theorem continuous_diagUnitary {ι : Type*} (E : ι → ℝ) (ℏ : ℝ) (c : ℓ²(ι, ℂ)) :
    Continuous (fun t : ℝ => diagUnitary E ℏ t c) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hsum_c : Summable (fun n => 4 * ‖c n‖ ^ 2) := by
    have hc2 := c.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    simp only [h2, Real.rpow_two] at hc2
    exact hc2.mul_left 4
  have h_tendsto_tsum :
      Tendsto (fun t : ℝ => ∑' n : ι, ‖(phase (E n) ℏ t - phase (E n) ℏ t₀) * c n‖ ^ 2)
        (𝓝 t₀) (𝓝 (∑' _ : ι, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum_c (fun n => ?_) ?_
    · have hcont : Continuous (fun t : ℝ => ‖(phase (E n) ℏ t - phase (E n) ℏ t₀) * c n‖ ^ 2) := by
        unfold phase
        fun_prop
      simpa using (hcont.continuousAt (x := t₀)).tendsto
    · refine Eventually.of_forall fun t n => ?_
      have htri : ‖phase (E n) ℏ t - phase (E n) ℏ t₀‖ ≤ 2 := by
        calc ‖phase (E n) ℏ t - phase (E n) ℏ t₀‖
            ≤ ‖phase (E n) ℏ t‖ + ‖phase (E n) ℏ t₀‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [norm_phase, norm_phase]
          _ = 2 := by norm_num
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      have hsq : ‖phase (E n) ℏ t - phase (E n) ℏ t₀‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (phase (E n) ℏ t - phase (E n) ℏ t₀)]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  simp only [tsum_zero] at h_tendsto_tsum
  have hball := Metric.tendsto_nhds.mp h_tendsto_tsum (ε ^ 2) (sq_pos_of_pos hε)
  filter_upwards [hball] with t ht
  rw [dist_zero_right, Real.norm_of_nonneg (tsum_nonneg fun _ => sq_nonneg _)] at ht
  rw [dist_eq_norm]
  have hnorm_sq : ‖diagUnitary E ℏ t c - diagUnitary E ℏ t₀ c‖ ^ 2 =
      ∑' n : ι, ‖(phase (E n) ℏ t - phase (E n) ℏ t₀) * c n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum hp (diagUnitary E ℏ t c - diagUnitary E ℏ t₀ c)
    simp only [h2, Real.rpow_two] at h
    rw [h]
    refine tsum_congr fun n => ?_
    simp only [lp.coeFn_sub, Pi.sub_apply, diagUnitary_apply, phase]
    rw [← sub_mul]
  have hlt : ‖diagUnitary E ℏ t c - diagUnitary E ℏ t₀ c‖ ^ 2 < ε ^ 2 := hnorm_sq.symm ▸ ht
  nlinarith [norm_nonneg (diagUnitary E ℏ t c - diagUnitary E ℏ t₀ c)]

/-- Elementary chord bound for unit-circle exponentials: $\|e^{i\theta} - 1\| \le |\theta|$ for
every $\theta \in \mathbb{R}$. -/
private lemma norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  linarith

private lemma norm_phase_diff_quot_le (α h : ℝ) (hh : h ≠ 0) :
    ‖(Complex.exp (Complex.I * ((α * h : ℝ) : ℂ)) - 1) / (h : ℂ) - Complex.I * (α : ℂ)‖ ≤
      2 * |α| := by
  calc ‖(Complex.exp (Complex.I * ((α * h : ℝ) : ℂ)) - 1) / (h : ℂ) - Complex.I * (α : ℂ)‖
      ≤ ‖(Complex.exp (Complex.I * ((α * h : ℝ) : ℂ)) - 1) / (h : ℂ)‖ +
          ‖Complex.I * (α : ℂ)‖ := norm_sub_le _ _
    _ = ‖Complex.exp (Complex.I * ((α * h : ℝ) : ℂ)) - 1‖ / |h| + |α| := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |α * h| / |h| + |α| := by
        gcongr
        exact norm_exp_I_mul_sub_one_le (α * h)
    _ = 2 * |α| := by
        rw [abs_mul, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hh)]
        ring

/-- **Time-dependent Schrödinger equation for diagonal unitary evolution on
$\ell^2(\iota, \mathbb{C})$.** Let $E : \iota \to \mathbb{R}$ be real energy eigenvalues,
$\hbar \ne 0$, and let $c \in \ell^2(\iota, \mathbb{C})$ lie in the maximal energy domain, i.e.
$n \mapsto E_n c_n$ belongs to $\ell^2(\iota, \mathbb{C})$. Then for every $t \in \mathbb{R}$,
the evolved state $U_E(t) c$ is differentiable with respect to $t$ and satisfies
$$
\frac{d}{dt}\bigl(U_E(t) c\bigr) = -\frac{i}{\hbar} H_E \bigl(U_E(t) c\bigr),
$$
where $(H_E (U_E(t) c))_n = E_n (U_E(t) c)_n$. -/
theorem hasDerivAt_diagUnitary {ι : Type*} (E : ι → ℝ) {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    (c : ℓ²(ι, ℂ)) (hE : Memℓp (fun n => (E n : ℂ) * c n) 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => diagUnitary E ℏ s c)
      ((-Complex.I / (ℏ : ℂ)) •
        (⟨fun n => (E n : ℂ) * diagUnitary E ℏ t c n, by
          refine hE.mono' fun n => ?_
          rw [diagUnitary_apply, norm_mul, norm_mul]
          have hp1 : ‖Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ) / (ℏ : ℂ))‖ = 1 :=
            norm_phase (E n) ℏ t
          rw [hp1, one_mul, ← norm_mul]⟩ :
          ℓ²(ι, ℂ))) t := by
  let derivVec : ℓ²(ι, ℂ) := (-Complex.I / (ℏ : ℂ)) •
    ⟨fun n => (E n : ℂ) * diagUnitary E ℏ t c n, by
      refine hE.mono' fun n => ?_
      rw [diagUnitary_apply, norm_mul, norm_mul]
      have hp1 : ‖Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ) / (ℏ : ℂ))‖ = 1 :=
        norm_phase (E n) ℏ t
      rw [hp1, one_mul, ← norm_mul]⟩
  rw [hasDerivAt_iff_tendsto_slope]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum_bound : Summable (fun n : ι => (4 / ℏ ^ 2) * ‖(E n : ℂ) * c n‖ ^ 2) := by
    have hE2 := hE.summable hp
    simp only [h2, Real.rpow_two] at hE2
    exact hE2.mul_left (4 / ℏ ^ 2)
  have h_term_eq : ∀ s : ℝ, s ≠ t →
      ‖slope (fun s : ℝ => diagUnitary E ℏ s c) t s - derivVec‖ ^ 2 =
        ∑' n : ι, ‖((phase (E n) ℏ (s - t) - 1) / ((s - t : ℝ) : ℂ) -
          Complex.I * ((-E n / ℏ : ℝ) : ℂ)) * (phase (E n) ℏ t * c n)‖ ^ 2 := by
    intro s hst
    have hst' : s - t ≠ 0 := sub_ne_zero.mpr hst
    have h := lp.norm_rpow_eq_tsum hp (slope (fun s : ℝ => diagUnitary E ℏ s c) t s - derivVec)
    simp only [h2, Real.rpow_two] at h
    rw [h]
    refine tsum_congr fun n => ?_
    congr 1
    have hslope_n : (slope (fun s : ℝ => diagUnitary E ℏ s c) t s - derivVec) n =
        ((s - t)⁻¹ : ℝ) • (phase (E n) ℏ s * c n - phase (E n) ℏ t * c n) -
          (-Complex.I / (ℏ : ℂ)) * ((E n : ℂ) * (phase (E n) ℏ t * c n)) := by
      simp only [slope_def_module, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
        Pi.smul_apply, derivVec, diagUnitary_apply]
      rfl
    rw [hslope_n, Complex.real_smul]
    have hphase_split : phase (E n) ℏ s = phase (E n) ℏ (s - t) * phase (E n) ℏ t := by
      rw [← phase_add, sub_add_cancel]
    rw [hphase_split]
    have hstC : ((s - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hst'
    have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
    push_cast
    field_simp [hstC, hℏC]
  have h_tsum_tendsto :
      Tendsto (fun s : ℝ =>
        ∑' n : ι, ‖((phase (E n) ℏ (s - t) - 1) / ((s - t : ℝ) : ℂ) -
          Complex.I * ((-E n / ℏ : ℝ) : ℂ)) * (phase (E n) ℏ t * c n)‖ ^ 2)
        (𝓝[≠] t) (𝓝 (∑' _ : ι, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum_bound (fun n => ?_) ?_
    · have hderiv_phase :
          HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * ((-E n / ℏ : ℝ) : ℂ) * (u : ℂ)))
            (Complex.I * ((-E n / ℏ : ℝ) : ℂ) * 1) 0 := by
        have hlin : HasDerivAt (fun u : ℝ => Complex.I * ((-E n / ℏ : ℝ) : ℂ) * (u : ℂ))
            (Complex.I * ((-E n / ℏ : ℝ) : ℂ) * 1) 0 :=
          ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (Complex.I * ((-E n / ℏ : ℝ) : ℂ))
        simpa [mul_comm] using hlin.cexp
      rw [mul_one] at hderiv_phase
      have hslope0 := hasDerivAt_iff_tendsto_slope.mp hderiv_phase
      have hsub_tendsto : Tendsto (fun s : ℝ => s - t) (𝓝[≠] t) (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        have h1 : Tendsto (fun s : ℝ => s - t) (𝓝[≠] t) (𝓝 (t - t)) :=
          ((continuous_id.sub continuous_const).tendsto t).mono_left nhdsWithin_le_nhds
        rw [sub_self] at h1
        refine ⟨h1, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact sub_ne_zero.mpr hs
      have hcomp := hslope0.comp hsub_tendsto
      have hcomp' : Tendsto (fun s : ℝ =>
          (phase (E n) ℏ (s - t) - 1) / ((s - t : ℝ) : ℂ) - Complex.I * ((-E n / ℏ : ℝ) : ℂ))
          (𝓝[≠] t) (𝓝 0) := by
        rw [tendsto_sub_nhds_zero_iff]
        refine hcomp.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s _
        simp only [Function.comp_apply, slope_def_module, sub_zero, Complex.ofReal_zero, mul_zero,
          Complex.exp_zero, Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
        congr 2
        unfold phase
        push_cast
        ring
      have hmul := (hcomp'.mul_const (phase (E n) ℏ t * c n)).norm.pow 2
      simpa using hmul
    · filter_upwards [self_mem_nhdsWithin] with s hs
      intro n
      have hst' : s - t ≠ 0 := sub_ne_zero.mpr hs
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      have hph : phase (E n) ℏ (s - t) =
          Complex.exp (Complex.I * ((((-E n / ℏ) * (s - t) : ℝ) : ℂ))) := by
        unfold phase
        congr 1
        push_cast
        ring
      rw [hph]
      have hq := norm_phase_diff_quot_le (-E n / ℏ) (s - t) hst'
      have hq2 : ‖(Complex.exp (Complex.I * (((-E n / ℏ) * (s - t) : ℝ) : ℂ)) - 1) /
          ((s - t : ℝ) : ℂ) - Complex.I * ((-E n / ℏ : ℝ) : ℂ)‖ ^ 2 ≤
          (4 / ℏ ^ 2) * |E n| ^ 2 := by
        have h1 : 2 * |-E n / ℏ| = 2 * |E n| / |ℏ| := by
          rw [abs_div, abs_neg, mul_div_assoc]
        rw [h1] at hq
        have h2' : ‖(Complex.exp (Complex.I * (((-E n / ℏ) * (s - t) : ℝ) : ℂ)) - 1) /
            ((s - t : ℝ) : ℂ) - Complex.I * ((-E n / ℏ : ℝ) : ℂ)‖ ^ 2 ≤
            (2 * |E n| / |ℏ|) ^ 2 := by
          nlinarith [norm_nonneg ((Complex.exp (Complex.I * (((-E n / ℏ) * (s - t) : ℝ) : ℂ)) - 1) /
            ((s - t : ℝ) : ℂ) - Complex.I * ((-E n / ℏ : ℝ) : ℂ))]
        calc _ ≤ (2 * |E n| / |ℏ|) ^ 2 := h2'
          _ = (4 / ℏ ^ 2) * |E n| ^ 2 := by
              rw [div_pow, mul_pow, sq_abs ℏ]
              ring
      have hpc : ‖phase (E n) ℏ t * c n‖ ^ 2 = ‖c n‖ ^ 2 := by
        rw [norm_mul, norm_phase, one_mul]
      rw [hpc]
      calc _ ≤ ((4 / ℏ ^ 2) * |E n| ^ 2) * ‖c n‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hq2 (sq_nonneg _)
        _ = (4 / ℏ ^ 2) * ‖(E n : ℂ) * c n‖ ^ 2 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
            ring
  simp only [tsum_zero] at h_tsum_tendsto
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hball := Metric.tendsto_nhds.mp h_tsum_tendsto (ε ^ 2) (sq_pos_of_pos hε)
  filter_upwards [self_mem_nhdsWithin, hball] with s hs hts
  rw [dist_zero_right, Real.norm_of_nonneg (tsum_nonneg fun _ => sq_nonneg _),
    ← h_term_eq s hs] at hts
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (slope (fun s : ℝ => diagUnitary E ℏ s c) t s - derivVec)]

/-- **Basis-diagonal unitary time-evolution group on a Hilbert space $H$.** Given a Hilbert basis
$(b_i)_{i \in \iota}$ of $H$, real energy eigenvalues $E : \iota \to \mathbb{R}$, and
$\hbar \in \mathbb{R}$, `basisDiagUnitary b E ℏ t` is the unitary operator
$b.\mathrm{repr}^{-1} \circ U_E(t) \circ b.\mathrm{repr}$ sending
$b_n \mapsto e^{-i E_n t / \hbar} b_n$. -/
noncomputable def basisDiagUnitary {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (E : ι → ℝ) (ℏ t : ℝ) : H ≃ₗᵢ[ℂ] H :=
  b.repr.trans ((diagUnitary E ℏ t).trans b.repr.symm)

/-- Action of `basisDiagUnitary` on a basis vector:
$U_{b,E}(t)\,b_n = e^{-i E_n t / \hbar}\, b_n$. -/
theorem basisDiagUnitary_apply_basis {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (E : ι → ℝ) (ℏ t : ℝ) (n : ι) :
    basisDiagUnitary b E ℏ t (b n) =
      Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ) / (ℏ : ℂ)) • b n := by
  classical
  apply b.repr.injective
  ext k
  simp only [basisDiagUnitary, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, diagUnitary_apply, map_smul, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, b.repr_self, lp.single_apply]
  by_cases hkn : k = n
  · subst hkn; simp
  · simp [hkn]

/-- **Heisenberg Ritz frequency law for matrix elements.** For a Hilbert basis $(b_i)_{i \in \iota}$
of a complex Hilbert space $H$, real energy eigenvalues $E : \iota \to \mathbb{R}$,
$\hbar \in \mathbb{R}$, and any bounded observable $A : H \to H$, the $(m, n)$ matrix element of
the Heisenberg-evolved observable $A_H(t) = U_{b,E}(t)^{-1} A U_{b,E}(t)$ oscillates at the
Bohr–Ritz transition frequency $(E_m - E_n) / \hbar$:
$$
M_b(A_H(t))_{m,n} = e^{i (E_m - E_n) t / \hbar} \, M_b(A)_{m,n}.
$$ -/
theorem matrixEntry_heisenbergOp_basisDiagUnitary {ι : Type*} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (E : ι → ℝ) (ℏ t : ℝ) (A : H →L[ℂ] H) (m n : ι) :
    matrixEntry b (heisenbergOp (basisDiagUnitary b E ℏ) t A) m n =
      Complex.exp (Complex.I * ((E m - E n : ℝ) : ℂ) * (t : ℂ) / (ℏ : ℂ)) *
        matrixEntry b A m n := by
  rw [matrixEntry, heisenbergOp_apply,
    ← (basisDiagUnitary b E ℏ t).inner_map_map,
    (basisDiagUnitary b E ℏ t).apply_symm_apply,
    basisDiagUnitary_apply_basis, basisDiagUnitary_apply_basis,
    inner_smul_left, map_smul, inner_smul_right, matrixEntry]
  rw [← mul_assoc]
  congr 1
  change starRingEnd ℂ (phase (E m) ℏ t) * phase (E n) ℏ t = _
  rw [← phase_neg, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Heisenberg equation of motion for matrix elements.** For a Hilbert basis $(b_i)_{i \in \iota}$
of a complex Hilbert space $H$, real energy eigenvalues $E : \iota \to \mathbb{R}$, $\hbar \ne 0$,
and any bounded observable $A : H \to H$, each matrix element $A_{m,n}(t) = M_b(A_H(t))_{m,n}$
is differentiable in $t$ and satisfies
$$
\frac{d}{dt} A_{m,n}(t) = \frac{i}{\hbar} (E_m - E_n) A_{m,n}(t).
$$ -/
theorem hasDerivAt_matrixEntry_heisenbergOp_basisDiagUnitary {ι : Type*}
    {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (E : ι → ℝ) {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    (A : H →L[ℂ] H) (m n : ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => matrixEntry b (heisenbergOp (basisDiagUnitary b E ℏ) s A) m n)
      ((Complex.I / (ℏ : ℂ)) * ((E m - E n : ℝ) : ℂ) *
        matrixEntry b (heisenbergOp (basisDiagUnitary b E ℏ) t A) m n) t := by
  have heq : (fun s : ℝ => matrixEntry b (heisenbergOp (basisDiagUnitary b E ℏ) s A) m n) =
      fun s : ℝ =>
        Complex.exp (Complex.I * ((E m - E n : ℝ) : ℂ) * (s : ℂ) / (ℏ : ℂ)) *
          matrixEntry b A m n :=
    funext fun s => matrixEntry_heisenbergOp_basisDiagUnitary b E ℏ s A m n
  rw [heq]
  have hlin : HasDerivAt (fun s : ℝ => Complex.I * ((E m - E n : ℝ) : ℂ) * (s : ℂ) / (ℏ : ℂ))
      (Complex.I * ((E m - E n : ℝ) : ℂ) * 1 / (ℏ : ℂ)) t :=
    (((hasDerivAt_id t).ofReal_comp).const_mul
      (Complex.I * ((E m - E n : ℝ) : ℂ))).div_const (ℏ : ℂ)
  have hexp := (hlin.cexp).mul_const (matrixEntry b A m n)
  rw [matrixEntry_heisenbergOp_basisDiagUnitary b E ℏ t A m n]
  convert hexp using 1
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  field_simp [hℏC]

end DiagonalUnitaryEvolution

end MathlibExt.Analysis.InnerProductSpace.HilbertBasisMatrix
