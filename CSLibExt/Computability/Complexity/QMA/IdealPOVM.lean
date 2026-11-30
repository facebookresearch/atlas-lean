/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.Definitions
import CSLibExt.Computability.Complexity.QMA.BlockEigenbasis

/-!
# The ideal POVM test of the local Hamiltonian problem

Let `H_0, …, H_{m-1}` be operators on `n` qubits. When `H_j` and `1 - H_j` are positive
semidefinite, that is, `0 ≤ H_j ≤ 1` in the Loewner order, the pair `{H_j, 1 - H_j}` is a
two-outcome POVM. The ideal verifier of the local Hamiltonian problem chooses `j` uniformly at
random, measures `{H_j, 1 - H_j}` on the witness `ψ` and accepts on the outcome `1 - H_j`.
`idealAcceptProb H ψ` is the average over `j` of the Born weight `Re ⟪ψ, (1 - H_j) ψ⟫` of the
accepting outcome: the acceptance weight in general, and the acceptance probability when
`m > 0`, `ψ` is a unit vector and `0 ≤ H_j ≤ 1` for every `j`.
With `H = ∑_j H_j`:

* `idealAcceptProb_eq_sqNorm_sub`: for `m > 0` and every vector `ψ`, normalized or not, the
  acceptance weight is `‖ψ‖² - Re ⟪ψ, H ψ⟫ / m`;
* `idealAcceptProb_eq_one_sub`: for `m > 0` and a unit vector `ψ`, the acceptance weight is
  `1 - Re ⟪ψ, H ψ⟫ / m`, an acceptance probability when `0 ≤ H_j ≤ 1` for every `j`;
* `idealAcceptProb_mem_Icc`: if `0 ≤ H_j ≤ 1` for every `j` and `ψ` is a unit vector, the
  acceptance weight lies in `[0, 1]`;
* `hamiltonian_eq_sum_embedTerm` and `idealAcceptProb_embedTerm_eq_one_sub`: for a nonempty list
  of 2-local terms and a unit vector `ψ`, the acceptance weight of the test on their embeddings
  is `1 - Re ⟪ψ, H ψ⟫ / m`, where `H` is the `hamiltonian` of the list and `m` its length.

This file is about the measurement model only. It realizes no POVM by a circuit of `QGate`s and
states no completeness, soundness or membership result.

Sources: R. de Wolf, Quantum Computing: Lecture Notes, arXiv:1907.09415, Section 1.2.2 (POVM
measurement and the Born rule) and Chapter 14, Definition 2 (the k-local Hamiltonian problem,
with `0 ⪯ H_j ⪯ I`) and Exercise 4(a) (measuring a uniformly random term on the witness).
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder
namespace Cslib.Complexity.Classes.QMA

set_option autoImplicit false

/-- **Ideal POVM acceptance weight.** Let $H_0, \dots, H_{m-1}$ be
$2^n \times 2^n$ complex matrices and $\psi \in \mathbb{C}^{2^n}$. The ideal test chooses
$j \in \{0, \dots, m-1\}$ uniformly at random, measures $\{H_j, 1 - H_j\}$ on $\psi$ and
accepts on the outcome $1 - H_j$, whose Born weight is
$\operatorname{Re} \langle \psi, (1 - H_j) \psi \rangle$. This is the acceptance weight
$\sum_{j < m} \frac{1}{m} \operatorname{Re} \langle \psi, (1 - H_j) \psi \rangle$.

The definition imposes no condition on the $H_j$ or on $\psi$; for $m = 0$ the sum is empty and
the value is $0$. When $m > 0$, $\psi$ is a unit vector and $0 \le H_j \le 1$ in the Loewner
order for every $j$, each $\{H_j, 1 - H_j\}$ is a two-outcome POVM and this weight is the
acceptance probability of the test; it then lies in $[0, 1]$ (`idealAcceptProb_mem_Icc`). -/
noncomputable def idealAcceptProb {n m : ℕ} (H : Fin m → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ : Fin (2 ^ n) → ℂ) : ℝ :=
  ∑ j, (m : ℝ)⁻¹ * (star ψ ⬝ᵥ ((1 - H j) *ᵥ ψ)).re

/-- The weights of the outcomes `A` and `1 - A` add up to the squared norm. -/
private theorem re_star_dotProduct_one_sub_mulVec {n : ℕ}
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (ψ : Fin (2 ^ n) → ℂ) :
    (star ψ ⬝ᵥ ((1 - A) *ᵥ ψ)).re = sqNorm ψ - (star ψ ⬝ᵥ (A *ᵥ ψ)).re := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re,
    sqNorm_eq_re_star_dotProduct]

/-- The quadratic form of a sum of matrices is the sum of their quadratic forms. -/
private theorem re_star_dotProduct_sum_mulVec {n m : ℕ}
    (H : Fin m → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (ψ : Fin (2 ^ n) → ℂ) :
    (star ψ ⬝ᵥ ((∑ j, H j) *ᵥ ψ)).re = ∑ j, (star ψ ⬝ᵥ (H j *ᵥ ψ)).re := by
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]

/-- A positive semidefinite matrix has a nonnegative quadratic form. -/
private theorem re_star_dotProduct_mulVec_nonneg {n : ℕ}
    {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hA : A.PosSemidef) (ψ : Fin (2 ^ n) → ℂ) :
    0 ≤ (star ψ ⬝ᵥ (A *ᵥ ψ)).re := by
  exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg ψ)).1

/-- **Acceptance weight of the ideal POVM test.** For $m > 0$ matrices $H_j$ on $n$
qubits and every vector $\psi$, normalized or not, the acceptance weight of the ideal test is
$\|\psi\|^2 - \operatorname{Re} \langle \psi, H \psi \rangle / m$, where $H = \sum_j H_j$.
No condition on the $H_j$ is needed. -/
theorem idealAcceptProb_eq_sqNorm_sub {n m : ℕ}
    (H : Fin m → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (ψ : Fin (2 ^ n) → ℂ) (hm : 0 < m) :
    idealAcceptProb H ψ = sqNorm ψ - (star ψ ⬝ᵥ ((∑ j, H j) *ᵥ ψ)).re / m := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [idealAcceptProb, re_star_dotProduct_one_sub_mulVec, mul_sub,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp [nsmul_eq_mul, hm', ← re_star_dotProduct_sum_mulVec, div_eq_mul_inv,
    mul_comm]

/-- **Ideal POVM acceptance identity.** Let $m > 0$, let $H_0, \dots, H_{m-1}$ be matrices on
$n$ qubits with $H = \sum_j H_j$, and let $\psi$ be a unit vector. Choosing $j$ uniformly at
random, measuring $\{H_j, 1 - H_j\}$ on $\psi$ and accepting on the outcome $1 - H_j$ accepts
with probability $1 - \operatorname{Re} \langle \psi, H \psi \rangle / m$; the quadratic form is
real when $H$ is Hermitian. The identity uses only $m > 0$ and $\|\psi\| = 1$; the hypotheses
$0 \le H_j \le 1$ of the local Hamiltonian problem make each $\{H_j, 1 - H_j\}$ a POVM and the
value a probability (`idealAcceptProb_mem_Icc`). -/
theorem idealAcceptProb_eq_one_sub {n m : ℕ}
    (H : Fin m → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) {ψ : Fin (2 ^ n) → ℂ} (hm : 0 < m)
    (hψ : sqNorm ψ = 1) :
    idealAcceptProb H ψ = 1 - (star ψ ⬝ᵥ ((∑ j, H j) *ᵥ ψ)).re / m := by
  rw [idealAcceptProb_eq_sqNorm_sub H ψ hm, hψ]

/-- **The ideal POVM test accepts with a probability.** If $H_j$ and $1 - H_j$ are positive
semidefinite for every $j$, that is, $0 \le H_j \le 1$ in the Loewner order, and $\psi$ is a
unit vector, then the acceptance weight of the ideal test lies in $[0, 1]$. -/
theorem idealAcceptProb_mem_Icc {n m : ℕ} {H : Fin m → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {ψ : Fin (2 ^ n) → ℂ} (hH : ∀ j, (H j).PosSemidef) (hH' : ∀ j, (1 - H j).PosSemidef)
    (hψ : sqNorm ψ = 1) :
    idealAcceptProb H ψ ∈ Set.Icc (0 : ℝ) 1 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [idealAcceptProb]
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    refine ⟨?_, ?_⟩
    · simp only [idealAcceptProb]
      apply Finset.sum_nonneg
      intro j _
      apply mul_nonneg
      · apply inv_nonneg.mpr
        exact Nat.cast_nonneg m
      · exact re_star_dotProduct_mulVec_nonneg (hH' j) ψ
    · rw [idealAcceptProb_eq_one_sub H hm hψ]
      apply sub_le_self
      apply div_nonneg
      · rw [re_star_dotProduct_sum_mulVec]
        apply Finset.sum_nonneg
        intro j _
        exact re_star_dotProduct_mulVec_nonneg (hH j) ψ
      · exact Nat.cast_nonneg m

/-- **Hamiltonian as a sum over term positions.** For $n$ qubits and a list
$h_0, \dots, h_{m-1}$ of 2-local terms, `hamiltonian n terms` is
$\sum_{j < m} \tilde h_j$, where $\tilde h_j$ is the embedding of $h_j$ into $n$ qubits; a term
that occurs several times in the list is counted with its multiplicity. -/
theorem hamiltonian_eq_sum_embedTerm (n : ℕ) (terms : List LocalTerm) :
    hamiltonian n terms = ∑ j : Fin terms.length, embedTerm n terms[j] := by
  unfold hamiltonian
  rw [← List.sum_eq_foldl, ← Fin.sum_univ_fun_getElem]
  rfl

/-- **Ideal POVM test of a 2-local Hamiltonian instance.** For $n$ qubits, a nonempty list
$h_0, \dots, h_{m-1}$ of 2-local terms with embeddings $\tilde h_j$ into $n$ qubits, and a unit
vector $\psi$, the acceptance weight of the ideal test on $(\tilde h_0, \dots, \tilde h_{m-1})$
is $1 - \operatorname{Re} \langle \psi, H \psi \rangle / m$, where $H$ is
`hamiltonian n terms`. The identity assumes no validity of the terms; the value is an
acceptance probability when $0 \le \tilde h_j \le 1$ for every $j$
(`idealAcceptProb_mem_Icc`). -/
theorem idealAcceptProb_embedTerm_eq_one_sub {n : ℕ} (terms : List LocalTerm)
    {ψ : Fin (2 ^ n) → ℂ} (hm : 0 < terms.length) (hψ : sqNorm ψ = 1) :
    idealAcceptProb (fun j : Fin terms.length => embedTerm n terms[j]) ψ =
      1 - (star ψ ⬝ᵥ (hamiltonian n terms *ᵥ ψ)).re / terms.length := by
  rw [hamiltonian_eq_sum_embedTerm]
  exact idealAcceptProb_eq_one_sub _ hm hψ

end Cslib.Complexity.Classes.QMA
