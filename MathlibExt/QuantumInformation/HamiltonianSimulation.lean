/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Hamiltonian simulation with initialized ancillas and two access models -/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace MathlibExt.QuantumInformation.HamiltonianSimulation

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

-- Insert the data vector at the reference ancilla label; all other amplitudes vanish.
@[nolint docBlame] def initialized (o : κ) (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (κ × ι) :=
  WithLp.toLp 2 fun p ↦ if p.1 = o then ψ p.2 else 0

/-- **Hamiltonian simulation on an initialized ancilla.** Let $H$ be a matrix on a finite
complex system register, $t$ a real time, $\varepsilon$ a real tolerance, and $V$ a matrix on the
product of a finite ancilla register and the system register. The condition holds at ancilla
basis state $o$ when the system register is nonempty, $H$ is Hermitian, $0<\varepsilon<1$,
$V$ is unitary, and every unit system vector $\psi$ satisfies
$\|V(|o\rangle\otimes\psi)-|o\rangle\otimes(e^{-itH}\psi)\|_2\le\varepsilon$.
This is an operator error bound on the initialized subspace, measured in the full output Hilbert
space, not the norm of a compressed ancilla block or a channel distance. The cited passages
supply the evolution target and ancilla decomposition; the stated error criterion uses the
full output, not the postselected component.

Source: [D. W. Berry, G. Ahokas, R. Cleve and B. C. Sanders,
*Efficient Quantum Algorithms for Simulating Sparse Hamiltonians*
(§2, Problem 1, p. 360, evolution target)][berry2007sparseHamiltonians].

Source: [G. H. Low and I. L. Chuang, *Hamiltonian Simulation by Qubitization*
(§2, (2), p. 5, initialized output and orthogonal component)][lowChuang2019qubitization]. -/
def SimulatesOnInitializedAncilla (H : Matrix ι ι ℂ) (t ε : ℝ) (o : κ)
    (V : Matrix (κ × ι) (κ × ι) ℂ) : Prop :=
  Nonempty ι ∧ H.IsHermitian ∧ 0 < ε ∧ ε < 1 ∧ V ∈ Matrix.unitaryGroup (κ × ι) ℂ ∧
    ∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 →
      ‖WithLp.toLp 2 (V *ᵥ WithLp.ofLp (initialized o ψ)) -
        initialized o (WithLp.toLp 2
          (NormedSpace.exp ((-t) • (Complex.I • H)) *ᵥ WithLp.ofLp ψ))‖ ≤ ε

/-- **Sum-of-terms Hamiltonian access.** Let $H$ be a matrix on a nonempty finite complex system
register and let $J$ index finitely many terms. This access model supplies Hermitian terms $H_j$
with $H=\sum_{j\in J}H_j$. Given a predicate of available unitary operations, every term and every
real time $\tau$ have an available unitary implementing $e^{-i\tau H_j}$. The interface models exact
access to individual exponentials, not the gate cost or error of their implementation.

Source: [D. W. Berry, G. Ahokas, R. Cleve and B. C. Sanders,
*Efficient Quantum Algorithms for Simulating Sparse Hamiltonians*
(§2, Problem 1, p. 360)][berry2007sparseHamiltonians]. -/
structure SumOfTermsAccess [Nonempty ι] (H : Matrix ι ι ℂ) (J : Type*) [Fintype J]
    (available : Matrix.unitaryGroup ι ℂ → Prop) where
  /-- The terms of the decomposition. -/
  term : J → Matrix ι ι ℂ
  /-- Every term is Hermitian. -/
  hermitian : ∀ j, (term j).IsHermitian
  /-- The terms sum to the input Hamiltonian. -/
  total : (∑ j, term j) = H
  /-- Exact time evolution by each term is available individually. -/
  implements : ∀ (j : J) (τ : ℝ), ∃ W, available W ∧
    (W : Matrix ι ι ℂ) = NormedSpace.exp ((-τ) • (Complex.I • term j))

-- The decomposition's sum of spectral norms, not the norm of the sum.
@[nolint docBlame] def SumOfTermsAccess.weight {J : Type*} [Fintype J] [Nonempty ι]
    {H : Matrix ι ι ℂ} {available : Matrix.unitaryGroup ι ℂ → Prop}
    (A : SumOfTermsAccess H J available) : ℝ := ∑ j, ‖A.term j‖

-- A reversible lookup that preserves the query label; only its blank-answer action is specified.
@[nolint docBlame] structure BasisLookup (Q B : Type*) [Fintype Q] [DecidableEq Q]
    [Fintype B] [DecidableEq B] where
  /-- Initial answer label. -/
  blank : B
  /-- Function returned by the lookup. -/
  answer : Q → B
  /-- Unitary implementation. -/
  operation : Matrix.unitaryGroup (Q × B) ℂ
  /-- The action on each query basis state with a blank answer. -/
  reads : ∀ q, (operation : Matrix (Q × B) (Q × B) ℂ) *ᵥ Pi.single (q, blank) 1 =
    Pi.single (q, answer q) 1

/-- **Sparse Hamiltonian access with two oracles.** Fix a finite answer format with decoding map
$\mathrm{decode}:C\to\mathbb C$, a nonempty finite system register, a matrix $H$ on that register,
and a number $s$ of sparsity slots. The access data certify that $H$ is Hermitian and supply two
unitary lookups. The first takes a row and one of the $s$ slots and returns a column, with every
nonzero column of the given row occurring among the answers. The second takes a row and column
and returns a code that decodes in the fixed format to the exact entry of $H$. Each lookup uses
a separate blank answer register, and padding slots are unrestricted. The cited sparse models
motivate the paired interface, not an approximation or cost claim for these particular encodings.

Source: [G. H. Low and I. L. Chuang, *Hamiltonian Simulation by Qubitization*
(§1, paragraph beginning “Recently, we found”, p. 2)][lowChuang2019qubitization].

Source: [D. W. Berry, G. Ahokas, R. Cleve and B. C. Sanders,
*Efficient Quantum Algorithms for Simulating Sparse Hamiltonians*
(§2, Problem 2, p. 361, sparse positions and values)][berry2007sparseHamiltonians]. -/
structure SparseHamiltonianAccess [Nonempty ι] (Code : Type*) [Fintype Code] [DecidableEq Code]
    (decode : Code → ℂ) (H : Matrix ι ι ℂ) (s : ℕ) where
  /-- The matrix being queried is Hermitian. -/
  hermitian : H.IsHermitian
  /-- The position lookup, queried with a row and a sparsity slot. -/
  position : BasisLookup (ι × Fin s) ι
  /-- The entry lookup, queried with a row and column. -/
  entry : BasisLookup (ι × ι) Code
  /-- All nonzero columns of each row appear in the position answers. -/
  covers : ∀ i j, H i j ≠ 0 → ∃ k : Fin s, position.answer (i, k) = j
  /-- The answers of the entry oracle decode to the actual matrix entries. -/
  entry_correct : ∀ i j, decode (entry.answer (i, j)) = H i j

-- Coverage by `s` slots bounds the support size, even if padded positions repeat.
theorem SparseHamiltonianAccess.rowSupport_card_le [Nonempty ι]
    {H : Matrix ι ι ℂ} {s : ℕ} {Code : Type*} [Fintype Code] [DecidableEq Code] {decode : Code → ℂ}
    (access : SparseHamiltonianAccess Code decode H s) (i : ι) :
    (Finset.univ.filter fun j ↦ H i j ≠ 0).card ≤ s := by
  calc
    _ ≤ (Finset.univ.image fun k : Fin s ↦ access.position.answer (i, k)).card := by
      apply Finset.card_le_card
      intro j hj
      obtain ⟨k, hk⟩ := access.covers i j (Finset.mem_filter.mp hj).2
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
    _ ≤ s := by
      simpa using
        (Finset.card_image_le (s := (Finset.univ : Finset (Fin s)))
          (f := fun k ↦ access.position.answer (i, k)))

-- A column support equals the support of the corresponding row by Hermiticity.
theorem SparseHamiltonianAccess.columnSupport_card_le [Nonempty ι]
    {H : Matrix ι ι ℂ} {s : ℕ} {Code : Type*} [Fintype Code] [DecidableEq Code] {decode : Code → ℂ}
    (access : SparseHamiltonianAccess Code decode H s) (j : ι) :
    (Finset.univ.filter fun i ↦ H i j ≠ 0).card ≤ s := by
  have h (i : ι) : H i j ≠ 0 ↔ H j i ≠ 0 := by
    rw [← access.hermitian.apply i j]
    simp
  simpa only [h] using access.rowSupport_card_le j

-- The entrywise maximum uses the finite nonempty index set, not the spectral norm.
@[nolint docBlame] def entryMaxNorm [Nonempty ι] (H : Matrix ι ι ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : ι × ι ↦ ‖H p.1 p.2‖

end

end MathlibExt.QuantumInformation.HamiltonianSimulation
