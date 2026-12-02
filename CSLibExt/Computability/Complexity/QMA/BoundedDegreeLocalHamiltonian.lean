/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.Definitions
public import Mathlib.Analysis.Matrix.Order

import CSLibExt.Computability.Complexity.QuantumGates.GateAction

/-!
# Bounded-degree local Hamiltonians and relative energy

A finite family of positive contractions on subsets of a qubit register gives a Hamiltonian
by tensoring each term with identity off its support and summing. Both support size and the
number of terms incident on each qubit are bounded. Energy above the ground energy is measured
relative to the number of terms. In particular, the zero-term case uses no division by zero.

## References

* Dorit Aharonov, Itai Arad, Thomas Vidick, *The quantum PCP conjecture*, ACM SIGACT News 44(2)
  (2013), 47–79, Definition 1.1 (locality, sum of operators and normalization by term count).
* Anurag Anshu, Nikolas P. Breuckmann, Chinmay Nirkhe, *NLTS Hamiltonians from good quantum
  codes*, STOC (2023), 1090–1096, §1, “Local Hamiltonian definition”, and §2,
  “The supports of the underlying classical distributions” (the low-energy threshold).
-/

public section

open scoped BigOperators ComplexOrder Kronecker MatrixOrder
open Matrix
open Cslib.Complexity.Classes.QuantumGates

namespace Cslib.Complexity.Classes.QMA

/-- **Bounded-degree local Hamiltonian family.** For `m` terms on `n` qubits, choose a support
of size at most `k` for each term. A supported term is a complex matrix on the bit strings of its
support, between zero and the identity in Loewner order. At most `ℓ` of the chosen supports
contain any one qubit. A support may include spectator positions; existence of such a choice is
exactly the bounded-locality and bounded-incidence requirement. Repeated terms count separately.
Empty supports are allowed (scalar terms), as is the empty family. See Aharonov, Arad and Vidick,
Definition 1.1, and Anshu, Breuckmann and Nirkhe, §1. -/
structure BoundedDegreeLocalHamiltonian (n k ℓ m : ℕ) where
  /-- The chosen qubits of a term. -/
  support : Fin m → Finset (Fin n)
  /-- The number of chosen qubits is at most `k`. -/
  support_card_le : ∀ j, (support j).card ≤ k
  /-- The matrix of a term on the bit strings of its chosen support. -/
  localMatrix : (j : Fin m) → Matrix (support j → Fin 2) (support j → Fin 2) ℂ
  /-- The local matrix is positive semidefinite. -/
  local_nonneg : ∀ j, 0 ≤ localMatrix j
  /-- The local matrix is at most the identity. -/
  local_le_one : ∀ j, localMatrix j ≤ 1
  /-- Counting terms, each qubit lies in at most `ℓ` chosen supports. -/
  degree_le : ∀ q : Fin n, (Finset.univ.filter fun j => q ∈ support j).card ≤ ℓ

namespace BoundedDegreeLocalHamiltonian

variable {n k ℓ m : ℕ}

private noncomputable def basisBits (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Fin 2) :=
  Equiv.ofBijective (fun s i => qBit i.val s.val) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => fin_eq_of_qBit_eq fun i hi => congrFun h ⟨i, hi⟩, by simp⟩

private noncomputable def supportBasis (s : Finset (Fin n)) :
    Fin (2 ^ n) ≃ (s → Fin 2) × ({i : Fin n // i ∉ s} → Fin 2) :=
  (basisBits n).trans (Equiv.piEquivPiSubtypeProd (fun i => i ∈ s) fun _ => Fin 2)

/-- **Embedded Hamiltonian term.** The local matrix acts on its chosen qubits and the identity
acts on the complement. The full computational basis uses QMA's least-significant-bit indexing.
This is the arbitrary-support version of the embedding used by `QMA.hamiltonian`. -/
noncomputable def term (H : BoundedDegreeLocalHamiltonian n k ℓ m) (j : Fin m) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (H.localMatrix j ⊗ₖ 1).submatrix (supportBasis (H.support j)) (supportBasis (H.support j))

/-- **Entries of an embedded term.** Restrict both basis strings to the support. The local
entry survives exactly when the strings agree on every qubit outside it. -/
theorem term_apply (H : BoundedDegreeLocalHamiltonian n k ℓ m) (j : Fin m) (u v : Fin (2 ^ n)) :
    H.term j u v =
      if ∀ i : Fin n, i ∉ H.support j → qBit i.val u.val = qBit i.val v.val then
        H.localMatrix j (fun i => qBit i.val u.val) (fun i => qBit i.val v.val)
      else 0 := by
  classical
  have heq : (fun i : {i : Fin n // i ∉ H.support j} => qBit i.val.val u.val) =
      (fun i : {i : Fin n // i ∉ H.support j} => qBit i.val.val v.val) ↔
      ∀ i : Fin n, i ∉ H.support j → qBit i.val u.val = qBit i.val v.val := by
    exact ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i i.property⟩
  simp [term, supportBasis, basisBits, Matrix.one_apply, heq, mul_ite]

/-- **The embedded terms remain positive contractions.** Tensoring with the identity and
reindexing preserve both Loewner bounds. -/
theorem term_bounds (H : BoundedDegreeLocalHamiltonian n k ℓ m) (j : Fin m) :
    0 ≤ H.term j ∧ H.term j ≤ 1 := by
  classical
  let e := supportBasis (H.support j)
  let I : Matrix ({i : Fin n // i ∉ H.support j} → Fin 2)
      ({i : Fin n // i ∉ H.support j} → Fin 2) ℂ := 1
  refine ⟨((H.local_nonneg j).posSemidef.kronecker Matrix.PosSemidef.one).submatrix e |>.nonneg,
    (Matrix.le_iff).mpr ?_⟩
  have hsub : 1 - H.term j = ((1 - H.localMatrix j) ⊗ₖ I).submatrix e e := by
    change 1 - (H.localMatrix j ⊗ₖ I).submatrix e e = _
    rw [← Matrix.submatrix_one_equiv e]
    ext u v
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, sub_mul]
    have hI := congrFun (congrFun
      (Matrix.one_kronecker_one (α := ℂ) (m := (H.support j → Fin 2))
        (n := ({i : Fin n // i ∉ H.support j} → Fin 2))) (e u)) (e v)
    rw [← hI]
    rfl
  rw [hsub]
  exact ((Matrix.le_iff.mp (H.local_le_one j)).kronecker Matrix.PosSemidef.one).submatrix e

/-- **Total Hamiltonian.** Sum the embedded terms on the full register, with the empty sum
interpreted as the zero matrix. -/
noncomputable def matrix (H : BoundedDegreeLocalHamiltonian n k ℓ m) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ∑ j, H.term j

/-- **Compatibility with encoded 2-local Hamiltonians.** When the embedded matrices agree
term by term with those of an encoded list, their total is QMA's Hamiltonian of that list. -/
theorem matrix_eq_hamiltonian (terms : List LocalTerm)
    (H : BoundedDegreeLocalHamiltonian n k ℓ terms.length)
    (h : ∀ j, H.term j = embedTerm n (terms.get j)) :
    H.matrix = hamiltonian n terms := by
  rw [matrix, hamiltonian, ← List.sum_eq_foldl, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  exact Finset.sum_congr rfl (fun j _ => h j)

/-- **Positivity of the total Hamiltonian.** The sum of the embedded positive terms is positive
semidefinite, so the QMA ground-energy definition applies without an extra hypothesis. -/
theorem matrix_posSemidef (H : BoundedDegreeLocalHamiltonian n k ℓ m) : H.matrix.PosSemidef :=
  Matrix.posSemidef_sum _ fun j _ => (H.term_bounds j).1.posSemidef

/-- **Empty Hamiltonian.** On any register, no terms give the zero operator. -/
@[simp] theorem matrix_empty (H : BoundedDegreeLocalHamiltonian n k ℓ 0) : H.matrix = 0 := by
  simp [matrix]

/-- **Single-term Hamiltonian.** With one term the total operator is that term's embedding. -/
theorem matrix_single (H : BoundedDegreeLocalHamiltonian n k ℓ 1) : H.matrix = H.term 0 := by
  simp [matrix]

/-- **Energy of a state.** For a positive semidefinite trace-one `ρ`, the energy is the real
trace of `Hρ`. We use the same real-valued pairing on all complex matrices. -/
noncomputable def energy (H : BoundedDegreeLocalHamiltonian n k ℓ m)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : ℝ :=
  (H.matrix * ρ).trace.re

/-- **Relative-energy threshold.** For a positive semidefinite trace-one state `ρ`, its energy
must be at most `λmin(H) + ε m`, using the existing QMA ground energy. The predicate includes the
state conditions. The threshold is real and uses multiplication by the term count, so for
`m = 0` it is independent of `ε`. See Anshu, Breuckmann and Nirkhe, §2, for the analogous
threshold `tr(Hρ) ≤ ε n` on a frustration-free family with `m = Θ(n)`. -/
def RelativeEnergyAtMost (H : BoundedDegreeLocalHamiltonian n k ℓ m)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (ε : ℝ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1 ∧
    H.energy ρ ≤ groundEnergy H.matrix H.matrix_posSemidef.isHermitian + ε * m

/-- **Frustration-free Hamiltonian.** The smallest eigenvalue of the total operator is zero. -/
def FrustrationFree (H : BoundedDegreeLocalHamiltonian n k ℓ m) : Prop :=
  groundEnergy H.matrix H.matrix_posSemidef.isHermitian = 0

/-- **Commuting local Hamiltonian.** All pairs of embedded terms commute, including repeated
terms, with no condition for the empty family. -/
def IsCommuting (H : BoundedDegreeLocalHamiltonian n k ℓ m) : Prop :=
  ∀ i j, Commute (H.term i) (H.term j)

/-- **Commuting criterion.** It suffices to check commutation on distinct term indices. -/
theorem isCommuting_iff (H : BoundedDegreeLocalHamiltonian n k ℓ m) :
    H.IsCommuting ↔ ∀ i j, i ≠ j → Commute (H.term i) (H.term j) := by
  refine ⟨fun h i j _ => h i j, fun h i j => ?_⟩
  by_cases hij : i = j
  · subst j
    exact Commute.refl _
  · exact h i j hij

/-- **Ground energy from the real spectrum.** If `e` is the least real spectral value of the
Hamiltonian, it is its QMA ground energy. -/
theorem groundEnergy_eq_of_isLeast (H : BoundedDegreeLocalHamiltonian n k ℓ m) {e : ℝ}
    (he : IsLeast (spectrum ℝ H.matrix) e) :
    groundEnergy H.matrix H.matrix_posSemidef.isHermitian = e := by
  classical
  rw [H.matrix_posSemidef.isHermitian.spectrum_real_eq_range_eigenvalues] at he
  unfold groundEnergy
  apply le_antisymm
  · obtain ⟨i, rfl⟩ := he.1
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · let s := Finset.univ.image H.matrix_posSemidef.isHermitian.eigenvalues
    have hs : s.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
    exact hi ▸ he.2 ⟨i, rfl⟩

/-- **Zero ground energy from the spectrum.** A zero least real spectral value certifies
frustration-freeness. -/
theorem frustrationFree_of_isLeast_zero (H : BoundedDegreeLocalHamiltonian n k ℓ m)
    (h : IsLeast (spectrum ℝ H.matrix) 0) : H.FrustrationFree :=
  H.groundEnergy_eq_of_isLeast h

/-- **Energy from the total operator.** An explicit formula for the total operator computes
the energy pairing with any matrix `ρ`. -/
theorem energy_eq_of_matrix_eq (H : BoundedDegreeLocalHamiltonian n k ℓ m)
    {A ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (h : H.matrix = A) :
    H.energy ρ = (A * ρ).trace.re := by
  rw [energy, h]

/-- **Relative energy against an explicit ground value.** If `e` is the least real spectral
value, a positive semidefinite trace-one state passes the threshold precisely when its
energy is at most `e + ε m`. -/
theorem relativeEnergyAtMost_iff (H : BoundedDegreeLocalHamiltonian n k ℓ m)
    {ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    {e ε : ℝ} (he : IsLeast (spectrum ℝ H.matrix) e) :
    H.RelativeEnergyAtMost ρ ε ↔ H.energy ρ ≤ e + ε * m := by
  rw [RelativeEnergyAtMost, H.groundEnergy_eq_of_isLeast he]
  simp [hρ, ht]

end BoundedDegreeLocalHamiltonian
end Cslib.Complexity.Classes.QMA
