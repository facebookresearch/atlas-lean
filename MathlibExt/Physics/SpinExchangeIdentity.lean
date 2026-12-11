/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Basic.Complex.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The spin-exchange operator identity

`spin_exchange_identity` proves the two-spin exchange identity, the dimension and actions on the
symmetric and antisymmetric spans, spin scaling, total spin and coupling energies. It also proves
the arbitrary-site exchange identity, the Hamiltonian expansion and commutation with permutations
preserving symmetric real couplings.

Source: "Pauli matrices", Wikipedia, section "Relation with the permutation operator" (revision
1385026714). The originals, P. A. M. Dirac, *Quantum mechanics of many-electron systems*,
Proceedings of the Royal Society of London A 123 (1929), 714–733, and W. Heisenberg, *Zur Theorie
des Ferromagnetismus*, Zeitschrift für Physik 49 (1928), 619–636, are cited for attribution only and
were not consulted.
-/

open Matrix Kronecker Complex

namespace MathlibExt.Physics

private def site (N : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin N) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  Matrix.of fun s t => A (s i) (t i) *
    ∏ k ∈ Finset.univ.erase i, (if s k = t k then 1 else 0)

private theorem site_entry (N : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin N)
    (s t : Fin N → Fin 2) :
    site N A i s t = if ∀ k, k ≠ i → s k = t k then A (s i) (t i) else 0 := by
  classical
  simp only [site, Matrix.of_apply, Finset.prod_boole, Finset.mem_erase,
    Finset.mem_univ, and_true]
  split_ifs <;> simp_all

private theorem site_mul_entry (N : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin N) (hij : i ≠ j) (s t : Fin N → Fin 2) :
    (site N A i * site N B j) s t =
      if ∀ k, k ≠ i → k ≠ j → s k = t k then A (s i) (t i) * B (s j) (t j) else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases h : ∀ k, k ≠ i → k ≠ j → s k = t k
  · rw [ite_eq_left h]
    let r := Function.update t j (s j)
    have hl : ∀ k, k ≠ i → s k = r k := by
      intro k hki
      by_cases hkj : k = j
      · subst k; simp [r]
      · simpa [r, Function.update_of_ne hkj] using h k hki hkj
    have hr : ∀ k, k ≠ j → r k = t k := by
      intro k hkj
      simp [r, Function.update_of_ne hkj]
    rw [Finset.sum_eq_single r]
    · rw [site_entry, site_entry, ite_eq_left hl, ite_eq_left hr]
      simp [r, Function.update_of_ne hij]
    · intro u _ hur
      by_cases hu : ∀ k, k ≠ i → s k = u k
      · have hv : ¬ ∀ k, k ≠ j → u k = t k := by
          intro hv
          apply hur
          funext k
          by_cases hkj : k = j
          · subst k; simpa [r] using (hu j hij.symm).symm
          · simpa [r, Function.update_of_ne hkj] using hv k hkj
        simp [site_entry, hv]
      · simp [site_entry, hu]
    · exact fun hm => (hm (Finset.mem_univ r)).elim
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hu : ∀ k, k ≠ i → s k = u k
    · have hv : ¬ ∀ k, k ≠ j → u k = t k := by
        intro hv
        exact h (fun k hki hkj => (hu k hki).trans (hv k hkj))
      simp [site_entry, hv]
    · simp [site_entry, hu]

private theorem pauli_entry (a b c d : Fin 2) :
    (∑ q : Fin 3,
      (![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] :
        Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) q a b *
      (![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] :
        Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) q c d) =
      2 * (if c = b ∧ a = d then 1 else 0) - (if a = b ∧ c = d then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Fin.sum_univ_succ, Complex.I_mul_I] <;> ring

private theorem site_exchange (N : ℕ) (σ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hσ : ∀ a b c d : Fin 2, (∑ q, σ q a b * σ q c d) =
      2 * (if c = b ∧ a = d then 1 else 0) - (if a = b ∧ c = d then 1 else 0))
    (i j : Fin N) (hij : i ≠ j) :
    (∑ a, site N (σ a) i * site N (σ a) j) =
      2 • (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ).submatrix
        (fun s => s ∘ Equiv.swap i j) id - 1 := by
  classical
  ext s t
  have hswap : s ∘ Equiv.swap i j = t ↔
      s j = t i ∧ s i = t j ∧ ∀ k, k ≠ i → k ≠ j → s k = t k := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa using congrFun h i
      · simpa using congrFun h j
      · intro k hki hkj
        simpa [Equiv.swap_apply_of_ne_of_ne hki hkj] using congrFun h k
    · rintro ⟨hi, hj, h⟩
      funext k
      by_cases hki : k = i
      · subst k; simpa using hi
      · by_cases hkj : k = j
        · subst k; simpa using hj
        · simpa [Equiv.swap_apply_of_ne_of_ne hki hkj] using h k hki hkj
  have heq : s = t ↔ s i = t i ∧ s j = t j ∧
      ∀ k, k ≠ i → k ≠ j → s k = t k := by
    constructor
    · rintro rfl; simp
    · rintro ⟨hi, hj, h⟩
      funext k
      by_cases hki : k = i
      · subst k; exact hi
      · by_cases hkj : k = j
        · subst k; exact hj
        · exact h k hki hkj
  simp only [Matrix.sum_apply, site_mul_entry N _ _ i j hij, Finset.sum_ite_irrel,
    Finset.sum_const_zero, hσ, two_smul, Matrix.sub_apply, Matrix.add_apply,
    Matrix.submatrix_apply, id_eq, Matrix.one_apply, hswap, heq]
  by_cases h : ∀ k, k ≠ i → k ≠ j → s k = t k
  · have hh : (∀ k, k ≠ i → k ≠ j → s k = t k) = True := propext (iff_true_intro h)
    simp only [hh, and_true, ite_true]
    split_ifs <;> ring
  · simp [h]

private theorem sum_pairs (N : ℕ) (M : Type*) [AddCommMonoid M]
    (F : Fin N → Fin N → M) (hF : ∀ i j, F i j = F j i) (hdiag : ∀ i, F i i = 0) :
    (∑ i, ∑ j, F i j) =
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j) +
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j) := by
  classical
  simp only [Finset.sum_filter]
  have hentry : ∀ i j, F i j =
      (if i < j then F i j else 0) + (if j < i then F i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt_of_gt h]
    · simp [hdiag]
    · simp [h, not_lt_of_gt h]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [hentry]
  simp only [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hF j i]

private def perm (N : ℕ) (π : Equiv.Perm (Fin N)) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ).submatrix (fun s => s ∘ π) id

private theorem perm_relabel (N : ℕ) (π : Equiv.Perm (Fin N)) (i j : Fin N)
    (s t : Fin N → Fin 2) :
    perm N (Equiv.swap i j) (s ∘ π) (t ∘ π) =
      perm N (Equiv.swap (π i) (π j)) s t := by
  classical
  have h : (s ∘ π) ∘ Equiv.swap i j = t ∘ π ↔
      s ∘ Equiv.swap (π i) (π j) = t := by
    constructor
    · intro h
      funext k
      simpa only [Function.comp_apply, ← π.injective.swap_apply, π.apply_symm_apply]
        using congrFun h (π.symm k)
    · intro h
      funext k
      simpa only [Function.comp_apply, π.injective.swap_apply] using congrFun h (π k)
  simp only [perm, Matrix.submatrix_apply, Matrix.one_apply, id_eq, h]

private theorem weighted_swap_invariant (N : ℕ) (J : Fin N → Fin N → ℝ)
    (hJ : ∀ i j, J i j = J j i) (π : Equiv.Perm (Fin N))
    (hπ : ∀ i j, J (π i) (π j) = J i j) :
    let F : Fin N → Fin N → Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
      fun i j => if i = j then 0 else (J i j : ℂ) • (2 • perm N (Equiv.swap i j) - 1)
    let K := ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j
    ∀ s t, K (s ∘ π) (t ∘ π) = K s t := by
  classical
  intro F K s t
  have hF : ∀ i j, F i j = F j i := by
    intro i j
    simp only [F, eq_comm, hJ i j, Equiv.swap_comm]
  have hd : ∀ i, F i i = 0 := by intro i; simp [F]
  have hf : ∀ i j, F i j (s ∘ π) (t ∘ π) = F (π i) (π j) s t := by
    intro i j
    by_cases hij : i = j
    · subst j; simp [F]
    · have heq : s ∘ π = t ∘ π ↔ s = t := by
        constructor
        · intro h
          funext k
          simpa using congrFun h (π.symm k)
        · rintro rfl; rfl
      simp only [F, hij, π.injective.ne hij, ite_false, hπ, Matrix.smul_apply,
        two_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, perm_relabel, heq]
  have hs : (∑ i, ∑ j, F i j (s ∘ π) (t ∘ π)) = ∑ i, ∑ j, F i j s t := by
    simp only [hf]
    rw [← Equiv.sum_comp π (fun i => ∑ j, F i j s t)]
    apply Finset.sum_congr rfl
    intro i _
    exact Equiv.sum_comp π (fun j => F (π i) j s t)
  have hp := congrArg (fun A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ =>
      A (s ∘ π) (t ∘ π)) (sum_pairs N _ F hF hd)
  have hq := congrArg (fun A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ =>
      A s t) (sum_pairs N _ F hF hd)
  simp only [Matrix.sum_apply, Matrix.add_apply] at hp hq
  have htwice : K (s ∘ π) (t ∘ π) + K (s ∘ π) (t ∘ π) = K s t + K s t := by
    simpa only [K, Matrix.sum_apply] using hp.symm.trans (hs.trans hq)
  linear_combination htwice / 2

private theorem swap_eq (P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hP : ∀ u v : Fin 2 → ℂ, P *ᵥ (fun p => u p.1 * v p.2) = fun p => v p.1 * u p.2) :
    P = (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ).submatrix Prod.swap id := by
  ext ⟨i, j⟩ ⟨k, l⟩
  have h := congrFun (hP (Pi.single k 1) (Pi.single l 1)) (i, j)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Pi.single_apply, Matrix.submatrix_apply, Matrix.one_apply] using h

/-- Let `σ 0 = !![0, 1; 1, 0]`, `σ 1 = !![0, -I; I, 0]` and `σ 2 = !![1, 0; 0, -1]` be the Pauli
matrices of `ℂ²` (the matrices `pauliMatrix (Sum.inr a)` of Physlib), and on
`ℂ² ⊗ ℂ² = ℂ ^ (Fin 2 × Fin 2)` let `σ₁ · σ₂ = ∑ a, σ a ⊗ₖ σ a`. Let `P₁₂` be the matrix that
swaps the factors, `P₁₂ (u ⊗ v) = v ⊗ u` for the tensor `u ⊗ v = fun p => u p.1 * v p.2`. Write
`↑`, `↓` for `![1, 0]` and `![0, 1]`, `Sym` for the span of `↑ ⊗ ↑`, `↓ ⊗ ↓` and `↑ ⊗ ↓ + ↓ ⊗ ↑`,
and `Anti` for the span of `↑ ⊗ ↓ - ↓ ⊗ ↑`. Then:

1. `P₁₂ = (1 / 2) • (1 + σ₁ · σ₂)`, equivalently `σ₁ · σ₂ = 2 • P₁₂ - 1`;
2. `Sym` has dimension `3`, `σ₁ · σ₂` has eigenvalue `1` on it and eigenvalue `-3` on `Anti`;
3. with `S_j = (ħ / 2) • σ_j` and `S = S₁ + S₂`, `S₁ · S₂ = (ħ ^ 2 / 4) • (2 • P₁₂ - 1)` and
   `S · S = ħ ^ 2 • (1 + P₁₂)`, which acts as `2 * ħ ^ 2` on `Sym` and as `0` on `Anti`;
4. for `J : ℝ`, the operator `-J • S₁ · S₂` acts as `-J * ħ ^ 2 / 4` on `Sym` and as
   `3 * J * ħ ^ 2 / 4` on `Anti`;
5. on `(ℂ²) ^ ⊗ N`, written as functions of `Fin N → Fin 2`, for sites `i ≠ j`,
   `σ_i · σ_j = 2 • P_ij - 1`, where `σ_i` acts as `σ a` on site `i` and as the identity elsewhere
   and `P_ij` swaps the factors `i` and `j`; hence for symmetric real couplings `J` the Heisenberg
   Hamiltonian `H = -∑_{i < j} J i j • σ_i · σ_j` equals
   `∑_{i < j} (-2 * J i j) • P_ij + (∑_{i < j} J i j) • 1`, and commutes with the permutation
   operator of every `π` that preserves the couplings, `J (π i) (π j) = J i j`.

That the coupling in a given magnetic material has a particular sign is an empirical matter.

Source: "Pauli matrices", Wikipedia, section "Relation with the permutation operator" (revision
1385026714). The originals, P. A. M. Dirac, *Quantum mechanics of many-electron systems*,
Proceedings of the Royal Society of London A 123 (1929), 714–733, and W. Heisenberg, *Zur Theorie
des Ferromagnetismus*, Zeitschrift für Physik 49 (1928), 619–636, are cited for attribution only and
were not consulted. -/
public theorem spin_exchange_identity (ħ : ℝ) (P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hP : ∀ u v : Fin 2 → ℂ, P *ᵥ (fun p => u p.1 * v p.2) = fun p => v p.1 * u p.2) :
    let σ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]]
    let σσ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ∑ a : Fin 3, σ a ⊗ₖ σ a
    let tp : (Fin 2 → ℂ) → (Fin 2 → ℂ) → Fin 2 × Fin 2 → ℂ := fun u v p => u p.1 * v p.2
    let up : Fin 2 → ℂ := ![1, 0]
    let dn : Fin 2 → ℂ := ![0, 1]
    let Sym : Submodule ℂ (Fin 2 × Fin 2 → ℂ) :=
      Submodule.span ℂ {tp up up, tp dn dn, tp up dn + tp dn up}
    let Anti : Submodule ℂ (Fin 2 × Fin 2 → ℂ) := Submodule.span ℂ {tp up dn - tp dn up}
    let S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun a => ((ħ : ℂ) / 2) • σ a
    let S₁S₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ∑ a : Fin 3, S a ⊗ₖ S a
    let SS : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      ∑ a : Fin 3,
        (S a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ S a) ^ 2
    (P = (1 / 2 : ℂ) • (1 + σσ) ∧ σσ = 2 • P - 1) ∧
    (Module.finrank ℂ Sym = 3 ∧ (∀ x ∈ Sym, σσ *ᵥ x = x) ∧ (∀ x ∈ Anti, σσ *ᵥ x = (-3 : ℂ) • x)) ∧
    (S₁S₂ = ((ħ : ℂ) ^ 2 / 4) • (2 • P - 1) ∧ SS = (ħ : ℂ) ^ 2 • (1 + P) ∧
      (∀ x ∈ Sym, SS *ᵥ x = (2 * (ħ : ℂ) ^ 2) • x) ∧ (∀ x ∈ Anti, SS *ᵥ x = 0)) ∧
    (∀ J : ℝ, (∀ x ∈ Sym, (-(J : ℂ) • S₁S₂) *ᵥ x = (-(J : ℂ) * (ħ : ℂ) ^ 2 / 4) • x) ∧
      (∀ x ∈ Anti, (-(J : ℂ) • S₁S₂) *ᵥ x = (3 * (J : ℂ) * (ħ : ℂ) ^ 2 / 4) • x)) ∧
    ∀ (N : ℕ) (J : Fin N → Fin N → ℝ), (∀ i j, J i j = J j i) →
      let site : Matrix (Fin 2) (Fin 2) ℂ → Fin N → Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
        fun A i => Matrix.of fun s t =>
          A (s i) (t i) * ∏ k ∈ Finset.univ.erase i, (if s k = t k then 1 else 0)
      let perm : Equiv.Perm (Fin N) → Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ := fun π =>
        (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ).submatrix (fun s => s ∘ π) id
      let dotN : Fin N → Fin N → Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ := fun i j =>
        ∑ a : Fin 3, site (σ a) i * site (σ a) j
      let H : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
        -∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), (J i j : ℂ) • dotN i j
      (∀ i j : Fin N, i ≠ j → dotN i j = 2 • perm (Equiv.swap i j) - 1) ∧
      H = ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          (-2 * (J i j : ℂ)) • perm (Equiv.swap i j) +
        (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), (J i j : ℂ)) • 1 ∧
      ∀ π : Equiv.Perm (Fin N), (∀ i j, J (π i) (π j) = J i j) → Commute H (perm π)
    := by
  classical
  intro σ σσ tp up dn Sym Anti S S₁S₂ SS
  have hp := swap_eq P hP
  have hσσ : σσ = 2 • P - 1 := by
    rw [hp]
    simp only [two_smul]
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [σσ, σ, Fin.sum_univ_succ,
        Matrix.submatrix_apply, Matrix.one_apply, Complex.I_mul_I]
  have hp_half : P = (1 / 2 : ℂ) • (1 + σσ) := by
    rw [hσσ]
    simp only [two_smul]
    ext i j
    simp [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
    ring
  have hS : S₁S₂ = ((ħ : ℂ) ^ 2 / 4) • σσ := by
    simp only [S₁S₂, S, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, ← Finset.smul_sum]
    congr 1
    ring
  have hSS : SS = (ħ : ℂ) ^ 2 • (1 + P) := by
    rw [hp]
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [SS, S, σ, pow_two, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_succ, Matrix.submatrix_apply,
        Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  have hsym : ∀ x ∈ Sym, P *ᵥ x = x := by
    intro x hx
    have hg : Set.EqOn P.mulVecLin
        ((1 : ℂ) • LinearMap.id : (Fin 2 × Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 × Fin 2 → ℂ))
        ({tp up up, tp dn dn, tp up dn + tp dn up} : Set (Fin 2 × Fin 2 → ℂ)) := by
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · simpa [Matrix.mulVecLin_apply] using hP up up
      · simpa [Matrix.mulVecLin_apply] using hP dn dn
      · simp only [map_add, Matrix.mulVecLin_apply, LinearMap.id_apply, one_smul]
        rw [hP up dn, hP dn up]
        exact add_comm _ _
    have h := LinearMap.eqOn_span hg hx
    simpa [Matrix.mulVecLin_apply] using h
  have hanti : ∀ x ∈ Anti, P *ᵥ x = (-1 : ℂ) • x := by
    intro x hx
    have hg : Set.EqOn P.mulVecLin
        ((-1 : ℂ) • LinearMap.id : (Fin 2 × Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 × Fin 2 → ℂ))
        ({tp up dn - tp dn up} : Set (Fin 2 × Fin 2 → ℂ)) := by
      intro y hy
      rcases Set.mem_singleton_iff.mp hy with rfl
      simp only [Matrix.mulVecLin_apply, LinearMap.smul_apply, LinearMap.id_apply]
      rw [Matrix.mulVec_sub, hP up dn, hP dn up]
      simp only [neg_one_smul, neg_sub]
      rfl
    have h := LinearMap.eqOn_span hg hx
    simpa [Matrix.mulVecLin_apply] using h
  have hdim : Module.finrank ℂ Sym = 3 := by
    let b : Fin 3 → Fin 2 × Fin 2 → ℂ := ![tp up up, tp dn dn, tp up dn + tp dn up]
    have hb : LinearIndependent ℂ b := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congrFun hg (0, 0)
      have h1 := congrFun hg (1, 1)
      have h2 := congrFun hg (0, 1)
      fin_cases i
      · simpa [Fin.sum_univ_succ, b, tp, up, dn] using h0
      · simpa [Fin.sum_univ_succ, b, tp, up, dn] using h1
      · simpa [Fin.sum_univ_succ, b, tp, up, dn] using h2
    have hr : Set.range b = {tp up up, tp dn dn, tp up dn + tp dn up} := by
      ext x
      simp [b, or_comm, or_left_comm, or_assoc]
    change Module.finrank ℂ (Submodule.span ℂ _) = 3
    rw [← hr]
    simpa only [Fintype.card_fin] using finrank_span_eq_card hb
  refine ⟨⟨hp_half, hσσ⟩, ⟨hdim, ?_, ?_⟩, ⟨hS.trans ?_, hSS, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    simp [hσσ, Matrix.sub_mulVec, Matrix.add_mulVec, hsym x hx, two_smul]
  · intro x hx
    rw [hσσ, Matrix.sub_mulVec, Matrix.smul_mulVec, hanti x hx, Matrix.one_mulVec]
    module
  · rw [hσσ]
  · intro x hx
    rw [hSS, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hsym x hx]
    simp [two_smul, mul_smul]
  · intro x hx
    rw [hSS, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hanti x hx]
    simp
  · intro J
    constructor
    · intro x hx
      rw [Matrix.smul_mulVec, hS, Matrix.smul_mulVec, hσσ, Matrix.sub_mulVec,
        Matrix.smul_mulVec, hsym x hx, Matrix.one_mulVec]
      simp only [two_smul, add_sub_cancel_left, smul_smul]
      congr 1
      ring
    · intro x hx
      rw [Matrix.smul_mulVec, hS, Matrix.smul_mulVec, hσσ, Matrix.sub_mulVec,
        Matrix.smul_mulVec, hanti x hx, Matrix.one_mulVec]
      simp only [smul_smul]
      module
  · intro N J hJ site perm dotN H
    have hdot : ∀ i j : Fin N, i ≠ j → dotN i j = 2 • perm (Equiv.swap i j) - 1 := by
      intro i j hij
      exact site_exchange N σ pauli_entry i j hij
    have hH : H = -∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        ((2 * (J i j : ℂ)) • perm (Equiv.swap i j) - (J i j : ℂ) • 1) := by
      dsimp only [H]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j hj
      have hij := (Finset.mem_filter.mp hj).2.ne
      rw [hdot i j hij]
      module
    refine ⟨hdot, ?_, ?_⟩
    · rw [hH]
      simp only [Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [neg_sub]
      simp only [sub_eq_add_neg, Finset.sum_neg_distrib, neg_smul, neg_mul]
      exact add_comm _ _
    · intro π hπ
      let F : Fin N → Fin N → Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
        fun i j => if i = j then 0 else (J i j : ℂ) • (2 • perm (Equiv.swap i j) - 1)
      let K := ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j
      have hK : H = -K := by
        dsimp only [H, K]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j hj
        have hij := (Finset.mem_filter.mp hj).2.ne
        simp only [F, hij, ite_false, hdot i j hij]
      have hInv : ∀ s t : Fin N → Fin 2, H (s ∘ π) (t ∘ π) = H s t := by
        intro s t
        rw [hK]
        exact congrArg Neg.neg (weighted_swap_invariant N J hJ π hπ s t)
      let e : (Fin N → Fin 2) ≃ (Fin N → Fin 2) :=
        π.symm.arrowCongr (Equiv.refl (Fin 2))
      change H * (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ).submatrix e id =
        (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ).submatrix e id * H
      have hleft : (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ).submatrix e id * H =
          H.submatrix e id := by
        simpa using
          Matrix.one_submatrix_mul e (Equiv.refl (Fin N → Fin 2)) H
      rw [Matrix.mul_submatrix_one e id H, hleft]
      ext s t
      change H s (t ∘ π.symm) = H (s ∘ π) t
      simpa only [Function.comp_def, Equiv.symm_apply_apply] using
        (hInv s (t ∘ π.symm)).symm

end MathlibExt.Physics
