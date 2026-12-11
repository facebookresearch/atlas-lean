/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.PauliGroup
import CSLibExt.Coding.StabilizerCode

/-!
# Stabilizer groups and stabilizer states

This module defines stabilizer groups, their common fixed spaces, and normalized
stabilizer states.

An abelian Pauli subgroup excluding `-I` has independent binary generators and a
common fixed space of dimension `2 ^ (n - r)`. At full rank, its normalized
spanning vectors are unique up to a complex scalar of norm one.

Sources: R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6,
Section 20.1; D. Gottesman, *Stabilizer codes and quantum error correction*,
PhD thesis, California Institute of Technology (1997), arXiv:quant-ph/9705052,
Sections 3.1–3.2; S. Aaronson and D. Gottesman, *Improved simulation of stabilizer
circuits*, Phys. Rev. A 70 (2004), 052328, arXiv:quant-ph/0406196, Sections II–III.
-/

@[expose] public section

namespace Cslib.StabilizerGroupWanted

open Cslib.CodingTheory
open scoped BigOperators Matrix

/-- **Stabilizer group.** A subgroup `S` of the `n`-qubit Pauli group is a *stabilizer group*
when it is abelian and does not contain `-I`. The element `-I` is `⟨2, 0, 0⟩`:
`PauliGroup.toMatrix` sends it to `Complex.I ^ (2 : ZMod 4).val • 1 = -1`. -/
def IsStabilizerGroup {n : ℕ} (S : Subgroup (PauliGroup n)) : Prop :=
  (∀ a b : PauliGroup n, a ∈ S → b ∈ S → a * b = b * a) ∧ (⟨2, 0, 0⟩ : PauliGroup n) ∉ S

/-- **Joint `+1` eigenspace of a subgroup of the Pauli group.** For a subgroup `S` of the
`n`-qubit Pauli group, `V_S` is the subspace of vectors `ψ` with `M ψ = ψ` for every `M ∈ S`,
each `M` acting by its matrix `PauliGroup.toMatrix M`. -/
noncomputable def stabilizerCodeSpace {n : ℕ} (S : Subgroup (PauliGroup n)) :
    Submodule ℂ ((Fin n → ZMod 2) → ℂ) :=
  ⨅ M : ↥S, LinearMap.ker (Matrix.toLin' (PauliGroup.toMatrix (M : PauliGroup n)) - LinearMap.id)

/-- **Stabilizer groups and stabilizer states.** A *stabilizer group* is an abelian subgroup `S`
of the `n`-qubit Pauli group with `-I ∉ S` (`IsStabilizerGroup`). Its joint `+1` eigenspace is
`V_S = {ψ : M ψ = ψ for all M ∈ S}` (`stabilizerCodeSpace`). A vector `ψ` is a *stabilizer
state* of `S` when `S` is a stabilizer group and `ψ` is an ℓ²-unit vector spanning `V_S`, so
that `V_S` is one-dimensional. Normalization is stated as `∑ x, Complex.normSq (ψ x) = 1`, the
Euclidean normalization of a quantum state: the norm `‖ψ‖` on the bare function type
`(Fin n → ZMod 2) → ℂ` is the sup norm, not the state norm, so `‖ψ‖ = 1` would admit
unnormalized vectors such as `|00⟩ + |11⟩` and reject normalized ones such as
`(|00⟩ + |11⟩) / √2`. -/
def IsStabilizerState {n : ℕ} (S : Subgroup (PauliGroup n)) (ψ : (Fin n → ZMod 2) → ℂ) : Prop :=
  IsStabilizerGroup S ∧ ∑ x, Complex.normSq (ψ x) = 1 ∧ stabilizerCodeSpace S = ℂ ∙ ψ

private theorem scalar_eq_one {n : ℕ} (S : Subgroup (PauliGroup n))
    (hS : IsStabilizerGroup S) (P : PauliGroup n) (hP : P ∈ S)
    (hv : P.vec = 0) : P = 1 := by
  rcases P with ⟨k, x, z⟩
  have hx : x = 0 := congrArg Prod.fst hv
  have hz : z = 0 := congrArg Prod.snd hv
  subst x z
  have hsquare : (⟨k, 0, 0⟩ : PauliGroup n) * ⟨k, 0, 0⟩ = ⟨k + k, 0, 0⟩ := by
    apply PauliGroup.ext
    · change k + k + 2 * (((0 : Fin n → ZMod 2) ⬝ᵥ 0).val : ZMod 4) = k + k
      simp
    · change (0 : Fin n → ZMod 2) + 0 = 0
      simp
    · change (0 : Fin n → ZMod 2) + 0 = 0
      simp
  have hdouble : (⟨k + k, 0, 0⟩ : PauliGroup n) ∈ S :=
    hsquare ▸ S.mul_mem hP hP
  fin_cases k
  · rfl
  · exact False.elim (hS.2 hdouble)
  · exact False.elim (hS.2 hP)
  · exact False.elim (hS.2 hdouble)

private theorem vec_injective {n : ℕ} (S : Subgroup (PauliGroup n))
    (hS : IsStabilizerGroup S) : Function.Injective (fun P : S => P.val.vec) := by
  intro P Q h
  change P.val.vec = Q.val.vec at h
  have hz : (P.val⁻¹ * Q.val).vec = 0 := by
    rw [PauliGroup.vec_mul]
    change P.val.vec + Q.val.vec = 0
    rw [h]
    exact Prod.ext (CSS.add_self_eq_zero _) (CSS.add_self_eq_zero _)
  exact Subtype.ext (inv_mul_eq_one.mp
    (scalar_eq_one S hS _ (S.mul_mem (S.inv_mem P.property) Q.property) hz))

private def binarySpace {n : ℕ} (S : Subgroup (PauliGroup n)) :
    Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) where
  carrier := Set.range (fun P : S => P.val.vec)
  zero_mem' := ⟨⟨1, S.one_mem⟩, rfl⟩
  add_mem' := by
    rintro v w ⟨P, rfl⟩ ⟨Q, rfl⟩
    exact ⟨P * Q, PauliGroup.vec_mul _ _⟩
  smul_mem' := by
    intro c v hv
    fin_cases c
    · change (0 : ZMod 2) • v ∈ _
      rw [zero_smul]
      exact (show (0 : (Fin n → ZMod 2) × (Fin n → ZMod 2)) ∈
        Set.range (fun P : S => P.val.vec) from ⟨⟨1, S.one_mem⟩, rfl⟩)
    · change (1 : ZMod 2) • v ∈ _
      simpa only [one_smul] using hv

private theorem independent_generators {n : ℕ} (S : Subgroup (PauliGroup n))
    (hS : IsStabilizerGroup S) :
    ∃ r : ℕ, ∃ M : Fin r → PauliGroup n, (∀ j, M j ∈ S)
      ∧ LinearIndependent (ZMod 2) (fun j => (M j).vec)
      ∧ S = Subgroup.closure (Set.range M) ∧ Nat.card ↥S = 2 ^ r := by
  classical
  let W := binarySpace S
  let B := Module.finBasis (ZMod 2) W
  have hB : ∀ j, ∃ P : S, P.val.vec = (B j).val := fun j => (B j).property
  choose P hP using hB
  let M := fun j => (P j).val
  have hM : ∀ j, M j ∈ S := fun j => (P j).property
  have hind : LinearIndependent (ZMod 2) (fun j => (M j).vec) := by
    have hi := B.linearIndependent.map' W.subtype W.ker_subtype
    simpa only [Function.comp_def, Submodule.subtype_apply, ← hP] using hi
  have hspan : Submodule.span (ZMod 2) (Set.range (fun j => (M j).vec)) = W := by
    have h := congrArg (Submodule.map W.subtype) B.span_eq
    simpa only [Submodule.map_span, Submodule.map_top, W.range_subtype,
      ← Set.range_comp, Function.comp_def, Submodule.subtype_apply, ← hP] using h
  let G := Subgroup.closure (Set.range M)
  have hGS : G ≤ S := (Subgroup.closure_le S).mpr (by rintro _ ⟨j, rfl⟩; exact hM j)
  have hWG : W ≤ binarySpace G := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨M j, Subgroup.subset_closure (Set.mem_range_self j)⟩, rfl⟩
  have hSG : S ≤ G := by
    intro Q hQ
    obtain ⟨R, hR⟩ := hWG (show Q.vec ∈ W from ⟨⟨Q, hQ⟩, rfl⟩)
    have heq : (⟨R.val, hGS R.property⟩ : S) = ⟨Q, hQ⟩ := vec_injective S hS hR
    have hv : R.val = Q := congrArg Subtype.val heq
    exact hv ▸ R.property
  let f : S → W := fun Q => ⟨Q.val.vec, ⟨Q, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro Q R h
      exact vec_injective S hS (congrArg Subtype.val h)
    · rintro ⟨v, Q, rfl⟩
      exact ⟨Q, rfl⟩
  refine ⟨Module.finrank (ZMod 2) W, M, hM, hind, le_antisymm hSG hGS, ?_⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

private theorem codeSpace_eq {n r : ℕ} (S : Subgroup (PauliGroup n))
    (M : Fin r → PauliGroup n) (hgen : S = Subgroup.closure (Set.range M)) :
    stabilizerCodeSpace S = StabilizerCode.codeSpace (fun j => (M j).x)
      (fun j => (M j).z) (fun j => Complex.I ^ (M j).phase.val) := by
  classical
  ext ψ
  simp only [stabilizerCodeSpace, StabilizerCode.codeSpace, StabilizerCode.generator,
    PauliGroup.toMatrix, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.id_apply, sub_eq_zero]
  change (∀ Q : S, Q.val.toMatrix *ᵥ ψ = ψ) ↔ ∀ j, (M j).toMatrix *ᵥ ψ = ψ
  constructor
  · intro h j
    exact h ⟨M j, hgen ▸ Subgroup.subset_closure (Set.mem_range_self j)⟩
  · intro h Q
    have hQ : Q.val ∈ Subgroup.closure (Set.range M) := hgen ▸ Q.property
    refine Subgroup.closure_induction (p := fun P _ => P.toMatrix *ᵥ ψ = ψ)
      ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨j, rfl⟩
      exact h j
    · simp [PauliGroup.toMatrix_one]
    · intro P Q _ _ hP hQ
      rw [PauliGroup.toMatrix_mul, ← Matrix.mulVec_mulVec, hQ, hP]
    · intro P _ hP
      calc P⁻¹.toMatrix *ᵥ ψ = P⁻¹.toMatrix *ᵥ (P.toMatrix *ᵥ ψ) := by rw [hP]
           _ = ψ := by rw [Matrix.mulVec_mulVec, ← PauliGroup.toMatrix_mul,
             inv_mul_cancel, PauliGroup.toMatrix_one, Matrix.one_mulVec]

private theorem normalized_state {n : ℕ} (S : Subgroup (PauliGroup n))
    (hS : IsStabilizerGroup S) (hdim : Module.finrank ℂ (stabilizerCodeSpace S) = 1) :
    ∃ ψ : (Fin n → ZMod 2) → ℂ, IsStabilizerState S ψ
      ∧ ∀ φ : (Fin n → ZMod 2) → ℂ, IsStabilizerState S φ →
        ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ := by
  classical
  let V := stabilizerCodeSpace S
  let : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hdim]; exact Nat.zero_lt_one)
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  have hu0 : u.val ≠ 0 := fun h => hu (Subtype.ext h)
  have hline : V = ℂ ∙ u.val := eq_span_singleton_of_mem_of_finrank_eq_one hdim u.property hu0
  let v : EuclideanSpace ℂ (Fin n → ZMod 2) := WithLp.toLp 2 u.val
  have hv0 : v ≠ 0 := by
    intro h
    exact hu0 (congrArg WithLp.ofLp h)
  have hn0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  let c : ℂ := (‖v‖ : ℂ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hn0)
  let ψ := c • u.val
  have hunit : ‖c • v‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ hn0]
  have hnorm : ∑ x, Complex.normSq (ψ x) = 1 := by
    have h := (EuclideanSpace.norm_sq_eq (c • v)).symm
    simpa only [ψ, v, WithLp.ofLp_smul, WithLp.ofLp_toLp, ← Complex.normSq_eq_norm_sq,
      hunit, one_pow] using h
  have hspan : V = ℂ ∙ ψ := by
    rw [hline]
    exact (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc) u.val).symm
  refine ⟨ψ, ⟨hS, hnorm, hspan⟩, ?_⟩
  intro φ hφ
  have hmem : φ ∈ ℂ ∙ ψ := by
    rw [← hspan]
    change φ ∈ stabilizerCodeSpace S
    rw [hφ.2.2]
    exact Submodule.mem_span_singleton_self φ
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hmem
  have hd : ‖d‖ ^ 2 = 1 := by
    have h := hφ.2.1
    simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul] at h
    rw [← Finset.mul_sum, hnorm, mul_one, Complex.normSq_eq_norm_sq] at h
    exact h
  refine ⟨d, ?_, rfl⟩
  nlinarith [norm_nonneg d]

/--
**Structure of stabilizer groups and their stabilizer states.** Let `S` be an abelian subgroup
of the Pauli group `PauliGroup n` with `-I ∉ S`. Then every element of `S` squares to `I`; `S` is
generated by elements `M_1, …, M_r` whose binary vectors `(M j).vec ∈ F₂ⁿ × F₂ⁿ` are
linearly independent, so `S` has `2 ^ r` elements; the joint `+1` eigenspace `V_S` has
dimension `2 ^ (n - r)`; and when `r = n`, `V_S` is spanned by an ℓ²-unit vector, the
stabilizer state of `S`, which is determined up to a global phase: any two stabilizer
states of `S` differ by a scalar `c` with `‖c‖ = 1`.

The `r = n` generators are the rows of an `n × 2n` tableau with signs, as recorded by
`Cslib.CodingTheory.StabilizerTableau`; its computational-basis example is
`StabilizerTableau.stateSpace_ofBitString`.

Sources: R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6,
Section 20.1 (stabilizer states as the states fixed by `n` independent commuting Pauli
operators, with `-I` not a product of them); D. Gottesman, *Stabilizer codes and quantum
error correction*, PhD thesis, California Institute of Technology (1997),
arXiv:quant-ph/9705052, Sections 3.1–3.2; S. Aaronson and D. Gottesman, *Improved
simulation of stabilizer circuits*, Phys. Rev. A 70 (2004), 052328,
arXiv:quant-ph/0406196, Sections II–III (the tableau).
-/
public theorem stabilizer_group_state {n : ℕ} (S : Subgroup (PauliGroup n))
    (hS : IsStabilizerGroup S) :
    (∀ M : PauliGroup n, M ∈ S → M * M = 1)
      ∧ ∃ r : ℕ, ∃ M : Fin r → PauliGroup n, (∀ j, M j ∈ S)
        ∧ LinearIndependent (ZMod 2) (fun j => (M j).vec)
        ∧ S = Subgroup.closure (Set.range M)
        ∧ Nat.card ↥S = 2 ^ r
        ∧ Module.finrank ℂ (stabilizerCodeSpace S) = 2 ^ (n - r)
        ∧ (r = n → ∃ ψ : (Fin n → ZMod 2) → ℂ, IsStabilizerState S ψ
          ∧ ∀ φ : (Fin n → ZMod 2) → ℂ, IsStabilizerState S φ → ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ)
    := by
  have hsq : ∀ P : PauliGroup n, P ∈ S → P * P = 1 := by
    intro P hP
    apply scalar_eq_one S hS _ (S.mul_mem hP hP)
    rw [PauliGroup.vec_mul]
    exact Prod.ext (CSS.add_self_eq_zero _) (CSS.add_self_eq_zero _)
  obtain ⟨r, M, hM, hind, hgen, hcard⟩ := independent_generators S hS
  have hsqM : ∀ j, (M j).toMatrix * (M j).toMatrix = 1 := by
    intro j
    simpa only [← PauliGroup.toMatrix_mul, ← PauliGroup.toMatrix_one] using
      congrArg PauliGroup.toMatrix (hsq (M j) (hM j))
  have hcommM : ∀ j k, Commute (M j).toMatrix (M k).toMatrix := by
    intro j k
    change (M j).toMatrix * (M k).toMatrix = (M k).toMatrix * (M j).toMatrix
    rw [← PauliGroup.toMatrix_mul, ← PauliGroup.toMatrix_mul,
      hS.1 (M j) (M k) (hM j) (hM k)]
  have hdim : Module.finrank ℂ (stabilizerCodeSpace S) = 2 ^ (n - r) := by
    rw [codeSpace_eq S M hgen]
    exact StabilizerCode.finrank_stabilizerCode (fun j => (M j).x)
      (fun j => (M j).z) (fun j => Complex.I ^ (M j).phase.val) hsqM hcommM hind
  refine ⟨hsq, r, M, hM, hind, hgen, hcard, hdim, ?_⟩
  intro hr
  apply normalized_state S hS
  simpa only [hr, Nat.sub_self, pow_zero] using hdim

end Cslib.StabilizerGroupWanted
