/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.PauliGroup
public import CSLibExt.TheoryOfComputation.StabilizerGroup
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import QuantumInfo.States.Pure.Braket

import Mathlib.LinearAlgebra.StdBasis
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Graph states as stabilizer states

The definitions `WantedExt.QuantumInformation.GraphStateWanted.graphCorr`,
`WantedExt.QuantumInformation.GraphStateWanted.graphTableau`,
`WantedExt.QuantumInformation.GraphStateWanted.graphCZ`,
`WantedExt.QuantumInformation.GraphStateWanted.graphStateVec` and
`WantedExt.QuantumInformation.GraphStateWanted.graphZFlipVec` describe graph-state
correlation operators, their tableau, the controlled-Z circuit, the graph state it produces
from the uniform superposition, and the Z-flips `Z^μ |G⟩` of that graph state.

## Main results

* `WantedExt.QuantumInformation.GraphStateWanted.graphState_stabilizer` describes the
  generators, their stabilizer group, the normalized graph state, and its joint eigenbasis.

Sources:
- M. Hein, J. Eisert and H. J. Briegel, *Multiparty entanglement in graph states*, Phys. Rev.
  A 69 (2004), 062311, [arXiv:quant-ph/0307130](https://arxiv.org/abs/quant-ph/0307130), §II.B,
  equations (5)–(10) and the text following (7) on the joint eigenbasis.
- M. Van den Nest, J. Dehaene and B. De Moor, *Graphical description of the action of local
  Clifford transformations on graph states*, Phys. Rev. A 69 (2004), 022316,
  [arXiv:quant-ph/0308151](https://arxiv.org/abs/quant-ph/0308151), §§II.A–B (stabilizer generators
  and column convention).
-/

@[expose] public section

open scoped Matrix
open Cslib.CodingTheory
open Cslib.StabilizerGroupWanted

namespace WantedExt.QuantumInformation.GraphStateWanted

/-- **Correlation operator `K_a` of a graph state.** For a finite simple graph `G` on the qubits
`Fin n` and a vertex `a`, the operator `K_a = X_a ∏_{b ∈ N_a} Z_b`, as an element of the
`n`-qubit Pauli group (`Cslib.CodingTheory.PauliGroup`): `X` on qubit `a` and `Z` on exactly
the neighbours of `a`. The `x`-part is the `a`-th row of the identity matrix and the `z`-part
the `a`-th row of the adjacency matrix, so the tableau with these rows is `(I ∣ Γ)` written by
rows. -/
def graphCorr {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : Fin n) :
    PauliGroup n :=
  ⟨0, Pi.single a 1, fun b => if G.Adj a b then 1 else 0⟩

/-- **Stabilizer tableau of a graph state.** The tableau whose rows are the correlation
operators `graphCorr G a`: `(I ∣ Γ)` written by rows, with `Γ` the adjacency matrix. -/
def graphTableau {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    StabilizerTableau n :=
  ⟨graphCorr G⟩

/-- **Product of controlled-`Z` gates over the edges.** The diagonal operator on `n` qubits with
entry `(-1) ^ (∑_{a < b, G.Adj a b} v_a v_b)` at the basis state `|v⟩`: one controlled-`Z` gate
per unordered edge of `G`, contributing `(-1) ^ (v_a v_b)` each. -/
noncomputable def graphCZ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.of fun u v =>
    if u = v then
      (-1 : ℂ) ^ (∑ p ∈ Finset.univ.filter
        (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2),
        (u p.1).val * (u p.2).val)
    else 0

/-- **Graph state.** For a finite simple graph `G` on the qubits `Fin n`, the vector
`|G⟩ = ∏_{{a, b} ∈ E} CZ_ab |+⟩^{⊗ n}`: the product `graphCZ G` of one controlled-`Z` gate per
edge applied to `|+⟩^{⊗ n}`, the uniform superposition over `Fin n → ZMod 2`
(`uniform_superposition`), with every amplitude `1 / √2 ^ n`. -/
noncomputable def graphStateVec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (Fin n → ZMod 2) → ℂ :=
  graphCZ G *ᵥ (uniform_superposition (d := Fin n → ZMod 2)).vec

/-- **A `Z`-flip of the graph state.** For `μ : F₂ⁿ`, the vector `Z^μ |G⟩` obtained by applying
the phase flips `∏_a Z_a ^ μ_a` (the Pauli element `⟨0, 0, μ⟩`) to the graph state. -/
noncomputable def graphZFlipVec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → ZMod 2) : (Fin n → ZMod 2) → ℂ :=
  PauliGroup.toMatrix ⟨0, 0, μ⟩ *ᵥ graphStateVec G

private def edgeParity {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n → ZMod 2) : ZMod 2 :=
  ∑ p ∈ Finset.univ.filter
    (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2), u p.1 * u p.2

private theorem edge_sign {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n → ZMod 2) :
    (-1 : ℂ) ^ (∑ p ∈ Finset.univ.filter
      (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2),
      (u p.1).val * (u p.2).val) = CSS.sign (edgeParity G u) := by
  have hcast : ((∑ p ∈ Finset.univ.filter
      (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2),
      (u p.1).val * (u p.2).val : ℕ) : ZMod 2) = edgeParity G u := by
    simp only [edgeParity, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [← hcast, CSS.sign, ZMod.val_natCast]
  exact neg_one_pow_eq_pow_mod_two (R := ℂ) _

private theorem graphCZ_mulVec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ψ : (Fin n → ZMod 2) → ℂ) (u : Fin n → ZMod 2) :
    (graphCZ G *ᵥ ψ) u = CSS.sign (edgeParity G u) * ψ u := by
  simp [graphCZ, Matrix.mulVec, dotProduct, edge_sign]

private theorem graph_normalized {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ u, Complex.normSq (graphStateVec G u) = 1 := by
  simpa [graphStateVec, graphCZ_mulVec, CSS.sign, Complex.normSq_mul,
    map_pow, Ket.coe_fun_eq] using
    (uniform_superposition (d := Fin n → ZMod 2)).normalized

private def upperForm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n → ZMod 2) : ZMod 2 :=
  ∑ a, ∑ b, if a < b ∧ G.Adj a b then u a * v b else 0

private theorem edgeParity_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n → ZMod 2) : edgeParity G u = upperForm G u u := by
  simp only [edgeParity, upperForm, Finset.sum_filter, Fintype.sum_prod_type]

private theorem upperForm_add_left {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v w : Fin n → ZMod 2) : upperForm G (u + v) w = upperForm G u w + upperForm G v w := by
  simp only [upperForm, Pi.add_apply, add_mul, Finset.sum_add_distrib, ite_add_zero]

private theorem upperForm_add_right {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v w : Fin n → ZMod 2) : upperForm G u (v + w) = upperForm G u v + upperForm G u w := by
  simp only [upperForm, Pi.add_apply, mul_add, Finset.sum_add_distrib, ite_add_zero]

private theorem upperForm_single_left {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : Fin n) (u : Fin n → ZMod 2) : upperForm G (Pi.single a 1) u =
      ∑ b, if a < b ∧ G.Adj a b then u b else 0 := by
  classical
  unfold upperForm
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro c _
    simp [hb]
  · simp

private theorem upperForm_single_right {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : Fin n) (u : Fin n → ZMod 2) : upperForm G u (Pi.single a 1) =
      ∑ b, if b < a ∧ G.Adj b a then u b else 0 := by
  classical
  unfold upperForm
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_eq_single a]
  · simp
  · intro c _ hc
    simp [hc]
  · simp

private theorem edgeParity_shift {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : Fin n) (u : Fin n → ZMod 2) : edgeParity G (u + Pi.single a 1) =
      edgeParity G u + (fun b => if G.Adj a b then (1 : ZMod 2) else 0) ⬝ᵥ u := by
  rw [edgeParity_eq, upperForm_add_left, upperForm_add_right, upperForm_add_right,
    upperForm_single_left, upperForm_single_right, upperForm_single_left]
  have hz : (∑ b, if a < b ∧ G.Adj a b then (Pi.single a 1 : Fin n → ZMod 2) b else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    by_cases h : b = a
    · subst b
      simp
    · simp [h]
  rw [hz, add_zero, ← edgeParity_eq, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro b _
  rcases lt_trichotomy a b with hab | rfl | hba
  · simp [hab, not_lt_of_gt hab, G.adj_comm b a, ite_mul]
  · simp
  · simp [hba, not_lt_of_gt hba, G.adj_comm b a, ite_mul]

private theorem corr_square {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : Fin n) : graphCorr G a * graphCorr G a = 1 := by
  apply PauliGroup.ext
  · change 0 + 0 + 2 * (((fun b => if G.Adj a b then (1 : ZMod 2) else 0) ⬝ᵥ
      Pi.single a 1).val : ZMod 4) = 0
    simp
  · change (Pi.single a 1 : Fin n → ZMod 2) + Pi.single a 1 = 0
    exact CSS.add_self_eq_zero _
  · change (fun b => if G.Adj a b then (1 : ZMod 2) else 0) +
      (fun b => if G.Adj a b then 1 else 0) = 0
    exact CSS.add_self_eq_zero _

private theorem corr_symplectic {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a b : Fin n) : PauliGroup.symplecticForm n (graphCorr G a).vec
      (graphCorr G b).vec = 0 := by
  rw [PauliGroup.symplecticForm_apply]
  change Pi.single a (1 : ZMod 2) ⬝ᵥ (fun c => if G.Adj b c then 1 else 0) +
    Pi.single b 1 ⬝ᵥ (fun c => if G.Adj a c then 1 else 0) = 0
  simp only [single_dotProduct, one_mul]
  simp only [G.adj_comm b a]
  exact CharTwo.add_self_eq_zero _

private theorem corr_independent {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    LinearIndependent (ZMod 2) (fun a => (graphCorr G a).vec) := by
  exact (Pi.linearIndependent_single_one (Fin n) (ZMod 2)).of_comp
    (LinearMap.fst (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2))

private theorem corr_codeSpace {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (graphTableau G).stateSpace =
      stabilizerCodeSpace (Subgroup.closure (Set.range (graphCorr G))) := by
  classical
  ext ψ
  rw [StabilizerTableau.mem_stateSpace_iff]
  simp only [stabilizerCodeSpace, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro h P
    refine Subgroup.closure_induction
      (p := fun Q _ => Q.toMatrix *ᵥ ψ = ψ) ?_ ?_ ?_ ?_ P.property
    · rintro _ ⟨a, rfl⟩
      exact h a
    · simp [PauliGroup.toMatrix_one]
    · intro P Q _ _ hP hQ
      rw [PauliGroup.toMatrix_mul, ← Matrix.mulVec_mulVec, hQ, hP]
    · intro P _ hP
      apply_fun (fun v => P⁻¹.toMatrix *ᵥ v) at hP
      simpa only [Matrix.mulVec_mulVec, ← PauliGroup.toMatrix_mul,
        inv_mul_cancel, PauliGroup.toMatrix_one, Matrix.one_mulVec] using hP.symm
  · intro h a
    exact h ⟨graphCorr G a, Subgroup.subset_closure (Set.mem_range_self a)⟩

private theorem corr_group {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    IsStabilizerGroup (Subgroup.closure (Set.range (graphCorr G))) := by
  classical
  let S := Subgroup.closure (Set.range (graphCorr G))
  have hc : ∀ a b, Commute (graphCorr G a) (graphCorr G b) :=
    fun a b => (PauliGroup.commute_iff _ _).mpr (corr_symplectic G a b)
  have hdim : Module.finrank ℂ (graphTableau G).stateSpace = 1 :=
    StabilizerTableau.finrank_stateSpace _ (corr_square G) (corr_symplectic G)
      (corr_independent G)
  have hn : Nontrivial (graphTableau G).stateSpace :=
    Module.finrank_pos_iff.mp (by rw [hdim]; decide)
  let := hn
  obtain ⟨ψ, hψ⟩ := exists_ne (0 : (graphTableau G).stateSpace)
  refine ⟨?_, ?_⟩
  · have hcomm : IsMulCommutative S := Subgroup.isMulCommutative_closure
      (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _; exact hc a b)
    let := hcomm
    intro P Q hP hQ
    exact setLike_mul_comm hP hQ
  · intro hminus
    have hmem : ψ.val ∈ stabilizerCodeSpace S := corr_codeSpace G ▸ ψ.property
    have hf : (⟨2, 0, 0⟩ : PauliGroup n).toMatrix *ᵥ ψ.val = ψ.val := by
      simp only [stabilizerCodeSpace, Submodule.mem_iInf, LinearMap.mem_ker,
        LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.id_apply, sub_eq_zero]
        at hmem
      exact hmem ⟨⟨2, 0, 0⟩, hminus⟩
    have hm : (⟨2, 0, 0⟩ : PauliGroup n).toMatrix = -1 := by
      change Complex.I ^ (2 : ZMod 4).val • CSS.pauli 0 0 = -1
      have h0 : CSS.pauli (0 : Fin n → ZMod 2) 0 = 1 := by
        have h := PauliGroup.toMatrix_one (n := n)
        change Complex.I ^ (0 : ZMod 4).val • CSS.pauli 0 0 = 1 at h
        simpa only [ZMod.val_zero, pow_zero, one_smul] using h
      have hv : (2 : ZMod 4).val = 2 := rfl
      rw [h0, hv, pow_two, Complex.I_mul_I, neg_smul, one_smul]
    rw [hm, Matrix.neg_mulVec, Matrix.one_mulVec] at hf
    apply hψ
    apply Subtype.ext
    funext x
    have hx := congrFun hf x
    change -ψ.val x = ψ.val x at hx
    change ψ.val x = 0
    linear_combination (-1 / 2 : ℂ) * hx

private theorem corr_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Nat.card ↥(Subgroup.closure (Set.range (graphCorr G))) = 2 ^ n := by
  obtain ⟨_, r, M, hM, hind, _, hcard, hdim, _⟩ :=
    stabilizer_group_state _ (corr_group G)
  have hsq : ∀ j, M j * M j = 1 := fun j =>
    (stabilizer_group_state _ (corr_group G)).1 _ (hM j)
  have hc : ∀ j k, Commute (M j) (M k) := fun j k =>
    (corr_group G).1 _ _ (hM j) (hM k)
  have hsqM : ∀ j, StabilizerCode.generator (fun j => (M j).x) (fun j => (M j).z)
      (fun j => Complex.I ^ (M j).phase.val) j *
      StabilizerCode.generator (fun j => (M j).x) (fun j => (M j).z)
      (fun j => Complex.I ^ (M j).phase.val) j = 1 := by
    intro j
    change (M j).toMatrix * (M j).toMatrix = 1
    rw [← PauliGroup.toMatrix_mul, hsq, PauliGroup.toMatrix_one]
  have hcM : ∀ j k, Commute
      (StabilizerCode.generator (fun j => (M j).x) (fun j => (M j).z)
        (fun j => Complex.I ^ (M j).phase.val) j)
      (StabilizerCode.generator (fun j => (M j).x) (fun j => (M j).z)
        (fun j => Complex.I ^ (M j).phase.val) k) := by
    intro j k
    change Commute (M j).toMatrix (M k).toMatrix
    exact (PauliGroup.commute_toMatrix_iff _ _).mpr
      ((PauliGroup.commute_iff _ _).mp (hc j k))
  have hle : r ≤ n := StabilizerCode.le_of_linearIndependent hsqM hcM hind
  have hone : Module.finrank ℂ (graphTableau G).stateSpace = 1 :=
    StabilizerTableau.finrank_stateSpace _ (corr_square G) (corr_symplectic G)
      (corr_independent G)
  rw [corr_codeSpace G, hdim] at hone
  have hz : n - r = 0 := Nat.pow_right_injective (by decide : 1 < 2)
    (hone.trans (pow_zero 2).symm)
  have hr : r = n := Nat.le_antisymm hle (Nat.sub_eq_zero_iff_le.mp hz)
  simpa only [hr] using hcard

private theorem corr_fixes {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : Fin n) : (graphCorr G a).toMatrix *ᵥ graphStateVec G = graphStateVec G := by
  funext u
  have hd : (fun b => if G.Adj a b then (1 : ZMod 2) else 0) ⬝ᵥ Pi.single a 1 = 0 := by
    simp
  have hu : (uniform_superposition (d := Fin n → ZMod 2)).vec (u + Pi.single a 1) =
      (uniform_superposition (d := Fin n → ZMod 2)).vec u := rfl
  simp only [graphCorr, PauliGroup.toMatrix, ZMod.val_zero, pow_zero, one_smul,
    CSS.pauli_mulVec_apply, dotProduct_add, hd, add_zero, graphStateVec, graphCZ_mulVec]
  rw [hu, edgeParity_shift, CSS.sign_add]
  linear_combination (CSS.sign (edgeParity G u) *
    (uniform_superposition (d := Fin n → ZMod 2)).vec u) *
    CSS.sign_mul_self ((fun b => if G.Adj a b then (1 : ZMod 2) else 0) ⬝ᵥ u)

private theorem corr_state {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    IsStabilizerState (Subgroup.closure (Set.range (graphCorr G))) (graphStateVec G) := by
  have hmem : graphStateVec G ∈ (graphTableau G).stateSpace :=
    (StabilizerTableau.mem_stateSpace_iff _ _).mpr (corr_fixes G)
  have hdim : Module.finrank ℂ (graphTableau G).stateSpace = 1 :=
    StabilizerTableau.finrank_stateSpace _ (corr_square G) (corr_symplectic G)
      (corr_independent G)
  have hne : graphStateVec G ≠ 0 := by
    intro h
    have hn := graph_normalized G
    simp only [h, Pi.zero_apply, Complex.normSq_zero, Finset.sum_const_zero] at hn
    exact zero_ne_one hn
  refine ⟨corr_group G, graph_normalized G, ?_⟩
  rw [← corr_codeSpace G]
  exact eq_span_singleton_of_mem_of_finrank_eq_one hdim hmem hne

private theorem graphZFlip_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ u : Fin n → ZMod 2) : graphZFlipVec G μ u = CSS.sign (μ ⬝ᵥ u) * graphStateVec G u := by
  simp [graphZFlipVec, PauliGroup.toMatrix, CSS.pauli_mulVec_apply]

private theorem corr_eigen {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → ZMod 2) (a : Fin n) : (graphCorr G a).toMatrix *ᵥ graphZFlipVec G μ =
      (-1 : ℂ) ^ (μ a).val • graphZFlipVec G μ := by
  have hc := PauliGroup.toMatrix_mul_toMatrix (graphCorr G a) (⟨0, 0, μ⟩ : PauliGroup n)
  simp only [PauliGroup.symplecticForm_apply, graphCorr, PauliGroup.vec,
    single_dotProduct, one_mul, zero_dotProduct, add_zero] at hc
  change (graphCorr G a).toMatrix * (⟨0, 0, μ⟩ : PauliGroup n).toMatrix =
    CSS.sign (μ a) • ((⟨0, 0, μ⟩ : PauliGroup n).toMatrix * (graphCorr G a).toMatrix) at hc
  unfold graphZFlipVec
  rw [Matrix.mulVec_mulVec, hc, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, corr_fixes]
  rfl

private theorem graphZFlip_inner {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ ν : Fin n → ZMod 2) : ∑ u, star (graphZFlipVec G μ u) * graphZFlipVec G ν u =
      if μ = ν then 1 else 0 := by
  classical
  let c := (uniform_superposition (d := Fin n → ZMod 2)).vec 0
  have hsum : (∑ u, star (graphZFlipVec G μ u) * graphZFlipVec G ν u) =
      (star c * c) * ∑ u, CSS.sign ((μ + ν) ⬝ᵥ u) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    have hu : (uniform_superposition (d := Fin n → ZMod 2)).vec u = c := rfl
    simp only [graphZFlip_apply, graphStateVec, graphCZ_mulVec, star_mul,
      CSS.star_sign, add_dotProduct, CSS.sign_add, hu]
    linear_combination (star c * c * CSS.sign (μ ⬝ᵥ u) * CSS.sign (ν ⬝ᵥ u)) *
      CSS.sign_mul_self (edgeParity G u)
  by_cases h : μ = ν
  · subst ν
    have heach : ∀ u, star (graphZFlipVec G μ u) * graphZFlipVec G μ u =
        (Complex.normSq (graphStateVec G u) : ℂ) := by
      intro u
      rw [graphZFlip_apply, star_mul, CSS.star_sign, Complex.normSq_eq_conj_mul_self]
      change star (graphStateVec G u) * CSS.sign (μ ⬝ᵥ u) *
        (CSS.sign (μ ⬝ᵥ u) * graphStateVec G u) =
        star (graphStateVec G u) * graphStateVec G u
      linear_combination (star (graphStateVec G u) * graphStateVec G u) *
        CSS.sign_mul_self (μ ⬝ᵥ u)
    simp only [ite_true, heach, ← Complex.ofReal_sum]
    rw [graph_normalized, Complex.ofReal_one]
  · rw [ite_eq_right h, hsum]
    have hne : μ + ν ≠ 0 := by
      intro hz
      apply h
      have he : (μ + ν) + ν = ν := by rw [hz, zero_add]
      simpa only [add_assoc, CSS.add_self_eq_zero, add_zero] using he
    obtain ⟨a, ha⟩ : ∃ a, (μ + ν) a ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    have hzero := CSS.sum_sign_eq_zero (⊤ : LinearCode (ZMod 2) (Fin n))
      (u := μ + ν) ⟨Pi.single a 1, by trivial, by simpa using ha⟩
    have hs : (∑ u, CSS.sign ((μ + ν) ⬝ᵥ u)) = 0 := by
      simpa only [Submodule.mem_top, ite_true, dotProduct_comm] using hzero
    rw [hs, mul_zero]

private theorem graphZFlip_basis {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ B : Module.Basis (Fin n → ZMod 2) ℂ ((Fin n → ZMod 2) → ℂ),
      ∀ μ, B μ = graphZFlipVec G μ := by
  classical
  have hind : LinearIndependent ℂ (graphZFlipVec G) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc μ
    have h := congrArg (fun v => ∑ u, star (graphZFlipVec G μ u) * v u) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero] at h
    simp_rw [Finset.mul_sum] at h
    rw [Finset.sum_comm] at h
    simp_rw [mul_left_comm (star _) (c _), ← Finset.mul_sum, graphZFlip_inner] at h
    simpa using h
  let B := basisOfLinearIndependentOfCardEqFinrank hind
    (by simp only [Module.finrank_fintype_fun_eq_card])
  exact ⟨B, fun μ =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hind _) μ⟩

/-- **Graph states are stabilizer states.** Let `G` be a finite simple graph on the `n` qubits
`Fin n`, with neighbourhoods `N_a = {b | G.Adj a b}`. For each vertex `a`, the correlation
operator `K_a = X_a ∏_{b ∈ N_a} Z_b` (`graphCorr G a`) is an element of the `n`-qubit Pauli
group, and the stabilizer tableau with rows `K_a` (`graphTableau G`) is `(I ∣ Γ)` written by
rows, with `Γ` the adjacency matrix (a definitional unfolding of `graphTableau`). The `K_a`
square to `1`, commute pairwise, and their binary vectors are linearly independent; hence they
generate a stabilizer group (`IsStabilizerGroup`) of order `2 ^ n`, whose joint `+1` eigenspace
is the state space of the tableau. The graph state `|G⟩` (`graphStateVec G`), equivalently the
product `∏_{{a, b} ∈ E} CZ_ab` of one controlled-`Z` gate per edge applied to `|+⟩^{⊗ n}`
(`graphCZ G` applied to `uniform_superposition`), is its chosen normalized stabilizer state
(`IsStabilizerState`),
the chosen normalized joint `+1` eigenvector of all `K_a`. The vectors `Z^μ |G⟩`
(`graphZFlipVec G μ`), indexed by `μ ∈ F₂ⁿ`, form a basis of joint eigenvectors; the eigenvalue
of `K_a` on the vector labelled by `μ` is `(-1) ^ μ_a`. Finiteness `|V| = n` is built in by
indexing the qubits by `Fin n`.

Source: M. Hein, J. Eisert and H. J. Briegel, *Multiparty entanglement in graph states*, Phys. Rev.
A 69 (2004), 062311, [arXiv:quant-ph/0307130](https://arxiv.org/abs/quant-ph/0307130), §II.B,
equations (5)–(10) and the text following (7) on the joint eigenbasis.

Source: M. Van den Nest, J. Dehaene and B. De Moor, *Graphical description of the action of local
Clifford transformations on graph states*, Phys. Rev. A 69 (2004), 022316,
[arXiv:quant-ph/0308151](https://arxiv.org/abs/quant-ph/0308151), §§II.A–B (stabilizer generators
and column convention). -/
public theorem graphState_stabilizer {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∀ a, (graphTableau G).row a = ⟨0, Pi.single a 1, fun b => if G.Adj a b then 1 else 0⟩)
      ∧ (∀ a, graphCorr G a * graphCorr G a = 1)
      ∧ (∀ a b, Commute (graphCorr G a) (graphCorr G b))
      ∧ LinearIndependent (ZMod 2) (fun a => (graphCorr G a).vec)
      ∧ IsStabilizerGroup (Subgroup.closure (Set.range (graphCorr G)))
      ∧ Nat.card ↥(Subgroup.closure (Set.range (graphCorr G))) = 2 ^ n
      ∧ (graphTableau G).stateSpace
        = stabilizerCodeSpace (Subgroup.closure (Set.range (graphCorr G)))
      ∧ IsStabilizerState (Subgroup.closure (Set.range (graphCorr G))) (graphStateVec G)
      ∧ (∀ μ a, (graphCorr G a).toMatrix *ᵥ graphZFlipVec G μ
        = (-1 : ℂ) ^ (μ a).val • graphZFlipVec G μ)
      ∧ ∃ B : Module.Basis (Fin n → ZMod 2) ℂ ((Fin n → ZMod 2) → ℂ),
        ∀ μ, B μ = graphZFlipVec G μ
    := by
  exact ⟨fun _ => rfl, corr_square G,
    fun a b => (PauliGroup.commute_iff _ _).mpr (corr_symplectic G a b),
    corr_independent G, corr_group G, corr_card G, corr_codeSpace G,
    corr_state G, corr_eigen G, graphZFlip_basis G⟩

end WantedExt.QuantumInformation.GraphStateWanted
