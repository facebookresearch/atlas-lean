/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Channels
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Optimal single-copy concentration of a Bell pair

## i. Overview

For a pure two-qubit input with smaller squared Schmidt coefficient $\lambda$, the greatest
probability of obtaining a maximally entangled pair by finite adaptive local measurements and
classical communication is $2\lambda$. The target need not be a fixed Bell vector.

## ii. Key results

* `BellConcentration.Protocol` defines finite adaptive local protocols using rectangular Kraus
  instruments, including branch-dependent continuations and local dimensions.
* `BellConcentration.branch_budget` proves conservation of total probability and the average
  monotone bound over the leaves of any such protocol on a two-qubit ket.
* `BellConcentration.bell_concentration` gives the optimal success probability and a two-outcome
  filter on Alice's side attaining it without further operations.

## iii. Table of contents

* A. Subnormalized pure states and local protocol trees
* B. The monotone at a local measurement
* C. The Bell target and the two-qubit bound
* D. Attainment by a local filter

## iv. References

G. Vidal, *Entanglement of pure states for a single copy*, Physical Review Letters 83 (1999),
1046–1049, [DOI](https://doi.org/10.1103/PhysRevLett.83.1046), read in arXiv:quant-ph/9902033v2,
(1)–(3) and the paragraph after (3), p. 1, (4)–(5), p. 2, and (15)–(16), p. 3. Vidal credits
Lo and Popescu [4] for the maximally entangled target and Bose, Vedral and Knight [7] for the
two-qubit single-pair monotone; these earlier works were not consulted here. This file treats
only a two-qubit input and a maximally entangled two-qubit output.
-/

@[expose] public section

noncomputable section

open Matrix Complex
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace BellConcentration

local notation "Amp" => (fun a b : ℕ ↦ Matrix (Fin a) (Fin b) ℂ)
local notation "Q" => Fin 2

variable {a b r : ℕ}

/-! ## A. Subnormalized pure states and local protocol trees -/

/-- **Weight of a pure branch.** For a subnormalized coefficient matrix $X$ with Alice indexing
rows and Bob indexing columns, $\operatorname{Tr}(XX^*)=\|X\|_F^2$ is the probability weight.
The matrix $XX^*$ is Alice's unnormalized marginal.

Source: G. Vidal, *Entanglement of pure states for a single copy*, Physical Review Letters 83
(1999), 1046–1049, [DOI](https://doi.org/10.1103/PhysRevLett.83.1046), read in
[arXiv:quant-ph/9902033v2, (1), p. 1; (5), p. 2](https://arxiv.org/pdf/quant-ph/9902033v2#page=1).
The unnormalized coefficient-matrix convention for protocol branches is defined here. -/
def branchWeight (X : Amp a b) : ℝ := (X * Xᴴ).trace.re

/-- **Schmidt tail weight of a pure branch.** Subtract the spectral norm of $XX^*$ from its
trace. This removes the largest unnormalized squared Schmidt coefficient. For a normalized
qubit pair the remaining weight is its smaller squared Schmidt coefficient; a zero branch
contributes zero without a normalization convention.

Source: G. Vidal, *Entanglement of pure states for a single copy*, Physical Review Letters 83
(1999), 1046–1049, [DOI](https://doi.org/10.1103/PhysRevLett.83.1046), read in
[arXiv:quant-ph/9902033v2, (4)–(5), p. 2](https://arxiv.org/pdf/quant-ph/9902033v2#page=2),
for the Schmidt tail $E_2$, here multiplied by the branch weight. -/
def tailWeight (X : Amp a b) : ℝ := branchWeight X - ‖X * Xᴴ‖

/-- **Finite adaptive local operations and classical communication on a pure state.** The indices
are the current local dimensions. A leaf stops. At an Alice or Bob node, choose a finite family
of rectangular local Kraus matrices with $\sum_j K_j^*K_j=I$. The observed outcome $j$ selects
its own output dimension and continuation; the other party's space does not change. Successive
nodes may act on either side. Rectangular maps permit local enlargement or reduction. Each
recorded outcome has one Kraus operator: several Kraus indices can be communicated separately
and their continuations can ignore the extra index. This is a finite tree, not an asymptotic
or infinite-round model. At terminal leaves success will mean a positive-weight maximally
entangled two-qubit output, not necessarily a fixed Bell vector.

Source: G. Vidal, *Entanglement of pure states for a single copy*, Physical Review Letters 83
(1999), 1046–1049, [DOI](https://doi.org/10.1103/PhysRevLett.83.1046), read in
[arXiv:quant-ph/9902033v2, theorem (3), p. 1](https://arxiv.org/pdf/quant-ph/9902033v2#page=1)
for the optimization over local strategies. The finite Kraus-tree model is defined here. -/
inductive Protocol : ℕ → ℕ → Type where
  | stop {a b : ℕ} : Protocol a b
  | alice {a b : ℕ} (r : ℕ) (out : Fin r → ℕ) (K : ∀ j, Amp (out j) a)
      (complete : ∑ j, (K j)ᴴ * K j = 1) (along : ∀ j, Protocol (out j) b) : Protocol a b
  | bob {a b : ℕ} (r : ℕ) (out : Fin r → ℕ) (K : ∀ j, Amp (out j) b)
      (complete : ∑ j, (K j)ᴴ * K j = 1) (along : ∀ j, Protocol a (out j)) : Protocol a b

/-- **Total of a pure-state quantity over terminal branches.** Propagate the subnormalized
coefficient matrix down a finite local protocol. Alice's outcome matrix acts as $X\mapsto K_jX$
and Bob's as $X\mapsto XK_j^{\mathsf T}$ (transpose, not adjoint). Sum the supplied function of
those matrices at the leaves. No division by the probability of a null outcome occurs.

Source: G. Vidal, *Entanglement of pure states for a single copy*, Physical Review Letters 83
(1999), 1046–1049, [DOI](https://doi.org/10.1103/PhysRevLett.83.1046), read in
[arXiv:quant-ph/9902033v2, (4)–(5), p. 2](https://arxiv.org/pdf/quant-ph/9902033v2#page=2)
for summing contributions from measurement outcomes. The tree recursion is defined here. -/
def Protocol.leafSum (score : {a b : ℕ} → Amp a b → ℝ) :
    {a b : ℕ} → Protocol a b → Amp a b → ℝ
  | _, _, .stop, X => score X
  | _, _, .alice _ _ K _ ts, X => ∑ j, Protocol.leafSum score (ts j) (K j * X)
  | _, _, .bob _ _ K _ ts, X => ∑ j, Protocol.leafSum score (ts j) (X * (K j)ᵀ)

/-! ## B. The monotone at a local measurement -/

private lemma gram_norm (X : Amp a b) : ‖X * Xᴴ‖ = ‖Xᴴ * X‖ := by
  calc
    ‖X * Xᴴ‖ = ‖Xᴴᴴ * Xᴴ‖ := by rw [Matrix.conjTranspose_conjTranspose]
    _ = _ := by
      rw [Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.l2_opNorm_conjTranspose_mul_self,
        Matrix.l2_opNorm_conjTranspose]

private lemma eigen_norm {A : Amp a a} (h : A.IsHermitian) :
    ‖A‖ = ‖fun i ↦ (h.eigenvalues i : ℂ)‖ := by
  conv_lhs => rw [h.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]; rfl

private lemma tr_eigs {A : Amp a a} (h : A.IsHermitian) : A.trace.re = ∑ i, h.eigenvalues i := by
  rw [h.trace_eq_sum_eigenvalues]; simp

private lemma pos_tr {A : Amp a a} (h : A.PosSemidef) : ‖A‖ ≤ A.trace.re := by
  rw [eigen_norm h.1, tr_eigs h.1]
  have nn := h.eigenvalues_nonneg
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ ↦ nn i))).mpr
  intro i; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nn i)]
  exact Finset.single_le_sum (fun j _ ↦ nn j) (Finset.mem_univ i)

private lemma tail_nonneg (X : Amp a b) : 0 ≤ tailWeight X :=
  sub_nonneg.mpr (pos_tr (posSemidef_self_mul_conjTranspose X))

private lemma weight_nonneg (X : Amp a b) : 0 ≤ branchWeight X :=
  le_trans (norm_nonneg _) (pos_tr (posSemidef_self_mul_conjTranspose X))

-- Use the marginal of the party *not* acting: the child Grams sum to the parent Gram.
private lemma sumGramA (d : Fin r → ℕ) (K : ∀ j, Amp (d j) a)
    (hc : ∑ j, (K j)ᴴ * K j = 1) (X : Amp a b) : ∑ j, (K j * X)ᴴ * (K j * X) = Xᴴ * X := by
  simp_rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc (Xᴴ * (K _)ᴴ), Matrix.mul_assoc Xᴴ (K _)ᴴ]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hc, Matrix.mul_one]

private lemma sumGramB (d : Fin r → ℕ) (K : ∀ j, Amp (d j) b)
    (hc : ∑ j, (K j)ᴴ * K j = 1) (X : Amp a b) :
    ∑ j, (X * (K j)ᵀ) * (X * (K j)ᵀ)ᴴ = X * Xᴴ := by
  have ht := congrArg Matrix.transpose hc
  have h (j : Fin r) : ((K j)ᴴ * K j)ᵀ = (K j)ᵀ * ((K j)ᵀ)ᴴ := by rw [Matrix.transpose_mul]; rfl
  rw [Matrix.transpose_sum] at ht; simp_rw [h] at ht; rw [Matrix.transpose_one] at ht
  simp_rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc (X * (K _)ᵀ), Matrix.mul_assoc X (K _)ᵀ]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ht, Matrix.mul_one]

private lemma sumTA (d : Fin r → ℕ) (K : ∀ j, Amp (d j) a)
    (hc : ∑ j, (K j)ᴴ * K j = 1) (X : Amp a b) : ∑ j, tailWeight (K j * X) ≤ tailWeight X := by
  have g := sumGramA d K hc X
  have tr := congrArg (fun M : Amp b b ↦ M.trace.re) g
  simp only [Matrix.trace_sum, Complex.re_sum] at tr
  simp_rw [tailWeight, branchWeight, gram_norm, Matrix.trace_mul_comm (K _ * X)]
  rw [Finset.sum_sub_distrib, tr, Matrix.trace_mul_comm X, g.symm]
  linarith only [norm_sum_le (Finset.univ : Finset (Fin r)) (fun j ↦ (K j * X)ᴴ * (K j * X))]

private lemma sumTB (d : Fin r → ℕ) (K : ∀ j, Amp (d j) b)
    (hc : ∑ j, (K j)ᴴ * K j = 1) (X : Amp a b) : ∑ j, tailWeight (X * (K j)ᵀ) ≤ tailWeight X := by
  have g := sumGramB d K hc X
  have tr := congrArg (fun M : Amp a a ↦ M.trace.re) g
  simp only [Matrix.trace_sum, Complex.re_sum] at tr
  simp only [tailWeight, branchWeight, Finset.sum_sub_distrib]; rw [tr]
  apply sub_le_sub_left; rw [← g]; exact norm_sum_le ..

private lemma payload (t : Protocol a b) (X : Amp a b) : t.leafSum tailWeight X ≤ tailWeight X := by
  induction t with
  | stop => exact le_rfl
  | alice r d K hc ts ih => exact (Finset.sum_le_sum (fun j _ ↦ ih j _)).trans (sumTA d K hc X)
  | bob r d K hc ts ih => exact (Finset.sum_le_sum (fun j _ ↦ ih j _)).trans (sumTB d K hc X)

private lemma leaf_weight (t : Protocol a b) (X : Amp a b) :
    t.leafSum branchWeight X = branchWeight X := by
  induction t with
  | stop => rfl
  | alice r d K hc ts ih =>
    simp only [Protocol.leafSum, ih, branchWeight]
    have he := congrArg (fun M : Amp _ _ ↦ M.trace.re) (sumGramA d K hc X)
    simpa only [Matrix.trace_sum, Complex.re_sum, Matrix.trace_mul_comm (K _ * X)ᴴ,
      Matrix.trace_mul_comm Xᴴ] using he
  | bob r d K hc ts ih =>
    simp only [Protocol.leafSum, ih, branchWeight]
    have he := congrArg (fun M : Amp _ _ ↦ M.trace.re) (sumGramB d K hc X)
    simpa only [Matrix.trace_sum, Complex.re_sum] using he

/-! ## C. The Bell target and the two-qubit bound -/

/-- **Successful maximally entangled qubit output.** Both output dimensions are two and the
branch has positive weight $p$. Its Alice marginal is $(p/2)I$, so after normalization the pure
output has two equal squared Schmidt coefficients. Every maximally entangled qubit pair counts;
there is no requirement to output the particular vector $\Phi^+$.

Source: G. Vidal, *Entanglement of pure states for a single copy*, Physical Review Letters 83
(1999), 1046–1049, [DOI](https://doi.org/10.1103/PhysRevLett.83.1046), read in
[arXiv:quant-ph/9902033v2, theorem (3) and following paragraph,
p. 1](https://arxiv.org/pdf/quant-ph/9902033v2#page=1).
The criterion on subnormalized outputs in arbitrary local bases is defined here. -/
def IsBell (X : Amp a b) : Prop := a = 2 ∧ b = 2 ∧ 0 < branchWeight X ∧
  X * Xᴴ = ((branchWeight X / 2 : ℝ) : ℂ) • (1 : Amp a a)

private def credit (X : Amp a b) : ℝ := by classical exact if IsBell X then branchWeight X else 0

/-- **Success probability of a finite local protocol.** With a normalized pure input as a
coefficient matrix, add the Born weights of exactly those leaves that are maximally entangled
two-qubit outputs. All unsuccessful and zero-weight branches contribute zero.

Source: G. Vidal, *Entanglement of pure states for a single copy*, Physical Review Letters 83
(1999), 1046–1049, [DOI](https://doi.org/10.1103/PhysRevLett.83.1046), read in
[arXiv:quant-ph/9902033v2, (3)–(5), pp. 1–2](https://arxiv.org/pdf/quant-ph/9902033v2#page=1).
This sums the successful leaves of the finite Kraus-tree model defined here. -/
def Protocol.successProbability (t : Protocol a b) (X : Amp a b) : ℝ := by
  classical exact t.leafSum (fun Z ↦ if IsBell Z then branchWeight Z else 0) X

private lemma credit_le (X : Amp a b) : credit X ≤ 2 * tailWeight X := by
  classical
  by_cases h : IsBell X
  · obtain ⟨rfl, rfl, hp, hh⟩ := h
    rw [credit, ite_eq_left (show IsBell X from ⟨rfl, rfl, hp, hh⟩), tailWeight, hh, norm_smul,
      norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < branchWeight X / 2)]
    linarith
  · rw [credit, ite_eq_right h]; linarith [tail_nonneg X]

private lemma sum_le (t : Protocol a b) (X : Amp a b) :
    t.leafSum credit X ≤ 2 * t.leafSum tailWeight X := by
  induction t with
  | stop => exact credit_le _
  | alice r d K hc ts ih =>
    simp only [Protocol.leafSum, Finset.mul_sum]; exact Finset.sum_le_sum (fun j _ ↦ ih j _)
  | bob r d K hc ts ih =>
    simp only [Protocol.leafSum, Finset.mul_sum]; exact Finset.sum_le_sum (fun j _ ↦ ih j _)

private lemma ps (X : Amp 2 2) : (X * Xᴴ).PosSemidef := posSemidef_self_mul_conjTranspose X
private def val (X : Amp 2 2) := (ps X).1.eigenvalues
private def small (X : Amp 2 2) := min (val X 0) (val X 1)

private lemma t_small (X : Amp 2 2) : tailWeight X = small X := by
  have nn (i : Q) : 0 ≤ val X i := (ps X).eigenvalues_nonneg i
  have hm : ‖fun i ↦ ((val X i : ℝ) : ℂ)‖ = max (val X 0) (val X 1) := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg ((nn 0).trans (le_max_left ..))).mpr
      intro i; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nn i)]; fin_cases i
      · exact le_max_left ..
      · exact le_max_right ..
    · have bound (i : Q) := norm_le_pi_norm (fun j ↦ (val X j : ℂ)) i
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nn _)] at bound
      exact max_le (bound 0) (bound 1)
  unfold tailWeight branchWeight
  rw [tr_eigs (ps X).1, eigen_norm (ps X).1, Fin.sum_univ_two]
  change val X 0 + val X 1 - ‖fun i ↦ (val X i : ℂ)‖ = _
  rw [hm, small]; linarith [min_add_max (val X 0) (val X 1)]

private lemma upper (X : Amp 2 2) (t : Protocol 2 2) : t.leafSum credit X ≤ 2 * small X := by
  rw [← t_small]; exact (sum_le t X).trans (by linarith only [payload t X])

private lemma credit_nn (X : Amp a b) : 0 ≤ credit X := by
  classical unfold credit; split_ifs
  · exact weight_nonneg _
  · rfl

/-- **Pure-state coefficient matrix.** The $(i,j)$ entry is the amplitude of the bipartite ket
on the computational basis pair $(i,j)$, with no conjugation. Alice's reduced density matrix
is thus $XX^*$.

Source: G. Vidal, *Entanglement of pure states for a single copy*, Physical Review Letters 83
(1999), 1046–1049, [DOI](https://doi.org/10.1103/PhysRevLett.83.1046), read in
[arXiv:quant-ph/9902033v2, (1)–(2), p. 1](https://arxiv.org/pdf/quant-ph/9902033v2#page=1).
The coefficient matrix here allows any input basis, not only a Schmidt basis. -/
def coefficientMatrix (ψ : Ket (Fin a × Fin b)) : Amp a b := Matrix.of fun i j ↦ ψ (i,j)

private lemma normalized (ψ : Ket (Fin a × Fin b)) : branchWeight (coefficientMatrix ψ) = 1 := by
  have h := ψ.normalized; rw [Fintype.sum_prod_type] at h
  unfold branchWeight
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    coefficientMatrix, Matrix.of_apply, Complex.star_def, Complex.mul_conj, Complex.re_sum,
    Complex.ofReal_re]; exact h

/-- **Smaller squared Schmidt coefficient.** For a pure two-qubit ket with coefficient matrix
$X$, this is the smaller eigenvalue of $XX^*$. It is zero for a product ket and one half for
a maximally entangled ket.

Source: G. Vidal, *Entanglement of pure states for a single copy*, Physical Review Letters 83
(1999), 1046–1049, [DOI](https://doi.org/10.1103/PhysRevLett.83.1046), read in
[arXiv:quant-ph/9902033v2, (1), (3), p. 1;
(4), p. 2](https://arxiv.org/pdf/quant-ph/9902033v2#page=1)
for the two-qubit specialization of $E_2$. Vidal credits Bose, Vedral and Knight [7] for the
two-qubit monotone; their work was not consulted here. -/
def smallerSchmidtWeight (ψ : Ket (Q × Q)) : ℝ :=
  let X := coefficientMatrix ψ
  let d := (posSemidef_self_mul_conjTranspose X).1.eigenvalues
  min (d 0) (d 1)

/-- **Probability conservation and the average Schmidt-tail bound.** Run any finite adaptive
tree of local Kraus measurements on a normalized pure two-qubit ket. All leaf weights sum to
one, while the sum of their unnormalized Schmidt tails is at most the input's smaller squared
Schmidt coefficient. The sum includes failures and accommodates rectangular local operations.

Source: G. Vidal, *Entanglement of pure states for a single copy*, Physical Review Letters 83
(1999), 1046–1049, [DOI](https://doi.org/10.1103/PhysRevLett.83.1046), read in
[arXiv:quant-ph/9902033v2, (4)–(5), p. 2](https://arxiv.org/pdf/quant-ph/9902033v2#page=2).
The inequality for this explicit finite-tree model is proved here. -/
theorem branch_budget (ψ : Ket (Q × Q)) (t : Protocol 2 2) :
    t.leafSum branchWeight (coefficientMatrix ψ) = 1 ∧
      t.leafSum tailWeight (coefficientMatrix ψ) ≤ tailWeight (coefficientMatrix ψ) ∧
      tailWeight (coefficientMatrix ψ) = smallerSchmidtWeight ψ := by
  exact ⟨(leaf_weight t _).trans (normalized ψ), payload t _, t_small _⟩

/-! ## D. Attainment by a local filter -/

private def gain (X : Amp 2 2) (i : Q) := Real.sqrt (small X / val X i)

private lemma gain_sq (X : Amp 2 2) (i : Q) : (gain X i)^2 = small X / val X i := by
  unfold gain; apply Real.sq_sqrt
  exact div_nonneg (le_min ((ps X).eigenvalues_nonneg _) ((ps X).eigenvalues_nonneg _))
    ((ps X).eigenvalues_nonneg _)

private lemma least (X : Amp 2 2) (i : Q) : small X ≤ val X i := by
  fin_cases i
  · exact min_le_left ..
  · exact min_le_right ..

private lemma gain_le (X : Amp 2 2) (i : Q) : (gain X i)^2 ≤ 1 := by
  rw [gain_sq]; by_cases hz : val X i = 0
  · simp [hz]
  · exact (div_le_one (lt_of_le_of_ne ((ps X).eigenvalues_nonneg _) (Ne.symm hz))).mpr (least ..)

private lemma gain_mul (X : Amp 2 2) (i : Q) : gain X i ^ 2 * val X i = small X := by
  rw [gain_sq]; by_cases hz : val X i = 0
  · have hh := least X i
    have hl : 0 ≤ small X := le_min ((ps X).eigenvalues_nonneg _) ((ps X).eigenvalues_nonneg _)
    rw [hz] at hh ⊢; simp [le_antisymm hh hl]
  · field_simp

private def D (v : Q → ℝ) := Matrix.diagonal (fun i ↦ (v i : ℂ))
private def gains (X : Amp 2 2) (j : Q) :=
  if j = 0 then gain X else (fun i ↦ Real.sqrt (1 - gain X i ^ 2))
private def U (X : Amp 2 2) := (ps X).1.eigenvectorUnitary
private def filterK (X : Amp 2 2) (j : Q) := D (gains X j) * (U X).valᴴ

private lemma d_star (v : Q → ℝ) : (D v)ᴴ = D v := by simp [D]

private lemma unitFilt (X : Amp 2 2) : ∑ j, (filterK X j)ᴴ * filterK X j = 1 := by
  have h (j : Q) : (filterK X j)ᴴ * filterK X j =
      (U X).val * (D (gains X j) * D (gains X j)) * (U X).valᴴ := by
    simp [filterK, d_star, Matrix.mul_assoc]
  have hc : ∑ j, D (gains X j) * D (gains X j) = 1 := by
    ext i j; by_cases hij : i = j
    · subst j
      simp only [Fin.sum_univ_two, D, Matrix.diagonal_mul_diagonal, Matrix.add_apply,
        Matrix.diagonal_apply_eq, Matrix.one_apply_eq, gains, ite_true,
        ite_eq_right (by decide : (1 : Q) ≠ 0)]
      norm_cast; nlinarith only [Real.sq_sqrt (sub_nonneg.mpr (gain_le X i))]
    · simp [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ hij,
        Matrix.one_apply_ne hij]
  simp_rw [h]; rw [← Matrix.sum_mul, ← Matrix.mul_sum, hc, mul_one]; exact (U X).2.2

private lemma diag_in (X : Amp 2 2) : (U X).valᴴ * (X * Xᴴ) * (U X).val = D (val X) := by
  have h := (ps X).1.spectral_theorem
  change X * Xᴴ = (U X).val * D (val X) * (U X).valᴴ at h
  calc
    _ = (U X).valᴴ * ((U X).val * D (val X) * (U X).valᴴ) * (U X).val := by
      conv_lhs => arg 1; arg 2; rw [h]
    _ = _ := by
      have hu : (U X).valᴴ * (U X).val = 1 := Matrix.UnitaryGroup.star_mul_self _
      simp only [Matrix.mul_assoc, hu, mul_one]; rw [← Matrix.mul_assoc, hu, one_mul]

private lemma filter_out (X : Amp 2 2) : let Y := filterK X 0 * X
    Y * Yᴴ = (small X : ℂ) • (1 : Amp 2 2) := by
  dsimp only; let V := (U X).val; let B := D (gains X 0)
  have hd : Vᴴ * (X * Xᴴ) * V = D (val X) := diag_in X
  calc
    _ = B * (Vᴴ * (X * Xᴴ) * V) * B := by
      simp only [filterK, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, d_star,
        B, V, Matrix.mul_assoc]
    _ = _ := by
      rw [hd]; ext i j; by_cases hij : i = j
      · subst j
        simp only [B, D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, gains, ite_true,
          Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        norm_cast; nlinarith only [gain_mul X i]
      · simp [B, D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ hij,
          Matrix.one_apply_ne hij]

private lemma filter_credit (X : Amp 2 2) : credit (filterK X 0 * X) = 2 * small X := by
  let Y := filterK X 0 * X
  have h : Y * Yᴴ = (small X : ℂ) • (1 : Amp 2 2) := filter_out X
  have w : branchWeight Y = 2 * small X := by unfold branchWeight; rw [h]; simp [Matrix.trace]
  by_cases hp : 0 < branchWeight Y
  · have hs : IsBell Y := ⟨rfl, rfl, hp, by rw [w]; simpa using h⟩
    change credit Y = _; classical rw [credit, ite_eq_left hs, w]
  · have hz : branchWeight Y = 0 := le_antisymm (le_of_not_gt hp) (weight_nonneg _)
    change credit Y = _; classical unfold credit; split_ifs <;> linarith

/-- **Two-outcome Schmidt filter for Bell concentration.** Move Alice to an eigenbasis of her
reduced state. If the squared Schmidt weights are $d_i$ and their minimum is $m$, the success
filter has diagonal gains $g_i=\sqrt{m/d_i}$, and the complementary filter has gains
$\sqrt{1-g_i^2}$. They act after this basis change; Bob need not change basis. For a product
input the success filter is zero, including on the null eigenspace.

Source: G. Vidal, *Entanglement of pure states for a single copy*, Physical Review Letters 83
(1999), 1046–1049, [DOI](https://doi.org/10.1103/PhysRevLett.83.1046), read in
[arXiv:quant-ph/9902033v2, (15)–(16) and the complementary outcome,
p. 3](https://arxiv.org/pdf/quant-ph/9902033v2#page=3). This filter is specialized to the
two-qubit concentration problem. -/
def schmidtFilter (ψ : Ket (Q × Q)) (j : Q) : Amp 2 2 :=
  let h := (posSemidef_self_mul_conjTranspose (coefficientMatrix ψ)).1
  let r := fun i ↦ Real.sqrt (smallerSchmidtWeight ψ / h.eigenvalues i)
  let g := if j = 0 then r else (fun i ↦ Real.sqrt (1 - r i ^ 2))
  Matrix.diagonal (fun i ↦ (g i : ℂ)) * h.eigenvectorUnitary.valᴴ

/-- **Best single-copy probability of concentrating a maximally entangled qubit pair.** For any
normalized pure two-qubit input, the maximum over finite adaptive local Kraus-instrument trees
is twice its smaller squared Schmidt coefficient. Success means any maximally entangled pure
two-qubit output, not necessarily $\Phi^+$. Alice alone can attain this probability with a
two-outcome local filter and no further rounds, including at product and maximally entangled
inputs. Local intermediate dimensions and the continuations may depend on the outcome.

Source: G. Vidal, *Entanglement of pure states for a single copy*, Physical Review Letters 83
(1999), 1046–1049, [DOI](https://doi.org/10.1103/PhysRevLett.83.1046), read in
[arXiv:quant-ph/9902033v2, (3), p. 1](https://arxiv.org/pdf/quant-ph/9902033v2#page=1)
and (15)–(16), p. 3. This is the two-qubit maximally entangled target case of Vidal's general
pure-state conversion theorem. Vidal attributes concentration to Lo and Popescu [4], not
consulted here. -/
theorem bell_concentration (ψ : Ket (Q × Q)) :
    let X := coefficientMatrix ψ
    IsGreatest {p : ℝ | ∃ t : Protocol 2 2, t.successProbability X = p}
      (2 * smallerSchmidtWeight ψ) ∧
    ∃ h : ∑ j, (schmidtFilter ψ j)ᴴ * schmidtFilter ψ j = 1,
      (Protocol.alice 2 (fun _ ↦ 2) (schmidtFilter ψ) h (fun _ ↦ .stop)).successProbability X =
        2 * smallerSchmidtWeight ψ := by
  intro X
  let K := filterK X
  let t : Protocol 2 2 := .alice 2 (fun _ ↦ 2) K (unitFilt X) (fun _ ↦ .stop)
  have he : t.successProbability X = 2 * smallerSchmidtWeight ψ := by
    apply le_antisymm (upper X t)
    change 2 * small X ≤ ∑ j, credit (filterK X j * X)
    rw [Fin.sum_univ_two, filter_credit]; linarith only [credit_nn (filterK X 1 * X)]
  refine ⟨⟨⟨t, he⟩, ?_⟩, unitFilt X, he⟩
  rintro _ ⟨s, rfl⟩; exact upper X s

end BellConcentration
