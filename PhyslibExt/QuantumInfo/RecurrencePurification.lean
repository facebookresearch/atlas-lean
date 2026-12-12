/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Channels
public import QuantumInfo.States.Pure.Qubit
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The two-copy recurrence for entanglement purification

## i. Overview

Two independent noisy Bell pairs undergo a local controlled-NOT on each side. The source pair is
kept only when the two target bits agree. After normalization and re-symmetrization, the retained
pair is suitable as an input to the next round. The model uses the $\Phi^+$ frame throughout.

## ii. Key results

* `RecurrencePurification.one_round` computes the probability of equal target outcomes and the
  Bell fidelity of the conditional state for two identical Bell mixtures.
* `RecurrencePurification.purification_limit` gives strict improvement to unit fidelity for the
  iterated conditional states when the initial fidelity is strictly between one half and one.

## iii. Table of contents

* A. Bell fidelity and the symmetric mixture
* B. Bilateral controlled-NOT and accepted measurement outcomes
* C. Exact one-round probabilities
* D. Re-symmetrized rounds and their limit

## iv. References

C. H. Bennett, G. Brassard, S. Popescu, B. Schumacher, J. A. Smolin and W. K. Wootters,
*Purification of Noisy Entanglement and Faithful Teleportation via Noisy Channels*, Physical
Review Letters 76 (1996), 722–725, [DOI](https://doi.org/10.1103/PhysRevLett.76.722), read in
arXiv:quant-ph/9511027v2, (2), (4)–(5), p. 2, and (7), steps A1–A3, p. 3. The paper starts with
a singlet and converts it to $\Phi^+$ for the bilateral gate; here the symmetric mixture and its
re-symmetrization are both written in that frame. No positive asymptotic yield is claimed.
-/

@[expose] public section

noncomputable section

open Matrix HermitianMat Complex Real Filter Set
open scoped Matrix ComplexOrder RealInnerProductSpace Topology

namespace RecurrencePurification

local notation "Q" => Fin 2
local notation "K" => Fin 2 × Fin 2
local notation "H" => HermitianMat (Fin 2 × Fin 2) ℂ

/-! ## A. Bell fidelity and the symmetric mixture -/

private def bell : MState K := MState.pure (Ket.MES Q)

private lemma bell_m (a b : K) : bell.m a b =
    (if a.1 = a.2 then 1 else 0) * (if b.1 = b.2 then 1 else 0) / 2 := by
  rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
  unfold bell; rw [MState.pure_apply]; simp [Ket.MES, Ket.apply, apply_ite]
  split_ifs <;> simp_all [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt]

/-- **Bell fidelity in the purification frame.** This is the probability that a two-qubit pair
passes the projector test for the normalized $\Phi^+=(|00\rangle+|11\rangle)/\sqrt2$. It is the
overlap itself, not its square root.

Source: C. H. Bennett et al., *Purification of Noisy Entanglement and Faithful Teleportation via
Noisy Channels*, Physical Review Letters 76 (1996), 722–725,
[DOI](https://doi.org/10.1103/PhysRevLett.76.722), read in
[arXiv:quant-ph/9511027v2, (2), p. 2, A1, p. 3](https://arxiv.org/pdf/quant-ph/9511027v2#page=2).
The singlet overlap in (2) is written in the rotated frame used in A1. -/
def bellFidelity (ρ : MState K) : Prob :=
  ⟨ρ.exp_val (MState.pure (Ket.MES Q)).M, by exact ρ.exp_val_prob ⟨bell.nonneg, bell.le_one⟩⟩

private def q (f : ℝ) := (1 - f) / 3

/-- **Symmetric two-qubit mixture in the $\Phi^+$ frame.** The $\Phi^+$ projector has coefficient
$F$ and its orthogonal complement has coefficient $(1-F)/3$. Thus each of the three remaining
Bell states has weight $(1-F)/3$.

Source: C. H. Bennett et al., *Purification of Noisy Entanglement and Faithful Teleportation via
Noisy Channels*, Physical Review Letters 76 (1996), 722–725,
[DOI](https://doi.org/10.1103/PhysRevLett.76.722), read in
[arXiv:quant-ph/9511027v2, (4), p. 2, A1, p. 3](https://arxiv.org/pdf/quant-ph/9511027v2#page=2).
This is the locally rotated form of the singlet Werner mixture. -/
def symmetricPair (f : Prob) : MState K where
  M := (f : ℝ) • (MState.pure (Ket.MES Q)).M +
    ((1 - (f : ℝ)) / 3) • (1 - (MState.pure (Ket.MES Q)).M)
  nonneg := by
    exact add_nonneg (smul_nonneg f.2.1 bell.nonneg)
      (smul_nonneg (div_nonneg (sub_nonneg.mpr f.2.2) (by norm_num)) (sub_nonneg.mpr bell.le_one))
  tr := by simp [HermitianMat.trace_add, HermitianMat.trace_smul, HermitianMat.trace_sub]; ring

private lemma w_m (f : Prob) (a b : K) : (symmetricPair f).m a b =
    (f : ℂ) * bell.m a b + (q f : ℂ) * ((if a = b then 1 else 0) - bell.m a b) := by
  change (((f : ℝ) • bell.m + q f • ((1 : Matrix K K ℂ) - bell.m)) a b) = _
  simp [Matrix.smul_apply, Complex.real_smul, Matrix.one_apply]

private lemma ov_w (f : Prob) : bellFidelity (symmetricPair f) = f := by
  apply Subtype.ext
  change inner ℝ ((f : ℝ) • bell.M + q f • (1 - bell.M)) bell.M = _
  have hb : inner ℝ bell.M bell.M = 1 := by
    rw [HermitianMat.inner_eq_re_trace]; change (bell.m * bell.m).trace.re = 1
    norm_num [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, bell_m]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left,
    HermitianMat.one_inner, bell.tr, hb]; ring

/-! ## B. Bilateral controlled-NOT and accepted measurement outcomes -/

/-- **Bilateral CNOT in the computational basis.** In source-pair, target-pair order this
permutation fixes both source bits and adds each source bit modulo two to its local target.
The associated permutation channel acts on the full four-qubit density matrix.

Source: C. H. Bennett et al., *Purification of Noisy Entanglement and Faithful Teleportation via
Noisy Channels*, Physical Review Letters 76 (1996), 722–725,
[DOI](https://doi.org/10.1103/PhysRevLett.76.722), read in
[arXiv:quant-ph/9511027v2, (5), p. 2](https://arxiv.org/pdf/quant-ph/9511027v2#page=2).
The control that flips its target is encoded by one. -/
def bilateralCNOT : K × K ≃ K × K where
  toFun a := (a.1, a.2 + a.1)
  invFun a := (a.1, a.2 - a.1)
  left_inv a := by simp
  right_inv a := by simp

private lemma cnot_entry (a b c d : Q) :
    Qubit.CNOT.val (a, b) (c, d) = if a = c ∧ b + a = d then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

/-- **Matrix of the bilateral CNOT.** In the order (source pair, target pair), each matrix
entry factors into one CNOT entry for Alice's two qubits and one for Bob's. Regrouping the
wires by laboratory therefore gives the tensor product of the two local CNOT matrices.

Source: C. H. Bennett et al., *Purification of Noisy Entanglement and Faithful Teleportation via
Noisy Channels*, Physical Review Letters 76 (1996), 722–725,
[DOI](https://doi.org/10.1103/PhysRevLett.76.722), read in
[arXiv:quant-ph/9511027v2, (5), p. 2](https://arxiv.org/pdf/quant-ph/9511027v2#page=2)
and the following description of the bilateral XOR. -/
lemma bilateralCNOT_matrix (a b : K × K) :
    (Equiv.Perm.permMatrix ℂ bilateralCNOT) a b =
    Qubit.CNOT.val (a.1.1, a.2.1) (b.1.1, b.2.1) *
      Qubit.CNOT.val (a.1.2, a.2.2) (b.1.2, b.2.2) := by
  rw [cnot_entry, cnot_entry]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, bilateralCNOT, Equiv.toPEquiv_apply,
    Prod.ext_iff,
    mul_ite, and_assoc, ite_and]; split_ifs <;> simp_all

private def gate (ρ σ : MState K) := CPTPMap.ofEquiv bilateralCNOT (ρ.prod σ)

private def block (ω : MState (K × K)) (b : Q) : H :=
  ⟨ω.m.submatrix (fun a ↦ (a, (b,b))) (fun a ↦ (a, (b,b))), ω.Hermitian.submatrix _⟩

private lemma block_pos (ω : MState (K × K)) (b : Q) : 0 ≤ block ω b :=
  HermitianMat.zero_le_iff.mpr (ω.psd.submatrix _)

/-- **Accepted source-pair operator.** On the independent input pairs $\rho\otimes\sigma$, each
party applies a CNOT from its source qubit to its target qubit. Both target qubits are measured
in the computational basis. The unnormalized source operator sums the diagonal target blocks
for $00$ and $11$, discarding both target bits. Its trace is the acceptance probability.

Source: C. H. Bennett et al., *Purification of Noisy Entanglement and Faithful Teleportation via
Noisy Channels*, Physical Review Letters 76 (1996), 722–725,
[DOI](https://doi.org/10.1103/PhysRevLett.76.722), read in
[arXiv:quant-ph/9511027v2, (5), p. 2, A2, p. 3](https://arxiv.org/pdf/quant-ph/9511027v2#page=2).
-/
def accepted (ρ σ : MState K) : H :=
  let ω := CPTPMap.ofEquiv bilateralCNOT (ρ.prod σ)
  ∑ b : Q, (⟨ω.m.submatrix (fun a ↦ (a, (b,b))) (fun a ↦ (a, (b,b))),
    ω.Hermitian.submatrix _⟩ : H)

private lemma acc_pos (ρ σ : MState K) : 0 ≤ accepted ρ σ :=
  Finset.sum_nonneg fun b _ ↦ block_pos _ b

private lemma acc_apply (ρ σ : MState K) (a c : K) : (accepted ρ σ).mat a c =
    ∑ b : Q, ρ.m a c * σ.m ((b,b) - a) ((b,b) - c) := by
  change (∑ b, block (gate ρ σ) b).mat a c = _
  rw [mat_finset_sum, Matrix.sum_apply]; rfl

/-- **Retained pair conditional on equal target outcomes.** When a bilateral CNOT on two
independent pairs followed by computational-basis measurement accepts with positive probability,
normalize the accepted source operator by its trace. No output state is assigned on a branch
of probability zero.

Source: C. H. Bennett et al., *Purification of Noisy Entanglement and Faithful Teleportation via
Noisy Channels*, Physical Review Letters 76 (1996), 722–725,
[DOI](https://doi.org/10.1103/PhysRevLett.76.722), read in
[arXiv:quant-ph/9511027v2, step A2, p. 3](https://arxiv.org/pdf/quant-ph/9511027v2#page=3). -/
def retained (ρ σ : MState K) (h : 0 < (accepted ρ σ).trace) : MState K where
  M := (accepted ρ σ).trace⁻¹ • accepted ρ σ
  nonneg := by exact smul_nonneg (inv_nonneg.mpr h.le) (acc_pos ..)
  tr := by rw [HermitianMat.trace_smul]; simp [h.ne']

/-! ## C. Exact one-round probabilities -/

private def prob (f : ℝ) := f ^ 2 + 2 * f * q f + 5 * (q f) ^ 2
private def next (f : ℝ) := (f ^ 2 + (q f) ^ 2) / prob f

private lemma prob_pos (f : ℝ) : 0 < prob f := by
  unfold prob q; nlinarith [sq_nonneg (f - 1 / 4)]

private lemma mass (f : Prob) : (accepted (symmetricPair f) (symmetricPair f)).trace = prob f := by
  change (accepted (symmetricPair f) (symmetricPair f)).mat.trace.re = _
  simp only [Matrix.trace, Matrix.diag_apply, acc_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    w_m, bell_m]
  norm_num [prob, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Prod.sub_def,
    Prod.ext_iff]; ring

private lemma num (f : Prob) : inner ℝ (accepted (symmetricPair f) (symmetricPair f)) bell.M =
    (f : ℝ)^2 + (q f)^2 := by
  rw [HermitianMat.inner_eq_re_trace]
  change ((accepted (symmetricPair f) (symmetricPair f)).mat * bell.m).trace.re = _
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, acc_apply, w_m, bell_m]
  norm_num [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Prod.sub_def,
    Prod.ext_iff]; ring

private lemma f_out (f : Prob) (h : 0 < (accepted (symmetricPair f) (symmetricPair f)).trace) :
    (bellFidelity (retained (symmetricPair f) (symmetricPair f) h) : ℝ) = next f := by
  change inner ℝ ((accepted (symmetricPair f) (symmetricPair f)).trace⁻¹ •
    accepted (symmetricPair f) (symmetricPair f)) bell.M = _
  rw [real_inner_smul_left, num, mass]; unfold next; ring

/-- **Acceptance probability and fidelity of one purification round.** Take two independent
copies of the symmetric pair with $\Phi^+$ weight $F$ and other Bell weights $q=(1-F)/3$.
The probability of equal target outcomes is $P=F^2+2Fq+5q^2>0$. Conditional on acceptance,
the retained source pair has $\Phi^+$ overlap $(F^2+q^2)/P$, before any re-symmetrization.

Source: C. H. Bennett et al., *Purification of Noisy Entanglement and Faithful Teleportation via
Noisy Channels*, Physical Review Letters 76 (1996), 722–725,
[DOI](https://doi.org/10.1103/PhysRevLett.76.722), read in
[arXiv:quant-ph/9511027v2, (7), A1–A3, p. 3](https://arxiv.org/pdf/quant-ph/9511027v2#page=3).
That the denominator in (7) is the trace of the accepted operator, i.e. the acceptance
probability, is proved here. -/
theorem one_round (f : Prob) :
    let W := symmetricPair f
    let q := (1 - (f : ℝ)) / 3
    let P := (f : ℝ)^2 + 2 * f * q + 5 * q^2
    (accepted W W).trace = P ∧ ∃ h : 0 < (accepted W W).trace,
      (bellFidelity (retained W W h) : ℝ) = ((f : ℝ)^2 + q^2) / P := by
  exact ⟨mass f, mass f ▸ prob_pos f, f_out f _⟩

/-! ## D. Re-symmetrized rounds and their limit -/

/-- **Re-symmetrization in the $\Phi^+$ frame.** Replace the input pair by the symmetric mixture
whose distinguished Bell weight is its original $\Phi^+$ overlap. This specifies the output
state, not a circuit decomposition of the random rotations.

Source: C. H. Bennett et al., *Purification of Noisy Entanglement and Faithful Teleportation via
Noisy Channels*, Physical Review Letters 76 (1996), 722–725,
[DOI](https://doi.org/10.1103/PhysRevLett.76.722), read in
[arXiv:quant-ph/9511027v2, (4), A1, A3, pp. 2–3](https://arxiv.org/pdf/quant-ph/9511027v2#page=2).
Here the output of re-symmetrization is expressed without rotating the Bell frame back. -/
def resymmetrize (ρ : MState K) : MState K := symmetricPair (bellFidelity ρ)

/-- **Re-symmetrization preserves Bell fidelity.** A two-qubit state and the symmetric pair
obtained from it have the same overlap with the normalized $\Phi^+$ projector.

Source: C. H. Bennett et al., *Purification of Noisy Entanglement and Faithful Teleportation via
Noisy Channels*, Physical Review Letters 76 (1996), 722–725,
[DOI](https://doi.org/10.1103/PhysRevLett.76.722), read in
[arXiv:quant-ph/9511027v2, (2), (4), p. 2](https://arxiv.org/pdf/quant-ph/9511027v2#page=2),
with the target changed from the singlet to $\Phi^+$ as in A1. -/
theorem resymmetrize_fidelity (ρ : MState K) : bellFidelity (resymmetrize ρ) = bellFidelity ρ :=
  by exact ov_w _

-- Identical independent inputs have acceptance a²+(1−a)², where a is the even parity weight.
private lemma self_mass (ρ : MState K) : 1 / 2 ≤ (accepted ρ ρ).trace := by
  let d (a b : Q) := (ρ.m (a,b) (a,b)).re
  have h (a b : Q) : ρ.m (a,b) (a,b) = (d a b : ℂ) := by
    apply Complex.ext <;> simp [d, show (ρ.m (a,b) (a,b)).im = 0 from ρ.M.im_diag_eq_zero _]
  have ht := congrArg Complex.re ρ.tr'
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Complex.add_re, Complex.one_re] at ht
  change d 0 0 + d 0 1 + (d 1 0 + d 1 1) = 1 at ht
  have ht2 := congrArg (fun r : ℝ ↦ r^2) ht
  have he : (accepted ρ ρ).trace = (d 0 0 + d 1 1)^2 + (d 0 1 + d 1 0)^2 := by
    change (accepted ρ ρ).mat.trace.re = _
    simp only [Matrix.trace, Matrix.diag_apply, acc_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Prod.sub_def]
    norm_num [h, Complex.add_re, Complex.mul_re, show (-1 : Q) = 1 by decide,
      show (0 : K) = (0,0) by rfl]
    simp only [show (-1 : Q) = 1 by decide]; ring
  rw [he]; nlinarith only [ht2, sq_nonneg ((d 0 0 + d 1 1) - (d 0 1 + d 1 0))]

/-- **Successful recurrence round on identical independent pairs.** Supply two copies of the
input, keep the source conditional on equal target readouts, and re-symmetrize it. This is a
conditional two-copy update, not a trace-preserving channel on one input pair.

Source: C. H. Bennett et al., *Purification of Noisy Entanglement and Faithful Teleportation via
Noisy Channels*, Physical Review Letters 76 (1996), 722–725,
[DOI](https://doi.org/10.1103/PhysRevLett.76.722), read in
[arXiv:quant-ph/9511027v2, A1–A3, p. 3](https://arxiv.org/pdf/quant-ph/9511027v2#page=3).
The update here is in the $\Phi^+$ frame; positive acceptance for arbitrary identical independent
input states is proved here. -/
def step (ρ : MState K) : MState K := resymmetrize (retained ρ ρ (by
  exact lt_of_lt_of_le (by norm_num) (self_mass ρ)))

private lemma form_next (f : Prob) : (bellFidelity (step (symmetricPair f)) : ℝ) = next f := by
  unfold step; rw [resymmetrize_fidelity, f_out]

private lemma physical (f : Prob) (n : ℕ) : step^[n] (symmetricPair f) =
    resymmetrize (step^[n] (symmetricPair f)) ∧
    (bellFidelity (step^[n] (symmetricPair f)) : ℝ) = next^[n] (f : ℝ) := by
  induction n with
  | zero => simp [resymmetrize, ov_w]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; constructor
    · simp [step, resymmetrize, ov_w]
    · conv_lhs => arg 1; arg 1; arg 1; rw [ih.1]
      rw [resymmetrize, form_next, ih.2]

private lemma diff (x : ℝ) : next x - x = (1-x)*(2*x-1)*(4*x-1)/(9*prob x) := by
  have hp := (prob_pos x).ne'; unfold next; field_simp; unfold prob q; ring

private lemma fixed (x : ℝ) : next x = x ↔ x = 1/4 ∨ x = 1/2 ∨ x = 1 := by
  rw [← sub_eq_zero, diff]; have hp := (prob_pos x).ne'
  constructor
  · intro h; have hv := (div_eq_zero_iff.mp h).resolve_right (mul_ne_zero (by norm_num) hp)
    rcases mul_eq_zero.mp hv with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith)
  · rintro (rfl|rfl|rfl) <;> norm_num

private lemma advance (x : ℝ) (lo : 1 / 2 < x) (hi : x < 1) : x < next x ∧ next x < 1 := by
  constructor
  · rw [← sub_pos, diff]; apply div_pos _ (mul_pos (by norm_num) (prob_pos x))
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  · unfold next; rw [div_lt_iff₀ (prob_pos x), one_mul]; unfold prob
    have hq : 0 < q x := by unfold q; linarith
    nlinarith [mul_pos (by linarith : 0 < x) hq, sq_nonneg (q x)]

private lemma scalar_limit (x : ℝ) (lo : 1 / 2 < x) (hi : x < 1) :
    StrictMono (fun n : ℕ ↦ next^[n] x) ∧ Tendsto (fun n : ℕ ↦ next^[n] x) atTop (𝓝 1) := by
  let a (n : ℕ) := next^[n] x
  have hsucc (n : ℕ) : a (n+1) = next (a n) := Function.iterate_succ_apply' ..
  have bounds (n : ℕ) : 1 / 2 < a n ∧ a n < 1 := by
    induction n with
    | zero => exact ⟨lo, hi⟩
    | succ n ih =>
      rw [hsucc]; obtain ⟨h₁, h₂⟩ := advance _ ih.1 ih.2; exact ⟨ih.1.trans h₁, h₂⟩
  have mono : StrictMono a := strictMono_nat_of_lt_succ fun n ↦
    (hsucc n).symm ▸ (advance _ (bounds n).1 (bounds n).2).1
  let L := ⨆ n, a n
  have hb : BddAbove (range a) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (bounds n).2.le⟩
  have hL : Tendsto a atTop (𝓝 L) := tendsto_atTop_ciSup mono.monotone hb
  have cq : Continuous q := by unfold q; fun_prop
  have cp : Continuous prob := by unfold prob; fun_prop
  have cont : ContinuousAt next L := by
    unfold next; exact ((continuousAt_id.pow 2).add (cq.continuousAt.pow 2)).div
      cp.continuousAt (prob_pos L).ne'
  have hfixed : next L = L := tendsto_nhds_unique (cont.tendsto.comp hL) (by
    simpa only [Function.comp_def, ← hsucc] using hL.comp (tendsto_add_atTop_nat 1))
  have hlow : 1 / 2 < L := lo.trans_le (le_ciSup hb 0)
  rcases (fixed L).mp hfixed with h | h | h
  · linarith
  · linarith
  · exact ⟨mono, h ▸ hL⟩

/-- **Convergence of conditional entanglement purification.** Start with a symmetric pair in
the $\Phi^+$ frame at fidelity $1/2<F<1$. At each stage use two independent copies of the
previous retained, re-symmetrized state. Its Bell fidelity is strictly increasing with the
number of successful rounds and converges to one. This concerns conditional fidelity, not the
fraction of input pairs surviving all rounds.

Source: C. H. Bennett et al., *Purification of Noisy Entanglement and Faithful Teleportation via
Noisy Channels*, Physical Review Letters 76 (1996), 722–725,
[DOI](https://doi.org/10.1103/PhysRevLett.76.722), read in
[arXiv:quant-ph/9511027v2, (7) and A3, p. 3](https://arxiv.org/pdf/quant-ph/9511027v2#page=3)
and the convergence paragraph immediately following A3. -/
theorem purification_limit (f : Prob) (lo : 1 / 2 < (f : ℝ)) (hi : (f : ℝ) < 1) :
    let fidelity := fun n : ℕ ↦ (bellFidelity (step^[n] (symmetricPair f)) : ℝ)
    StrictMono fidelity ∧ Tendsto fidelity atTop (𝓝 1) := by
  dsimp only
  simp_rw [(physical f _).2]; exact scalar_limit f lo hi

end RecurrencePurification
