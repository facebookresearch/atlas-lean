/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Entropy.SSA
import QuantumInfo.Entropy.DPI
public import QuantumInfo.States.Ensemble
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Fourier.ZMod

/-!
# Dense coding with a fixed shared mixed state

Alice encodes a classical symbol by a unitary on her half of a bipartite state and sends it to Bob.

## i. Overview

Fix a shared density matrix $\rho_{AB}$ on two $d$-level systems. Alice can choose any finite
alphabet, prior distribution and family of local unitary encodings. Bob's marginal $\rho_B$
is unchanged. The greatest Holevo information of the resulting ensemble is
$\log_2 d+S_2(\rho_B)-S_2(\rho_{AB})$ bits. Here $S_2$ is the von Neumann entropy with logarithms
to base two, **not** a Rényi entropy. The $d^2$ equiprobable shift-and-phase unitaries attain it.

## ii. Key results

* `FixedResourceDenseCoding.weyl_orthogonal` gives the trace orthogonality of the code unitaries.
* `FixedResourceDenseCoding.weyl_average` computes the actual averaged encoded density matrix.
* `FixedResourceDenseCoding.optimal_holevo` gives the greatest Holevo information in bits for
  the fixed resource, with an explicit attaining code. It does not assert that a single decoding
  POVM extracts that many bits, and does not optimize over channels that discard Alice's input.

## iii. Table of contents

* A. Entropy and the unchanged receiver marginal
* B. The finite shift-and-phase alphabet
* C. Conversion to sender-first tensor order
* D. The fixed-resource optimum in bits

## iv. References

T. Hiroshima, *Optimal dense coding with mixed state entanglement*, J. Phys. A: Math. Gen. 34
(2001), 6907–6912, [DOI](https://doi.org/10.1088/0305-4470/34/35/316), read in
[arXiv:quant-ph/0009048v2](https://arxiv.org/pdf/quant-ph/0009048v2), (8)–(10), p. 3;
(11)–(16) and Lemma 1, p. 4; Theorem 1, (24)–(25), p. 6; (31), p. 7. Hiroshima uses the Holevo
quantity as the capacity, citing the asymptotic coding results of Holevo [9] and Schumacher and
Westmoreland [10]. Those works were not consulted here. No coding theorem or bound involving
the relative entropy of entanglement is formalized here.
-/

@[expose] public section

noncomputable section

open Complex Matrix Finset
open scoped Matrix Kronecker ComplexOrder MState

namespace FixedResourceDenseCoding

/-! ## A. Entropy and the unchanged receiver marginal -/

variable {A B X : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X]

private lemma ent_u (ρ : MState A) (U : Matrix.unitaryGroup A ℂ) :
    Sᵥₙ (ρ.uConj U) = Sᵥₙ ρ := by simp [Sᵥₙ]

private lemma ent_diag (p : ProbDistribution A) : Sᵥₙ (MState.ofClassical p) = Hₛ p := by
  rw [Sᵥₙ_eq_trace_cfc_negMulLog, MState.coe_ofClassical, HermitianMat.cfc_diagonal,
    HermitianMat.trace_diagonal]
  rfl

private lemma ent_uniform [Nonempty A] :
    Sᵥₙ (MState.uniform : MState A) = Real.log (Fintype.card A) :=
  (ent_diag _).trans Hₛ_uniform

private lemma ent_prod (ρ : MState A) (σ : MState B) : Sᵥₙ (ρ ⊗ᴹ σ) = Sᵥₙ ρ + Sᵥₙ σ := by
  obtain ⟨e, he⟩ := MState.spectrum_prod ρ σ
  change
    (∑ x, Real.negMulLog (((ρ ⊗ᴹ σ).spectrum x) : ℝ)) =
      (∑ i, Real.negMulLog (ρ.spectrum i : ℝ)) + ∑ j, Real.negMulLog (σ.spectrum j : ℝ)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [he, Prob.coe_mul, Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ProbDistribution.normalized, one_mul]

/-- Local encoding in receiver-first register order, as used by the bipartite twirl lemma. -/
private def enc (ρ : MState (B × A)) (U : Matrix.unitaryGroup A ℂ) :=
  ρ.conjTensorUnitary' U

private lemma marginal (ρ : MState (B × A)) (U : Matrix.unitaryGroup A ℂ) :
    (enc ρ U).traceRight = ρ.traceRight := by
  ext i j
  change (∑ a, (ρ.conjTensorUnitary' U).M.val (i, a) (j, a)) = ∑ a, ρ.m (i, a) (j, a)
  simp_rw [conjTensorUnitary'_entry]
  let H : Matrix A A ℂ := .of fun a b ↦ ρ.m (i, a) (j, b)
  change (U.val * H * U.valᴴ).trace = H.trace
  rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose,
    Matrix.UnitaryGroup.star_mul_self U, one_mul]

/-- Mixture of the encoded signal states in receiver-first order. -/
private def avg (ρ : MState (B × A)) (D : ProbDistribution X)
    (U : X → Matrix.unitaryGroup A ℂ) :=
  Ensemble.mix ⟨fun i ↦ enc ρ (U i), D⟩

private lemma avg_eq (ρ : MState (B × A)) (D : ProbDistribution X)
    (U : X → Matrix.unitaryGroup A ℂ) : (avg ρ D U).M = ∑ i, (D i : ℝ) • (enc ρ (U i)).M :=
  by ext1; rw [HermitianMat.mat_finset_sum]; exact Ensemble.mix_of _

private lemma avg_marginal (ρ : MState (B × A)) (D : ProbDistribution X)
    (U : X → Matrix.unitaryGroup A ℂ) : (avg ρ D U).traceRight = ρ.traceRight := by
  ext i j; change (∑ a, (avg ρ D U).m (i, a) (j, a)) = ρ.traceRight.m i j
  rw [show (avg ρ D U).m = ∑ x, (D x : ℝ) • (enc ρ (U x)).m from Ensemble.mix_of _]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]; rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have hm (x : X) : ∑ a, (enc ρ (U x)).m (i, a) (j, a) = ρ.traceRight.m i j :=
    congrArg (fun s : MState B ↦ s.m i j) (marginal ρ (U x))
  simp only [hm, ← Finset.sum_mul, ← Complex.ofReal_sum, ProbDistribution.normalized,
    Complex.ofReal_one, one_mul]

/-- Receiver-first Holevo information converted from nats to bits. -/
private def chi (ρ : MState (B × A)) (D : ProbDistribution X)
    (U : X → Matrix.unitaryGroup A ℂ) :=
  (Sᵥₙ (avg ρ D U) - ∑ i, (D i : ℝ) * Sᵥₙ (enc ρ (U i))) / Real.log 2

private lemma chi_eq (ρ : MState (B × A)) (D : ProbDistribution X)
    (U : X → Matrix.unitaryGroup A ℂ) :
    chi ρ D U = (Sᵥₙ (avg ρ D U) - Sᵥₙ ρ) / Real.log 2 := by
  simp [chi, enc, MState.conjTensorUnitary', ent_u, ← Finset.sum_mul]

private lemma upper (ρ : MState (B × A)) (D : ProbDistribution X)
    (U : X → Matrix.unitaryGroup A ℂ) :
    chi ρ D U ≤ (Real.log (Fintype.card A) + Sᵥₙ ρ.traceRight - Sᵥₙ ρ) / Real.log 2 := by
  rw [chi_eq]; gcongr; have h := Sᵥₙ_subadditivity (avg ρ D U); rw [avg_marginal] at h
  have hm : Sᵥₙ (avg ρ D U).traceLeft ≤ Real.log (Fintype.card A) := Sᵥₙ_le_log_d _
  linarith

/-! ## B. The finite shift-and-phase alphabet -/

variable {d : ℕ} [NeZero d]

/-- Cyclic basis labels for one qudit. -/
private abbrev Z (d : ℕ) :=
  ZMod d

/-- Complex additive character of a cyclic basis label. -/
private def ch (a : Z d) : ℂ :=
  ZMod.stdAddChar a

private lemma ch_norm (a : Z d) : ‖ch a‖ = 1 := by simp [ch, ZMod.stdAddChar_apply]

private lemma ch_star (a : Z d) : star (ch a) = ch (-a) := by
  change star (ch a) = ZMod.stdAddChar (-a); rw [AddChar.map_neg_eq_inv]
  change star (ch a) = (ch a)⁻¹; simp [Complex.inv_def, Complex.normSq_eq_norm_sq, ch_norm]

private lemma chars (p x y : Z d) : ch (p * x) * star (ch (p * y)) = ch ((x - y) * p) := by
  rw [ch_star, show (x - y) * p = p * x + -(p * y) by ring]
  exact (ZMod.stdAddChar.map_add_eq_mul ..).symm

private lemma character_sum (x : Z d) :
    ∑ p : Z d, ch (x * p) = if x = 0 then (d : ℂ) else 0 := by
  by_cases h : x = 0
  · simp [h, ch, ZMod.card]
  · rw [ite_eq_right h]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar d h)

/-- Weyl matrix that applies the phase before shifting the computational basis index. -/
private def mat (p q : Z d) : Matrix (Z d) (Z d) ℂ :=
  .of fun a b ↦ if a = b + q then ch (p * b) else 0

private lemma unit (p q : Z d) : mat p q ∈ Matrix.unitaryGroup (Z d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']; ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (i + q)]
  · by_cases h : i = j <;>
      simp [mat, Matrix.star_apply, h, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq, ch_norm]
  · intro k _ hk; simp [Matrix.star_apply, mat, hk]
  · simp

/-- Unitary family with the two cyclic labels bundled into one message. -/
private def weyl (pq : Z d × Z d) : Matrix.unitaryGroup (Z d) ℂ :=
  ⟨mat pq.1 pq.2, unit ..⟩

private lemma rotate (T : Matrix (Z d) (Z d) ℂ) (p q i j : Z d) :
    (mat p q * T * (mat p q)ᴴ) i j = ch ((i - j) * p) * T (i - q) (j - q) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (j - q)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (i - q)]
    · simp only [mat, Matrix.of_apply, Matrix.conjTranspose_apply, sub_add_cancel,
        ite_true]
      rw [mul_right_comm, chars, show i - q - (j - q) = i - j by abel]
    · intro k _ hk
      have hn : i ≠ k + q := by intro he; apply hk; rw [he, add_sub_cancel_right]
      simp [mat, hn]
    · simp
  · intro k _ hk
    have hn : j ≠ k + q := by intro he; apply hk; rw [he, add_sub_cancel_right]
    simp [mat, Matrix.conjTranspose_apply, hn]
  · simp

-- The phase sum erases off-diagonal entries; a cyclic shift visits each diagonal entry once.
private lemma matrix_sum (T : Matrix (Z d) (Z d) ℂ) (i j : Z d) :
    ∑ pq : Z d × Z d, (mat pq.1 pq.2 * T * (mat pq.1 pq.2)ᴴ) i j =
      if i = j then (d : ℂ) * T.trace else 0 := by
  simp only [Fintype.sum_prod_type, rotate, ← Finset.mul_sum]
  rw [← Finset.sum_mul, character_sum]; by_cases h : i = j
  · subst j; simp only [sub_self, ite_true]; congr 1
    exact Equiv.sum_comp (Equiv.subLeft i) (fun u ↦ T u u)
  · simp [sub_ne_zero.mpr h, h]

private lemma herm_twirl (T : HermitianMat (Z d) ℂ) :
    (Fintype.card (Z d × Z d) : ℝ)⁻¹ • ∑ pq, T.conj (weyl pq).val =
      (T.trace / Fintype.card (Z d)) • (1 : HermitianMat (Z d) ℂ) := by
  ext1; rw [HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, HermitianMat.conj_apply, weyl,
    Complex.real_smul, Fintype.card_prod, ZMod.card, Nat.cast_mul]
  change
    ((((d : ℝ) * d)⁻¹ : ℝ) : ℂ) *
        (∑ pq : Z d × Z d, (mat pq.1 pq.2 * T.mat * (mat pq.1 pq.2)ᴴ) i j) =
      ((T.trace / d : ℝ) : ℂ) * (1 : Matrix (Z d) (Z d) ℂ) i j
  rw [matrix_sum, Matrix.one_apply]; split_ifs
  · have hT : (T.trace : ℂ) = T.mat.trace := T.trace_eq_trace_rc
    push_cast; rw [hT]; field_simp
  · simp

private lemma hilbert_schmidt (x y : Z d × Z d) :
    ((mat x.1 x.2)ᴴ * mat y.1 y.2).trace = if x = y then (d : ℂ) else 0 := by
  change (∑ j, ∑ k, star (mat x.1 x.2 k j) * mat y.1 y.2 k j) = _
  have hs (j : Z d) :
    ∑ k, star (mat x.1 x.2 k j) * mat y.1 y.2 k j =
      if x.2 = y.2 then ch ((y.1 - x.1) * j) else 0 := by
    rw [Finset.sum_eq_single (j + x.2)]
    · by_cases he : x.2 = y.2
      · simp only [mat, Matrix.of_apply, he, ite_true]
        rw [mul_comm, ch_star, show (y.1 - x.1) * j = y.1 * j + -(x.1 * j) by ring]
        exact (ZMod.stdAddChar.map_add_eq_mul ..).symm
      · simp [mat, he]
    · intro k _ hk; simp [mat, hk]
    · simp
  simp_rw [hs]; by_cases h : x.2 = y.2
  · simp only [h, ite_true, character_sum, sub_eq_zero]; by_cases f : x.1 = y.1
    · simp [Prod.ext f h]
    · simp [Ne.symm f, show x ≠ y from fun e ↦ f (congrArg Prod.fst e)]
  · simp [h, show x ≠ y from fun e ↦ h (congrArg Prod.snd e)]

/-! ## C. Conversion to sender-first tensor order -/

/-- **One locally encoded signal.** In sender-first register order the state is
$(U\otimes I)\rho_{AB}(U^*\otimes I)$. Alice acts on her own register only; after transmission
Bob has access to both registers.

Source: T. Hiroshima, *Optimal dense coding with mixed state entanglement*, J. Phys. A: Math. Gen.
34 (2001), no. 35, 6907–6912, [DOI](https://doi.org/10.1088/0305-4470/34/35/316), read in
[arXiv:quant-ph/0009048v2, (8)–(10), p. 3](https://arxiv.org/pdf/quant-ph/0009048v2#page=3).
Hiroshima takes both registers to have dimension $d$; this definition also allows unequal finite
register dimensions. -/
def encodedState (ρ : MState (A × B)) (U : Matrix.unitaryGroup A ℂ) : MState (A × B) :=
  ρ.uConj (U ⊗ᵤ (1 : Matrix.unitaryGroup B ℂ))

private lemma sig_swap (ρ : MState (A × B)) (U : Matrix.unitaryGroup A ℂ) :
    (encodedState ρ U).SWAP = enc ρ.SWAP U := by
  let e := Equiv.prodComm B A; let u := U.val ⊗ₖ (1 : Matrix B B ℂ)
  let v := (1 : Matrix B B ℂ) ⊗ₖ U.val
  have hv : u.submatrix e e = v := by
    ext ⟨a, b⟩ ⟨c, f⟩
    change U.val b f * (1 : Matrix B B ℂ) a c = (1 : Matrix B B ℂ) a c * U.val b f
    rw [mul_comm]
  apply MState.ext; apply HermitianMat.ext
  change (u * ρ.m * uᴴ).submatrix e e = v * (ρ.m.submatrix e e) * vᴴ
  rw [← Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.submatrix_mul_equiv _ _ e e e, ←
    Matrix.conjTranspose_submatrix, hv]

/-- **Mean signal state.** For a finite message distribution $p$ and a unitary encoding $U_x$
on Alice's system, average the actual encoded states with weights $p_x$.

Source: T. Hiroshima, *Optimal dense coding with mixed state entanglement*, J. Phys. A: Math. Gen.
34 (2001), no. 35, 6907–6912, [DOI](https://doi.org/10.1088/0305-4470/34/35/316), read in
[arXiv:quant-ph/0009048v2, (8)–(10), p. 3](https://arxiv.org/pdf/quant-ph/0009048v2#page=3).
Hiroshima takes both registers to have dimension $d$; this definition also allows unequal finite
register dimensions. -/
def averageState (ρ : MState (A × B)) (p : ProbDistribution X) (U : X → Matrix.unitaryGroup A ℂ) :
    MState (A × B) := Ensemble.mix ⟨fun x ↦ encodedState ρ (U x), p⟩

private lemma avgs_swap (ρ : MState (A × B)) (D : ProbDistribution X)
    (U : X → Matrix.unitaryGroup A ℂ) : (averageState ρ D U).SWAP = avg ρ.SWAP D U := by
  ext ⟨b, a⟩ ⟨c, f⟩; change (averageState ρ D U).m (a, b) (f, c) = (avg ρ.SWAP D U).m (b, a) (c, f)
  rw [show (averageState ρ D U).m = ∑ i, (D i : ℝ) • (encodedState ρ (U i)).m
      from Ensemble.mix_of _,
    show (avg ρ.SWAP D U).m = ∑ i, (D i : ℝ) • (enc ρ.SWAP (U i)).m from Ensemble.mix_of _]
  simp only [Matrix.sum_apply, Matrix.smul_apply]; apply Finset.sum_congr rfl; intro i _
  congr 1; exact congrArg (fun s : MState (B × A) ↦ s.m (b, a) (c, f)) (sig_swap ρ (U i))

/-- **Von Neumann entropy in bits.** For eigenvalues $\lambda_i$ of the density matrix $\rho$,
this is $-\sum_i\lambda_i\log_2\lambda_i$, with zero summands at zero eigenvalues. The division
by $\ln 2$ converts the natural-log von Neumann entropy to bits.

Source: T. Hiroshima, *Optimal dense coding with mixed state entanglement*, J. Phys. A: Math. Gen.
34 (2001), no. 35, 6907–6912, [DOI](https://doi.org/10.1088/0305-4470/34/35/316), read in
[arXiv:quant-ph/0009048v2, (8)–(10), p. 3](https://arxiv.org/pdf/quant-ph/0009048v2#page=3). -/
def entropyBits {I : Type*} [Fintype I] [DecidableEq I] (ρ : MState I) : ℝ :=
  Sᵥₙ ρ / Real.log 2

/-- **Holevo information of the unitary encoding.** For signal states $\rho_x$ with probabilities
$p_x$ this is $S_{\mathrm{bits}}(\sum_x p_x\rho_x)-\sum_x p_x S_{\mathrm{bits}}(\rho_x)$.
Here $S_{\mathrm{bits}}$ is the von Neumann entropy with logarithms to base two. This is an ensemble
quantity, not the mutual information of any specified measurement.

Source: T. Hiroshima, *Optimal dense coding with mixed state entanglement*, J. Phys. A: Math. Gen.
34 (2001), no. 35, 6907–6912, [DOI](https://doi.org/10.1088/0305-4470/34/35/316), read in
[arXiv:quant-ph/0009048v2, (8)–(10), p. 3](https://arxiv.org/pdf/quant-ph/0009048v2#page=3).
Hiroshima takes both registers to have dimension $d$; this definition also allows unequal finite
register dimensions. -/
def holevoBits (ρ : MState (A × B)) (p : ProbDistribution X) (U : X → Matrix.unitaryGroup A ℂ) :
    ℝ := entropyBits (averageState ρ p U) - ∑ x, (p x : ℝ) * entropyBits (encodedState ρ (U x))

private lemma info_swap (ρ : MState (A × B)) (D : ProbDistribution X)
    (U : X → Matrix.unitaryGroup A ℂ) : holevoBits ρ D U = chi ρ.SWAP D U := by
  rw [chi_eq, ← avgs_swap, Sᵥₙ_of_SWAP_eq, Sᵥₙ_of_SWAP_eq]
  simp only [holevoBits, entropyBits, encodedState, ent_u, ← Finset.sum_mul, D.normalized, one_mul]
  ring

private lemma avg_weyl' (ρ : MState (B × Z d)) :
    avg ρ ProbDistribution.uniform weyl = ρ.traceRight ⊗ᴹ MState.uniform := by
  ext1; rw [avg_eq]; convert twirling_average_eq (Z d × Z d) weyl herm_twirl ρ using 1
  simp only [ProbDistribution.uniform_def, Finset.card_univ, one_div, enc]

private lemma sw_prod (ρ : MState A) (σ : MState B) : (ρ ⊗ᴹ σ).SWAP = σ ⊗ᴹ ρ := by
  ext ⟨i, j⟩ ⟨k, l⟩; change ρ.m j l * σ.m i k = σ.m i k * ρ.m j l; rw [mul_comm]

private lemma avg_weyl (ρ : MState (Z d × B)) :
    averageState ρ ProbDistribution.uniform weyl = MState.uniform ⊗ᴹ ρ.traceLeft := by
  have hh := congrArg MState.SWAP (avgs_swap ρ ProbDistribution.uniform weyl)
  rw [avg_weyl', sw_prod, MState.traceRight_SWAP, MState.SWAP_SWAP] at hh; exact hh


/-! ## D. The fixed-resource optimum in bits -/

/-- **Weyl code alphabet.** For any positive dimension $d$, the labels $(p,q)$ run independently
over $\mathbb Z/d\mathbb Z$. The encoding sends $|j\rangle$ to
$\exp(2\pi i p j/d)|j+q\rangle$. No primality condition is imposed on $d$.

Source: T. Hiroshima, *Optimal dense coding with mixed state entanglement*, J. Phys. A: Math. Gen.
34 (2001), no. 35, 6907–6912, [DOI](https://doi.org/10.1088/0305-4470/34/35/316), read in
[arXiv:quant-ph/0009048v2, (11)–(12), p. 4](https://arxiv.org/pdf/quant-ph/0009048v2#page=4). -/
def weylUnitary (x : ZMod d × ZMod d) : Matrix.unitaryGroup (ZMod d) ℂ :=
  ⟨.of fun a b ↦ if a = b+x.2 then ZMod.stdAddChar (x.1*b) else 0, by exact unit x.1 x.2⟩

/-- **Orthogonality of the Weyl encodings.** The trace of $U_x^*U_y$ is $d$ when the two
labels agree and zero otherwise, so the $d^2$ unitaries are mutually orthogonal in the
Hilbert–Schmidt inner product.

Source: T. Hiroshima, *Optimal dense coding with mixed state entanglement*, J. Phys. A: Math. Gen.
34 (2001), no. 35, 6907–6912, [DOI](https://doi.org/10.1088/0305-4470/34/35/316), read in
[arXiv:quant-ph/0009048v2, (11)–(12), p. 4](https://arxiv.org/pdf/quant-ph/0009048v2#page=4). -/
lemma weyl_orthogonal (x y : ZMod d × ZMod d) :
    ((weylUnitary x).valᴴ * (weylUnitary y).val).trace = if x=y then (d : ℂ) else 0 := by
  exact hilbert_schmidt x y

/-- **Average of the uniform Weyl code.** On any shared state of two $d$-level systems, uniform
local Weyl encoding replaces Alice's system by $I/d$ and removes all correlations with Bob's
system. Bob's reduced density matrix is unchanged: the mean is exactly $(I/d)\otimes\rho_B$.

Source: T. Hiroshima, *Optimal dense coding with mixed state entanglement*, J. Phys. A: Math. Gen.
34 (2001), no. 35, 6907–6912, [DOI](https://doi.org/10.1088/0305-4470/34/35/316), read in
[arXiv:quant-ph/0009048v2, Lemma 1, (13)–(16),
p. 4](https://arxiv.org/pdf/quant-ph/0009048v2#page=4). -/
theorem weyl_average (ρ : MState (ZMod d × ZMod d)) :
    averageState ρ ProbDistribution.uniform weylUnitary = MState.uniform ⊗ᴹ ρ.traceLeft := by
  exact avg_weyl ρ

/-- **Maximum dense-coding Holevo information for a fixed resource.** Let $\rho_{AB}$ be any
mixed or pure state of two $d$-level systems. Alice sends her register after a local unitary
encoding of a finite classical message. The maximum Holevo information over all such encodings
and message probabilities is $\log_2 d+S_{\mathrm{bits}}(\rho_B)-S_{\mathrm{bits}}(\rho_{AB})$ bits.
Here $S_{\mathrm{bits}}$ is the von Neumann entropy with logarithms to base two. The equiprobable
$d^2$ Weyl encodings attain it. This concerns unitary encodings only, with no preprocessing that
replaces the shared state, and does not assert single-use accessible information.

Source: T. Hiroshima, *Optimal dense coding with mixed state entanglement*, J. Phys. A: Math. Gen.
34 (2001), no. 35, 6907–6912, [DOI](https://doi.org/10.1088/0305-4470/34/35/316), read in
[arXiv:quant-ph/0009048v2, Theorem 1, (24)–(25),
p. 6](https://arxiv.org/pdf/quant-ph/0009048v2#page=6),
with (8)–(9), p. 3, Lemma 1, (13), p. 4, and (31), p. 7. Hiroshima uses the Holevo quantity as
the capacity and attributes its asymptotic achievability to [9, 10]; those works were not
consulted here. -/
theorem optimal_holevo (ρ : MState (ZMod d × ZMod d)) :
    let value := Real.logb 2 d + entropyBits ρ.traceLeft - entropyBits ρ
    IsGreatest {s : ℝ | ∃ (X : Type) (fX : Fintype X), letI := fX
      ∃ (p : ProbDistribution X) (U : X → Matrix.unitaryGroup (ZMod d) ℂ), holevoBits ρ p U = s}
      value ∧ holevoBits ρ ProbDistribution.uniform weylUnitary = value := by
  intro value
  have conv : (Real.log d + Sᵥₙ ρ.traceLeft - Sᵥₙ ρ)/Real.log 2 = value := by
    simp only [value, entropyBits, Real.logb]; ring
  have attained : holevoBits ρ ProbDistribution.uniform weylUnitary = value := by
    change holevoBits ρ ProbDistribution.uniform weyl = _
    rw [info_swap, chi_eq, avg_weyl', ent_prod, ent_uniform, ZMod.card, MState.traceRight_SWAP,
      Sᵥₙ_of_SWAP_eq, add_comm (Sᵥₙ ρ.traceLeft)]; exact conv
  refine ⟨⟨⟨ZMod d × ZMod d, inferInstance, ProbDistribution.uniform, weylUnitary, attained⟩,
    ?_⟩, attained⟩
  rintro _ ⟨X, fX, p, U, rfl⟩
  rw [info_swap]
  have h := upper ρ.SWAP p U
  rw [MState.traceRight_SWAP, Sᵥₙ_of_SWAP_eq, ZMod.card, conv] at h; exact h

end FixedResourceDenseCoding
