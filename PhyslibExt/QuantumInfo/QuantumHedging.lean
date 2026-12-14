/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Channels.CPTP
public import QuantumInfo.States.Pure.Qubit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Perfect hedging in two independent quantum tests

## i. One test

The verifier sends half a Bell pair and measures the returned pair against an entangled
ket. The untouched register stays maximally mixed. This bounds the probability of passing
a single test, and the identity channel attains the bound.

## ii. Two tests

A joint phase flip on the two transmitted qubits makes the two outcomes opposite. Neither
test is certain to pass, but one of them always does.
-/

noncomputable section
open Matrix HermitianMat Real
open scoped Kronecker Matrix ComplexOrder
namespace PhyslibExt.QuantumInfo.QuantumHedging

/-- A single returned qubit together with the retained verifier qubit. -/
private abbrev Pair := Qubit × Qubit
/-- Cosine of the test angle. -/
private abbrev c := Real.cos (Real.pi / 8)
/-- Sine of the test angle. -/
private abbrev s := Real.sin (Real.pi / 8)
/-- Bell amplitude. -/
private abbrev r := (Real.sqrt 2)⁻¹
private lemma cs_unit : c ^ 2 + s ^ 2 = 1 := cos_sq_add_sin_sq _
private lemma cs_nonneg : 0 ≤ c ∧ 0 ≤ s := by
  constructor
  · rw [c, cos_pi_div_eight]; positivity
  · rw [s, sin_pi_div_eight]; positivity
private lemma r_sq : r ^ 2 = 1 / 2 := by norm_num [r, inv_pow, Real.sq_sqrt]
private lemma angles : 2 * s * c = r ∧ c ^ 2 - s ^ 2 = r := by
  have h : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  have h' : Real.sqrt 2 / 2 = r := by
    dsimp [r]; field_simp; nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  have hs := Real.sin_two_mul (Real.pi / 8); rw [h, sin_pi_div_four, h'] at hs
  have hc := Real.cos_two_mul (Real.pi / 8); rw [h, cos_pi_div_four, h'] at hc
  exact ⟨by linarith only [hs], by linarith only [hc, cs_unit]⟩

/-- A real unit ket supported on the two equal-bit words. -/
private def equalBits (a b : ℝ) (norm : a ^ 2 + b ^ 2 = 1) : Ket Pair :=
  ⟨fun (i, j) ↦ if i = j then (if i = 0 then (a : ℂ) else (b : ℂ)) else 0, by
    simpa [Fintype.sum_prod_type, Fin.sum_univ_two] using norm⟩
/-- **Passing ket in the hedging test.** The returned qubit and the retained qubit are
projected onto $v=\cos(\pi/8)|00\rangle+\sin(\pi/8)|11\rangle$ to decide a pass.

Source: A. Molina and J. Watrous, *Hedging bets with correlated quantum strategies*,
Proc. R. Soc. A 468 (2012), no. 2145, 2614–2629,
[DOI](https://doi.org/10.1098/rspa.2011.0621), read in
[arXiv:1104.1140v2, single-test construction, p. 9](https://arxiv.org/pdf/1104.1140v2#page=9). -/
public def passKet : Ket (Qubit × Qubit) := equalBits c s cs_unit
/-- A unit vector in the rejecting subspace of the test. -/
private def rejectKet : Ket Pair := equalBits (-s) c (by nlinarith [cs_unit])
/-- Projector for passing (`true`) or its orthogonal complement for failing (`false`). -/
private def effect (pass : Bool) : Matrix Pair Pair ℂ :=
  if pass then (MState.pure passKet).m else 1 - (MState.pure passKet).m
/-- State returned by the channel acting on the first register of a Bell pair. -/
private abbrev returned (Φ : CPTPMap Qubit Qubit) :=
  (Φ ⊗ᶜᵖ (CPTPMap.id : CPTPMap Qubit Qubit)) (MState.pure (Ket.MES Qubit))
/-- **Single-test pass probability.** Prepare a Bell pair, act by the supplied channel on
its first qubit only, and take the Born probability of the passing projector.

Source: Molina and Watrous, [test and (2), p. 9](https://arxiv.org/pdf/1104.1140v2#page=9). -/
public def singlePass (Φ : CPTPMap Qubit Qubit) : ℝ :=
  ((MState.pure passKet).m * (returned Φ).m).trace.re

private lemma marginal (Φ : CPTPMap Qubit Qubit) (j : Qubit) :
    ((returned Φ).m (0, j) (0, j)).re + ((returned Φ).m (1, j) (1, j)).re = 1 / 2 := by
  have eq := Φ.map.choi_matrix_state_rep
  change Φ.choi = (_ : ℂ) • (returned Φ).m at eq
  rw [Fintype.card_fin, Nat.cast_ofNat] at eq
  have t := (Φ.map.IsTracePreserving_iff_trace_choi).mp Φ.TP
  change Φ.choi.traceLeft = 1 at t
  rw [eq] at t
  have atj := congrArg Complex.re (congrFun₂ t j j)
  simp [Matrix.traceLeft, Fin.sum_univ_two] at atj
  linarith

private lemma equalBits_score (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (τ : MState Pair) :
    ((MState.pure (equalBits u v h)).m * τ.m).trace.re =
      u ^ 2 * (τ.m (0, 0) (0, 0)).re + v ^ 2 * (τ.m (1, 1) (1, 1)).re +
        2 * u * v * (τ.m (0, 0) (1, 1)).re := by
  have cross : (τ.m (1, 1) (0, 0)).re = (τ.m (0, 0) (1, 1)).re := by
    simpa using congrArg Complex.re (τ.Hermitian.apply (0, 0) (1, 1))
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_prod_type,
    MState.pure_apply, equalBits, Ket.apply, Complex.mul_re, Complex.mul_im, cross]
  ring

private lemma single_formula (Φ : CPTPMap Qubit Qubit) :
    let A := (returned Φ).m
    singlePass Φ = c ^ 2 * (A (0, 0) (0, 0)).re + s ^ 2 * (A (1, 1) (1, 1)).re +
      2 * c * s * (A (0, 0) (1, 1)).re := equalBits_score c s cs_unit _

private lemma bound (Φ : CPTPMap Qubit Qubit) : singlePass Φ ≤ c ^ 2 := by
  let A := (returned Φ).m
  let a := (A (0, 0) (0, 0)).re
  let b := (A (1, 1) (1, 1)).re
  let z := (A (0, 0) (1, 1)).re
  have diag (i : Pair) : 0 ≤ (A i i).re :=
    (Complex.nonneg_iff.mp ((returned Φ).psd.diag_nonneg (i := i))).1
  have ha : a ≤ 1 / 2 := by linarith [marginal Φ 0, diag (1, 0)]
  have hb : b ≤ 1 / 2 := by linarith [marginal Φ 1, diag (0, 1)]
  have cross : (A (1, 1) (0, 0)).re = z := by
    simpa [A, z] using congrArg Complex.re ((returned Φ).Hermitian.apply (0, 0) (1, 1))
  -- Positivity on |00⟩ − |11⟩ bounds the only coherence entering the pass probability.
  let x : Pair → ℂ := fun (i, j) ↦ if i = j then (if i = 0 then 1 else -1) else 0
  have pos := (Complex.nonneg_iff.mp ((returned Φ).psd.dotProduct_mulVec_nonneg x)).1
  change 0 ≤ (star x ⬝ᵥ A *ᵥ x).re at pos
  simp only [dotProduct, Fin.isValue, Pi.star_apply, RCLike.star_def, mulVec, mul_ite, mul_one,
    mul_neg, mul_zero, Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Fin.sum_univ_two, one_ne_zero, map_one, one_mul, zero_ne_one, map_zero, zero_mul, add_zero,
    map_neg, neg_mul, neg_add_rev, neg_neg, zero_add, Complex.add_re, Complex.neg_re, cross, x]
    at pos
  have hz : 2 * z ≤ a + b := by dsimp [a, b]; linarith
  rw [single_formula]; change c ^ 2 * a + s ^ 2 * b + 2 * c * s * z ≤ c ^ 2
  obtain ⟨hc, hs⟩ := cs_nonneg
  nlinarith only [mul_nonneg (mul_nonneg hc hs) (sub_nonneg.mpr hz),
    mul_nonneg (mul_nonneg (add_nonneg hc hs) hc) (sub_nonneg.mpr ha),
    mul_nonneg (mul_nonneg (add_nonneg hc hs) hs) (sub_nonneg.mpr hb), angles.1, angles.2]

private lemma bell_entry (i j : Qubit) :
    (Ket.MES Qubit).vec (i, j) = if i = j then (r : ℂ) else 0 := by
  classical
  by_cases h : i = j <;> simp [Ket.MES, h, r, one_div]
private lemma returned_id : returned CPTPMap.id = MState.pure (Ket.MES Qubit) := by
  apply MState.ext_m
  change (MatrixMap.kron (MatrixMap.id Qubit ℂ) (MatrixMap.id Qubit ℂ)) _ = _
  rw [MatrixMap.kron_id_id]; rfl
private lemma id_value : singlePass CPTPMap.id = c ^ 2 := by
  rw [single_formula, returned_id]
  have entry (i j : Qubit) : ((MState.pure (Ket.MES Qubit)).m (i, i) (j, j)).re = 1 / 2 := by
    change ((Ket.MES Qubit).vec (i, i) * star ((Ket.MES Qubit).vec (j, j))).re = _
    simp only [bell_entry, ite_true, RCLike.star_def, Complex.conj_ofReal,
      Complex.ofReal_re, ← pow_two, ← Complex.ofReal_pow]; exact r_sq
  rw [entry, entry, entry]; nlinarith only [angles.1, angles.2]
/-- **Optimal single-test pass probability.** Over all qubit channels on the transmitted
qubit, the greatest pass probability is $\cos^2(\pi/8)=(2+\sqrt2)/4<1$. The identity
channel attains it.

Source: A. Molina and J. Watrous, *Hedging bets with correlated quantum strategies*,
Proc. R. Soc. A 468 (2012), no. 2145, 2614–2629,
[DOI](https://doi.org/10.1098/rspa.2011.0621), read in
[arXiv:1104.1140v2, the example and (2), pp. 9–10](https://arxiv.org/pdf/1104.1140v2#page=9).
Attainment by the identity channel is proved here. -/
public theorem single_optimum : IsGreatest (Set.range singlePass) (Real.cos (Real.pi / 8) ^ 2) ∧
    singlePass CPTPMap.id = Real.cos (Real.pi / 8) ^ 2 ∧ Real.cos (Real.pi / 8) ^ 2 < 1 := by
  refine ⟨⟨⟨_, id_value⟩, fun _ ⟨Φ, h⟩ ↦ h ▸ bound Φ⟩, id_value, ?_⟩
  rw [cos_pi_div_eight, div_pow, Real.sq_sqrt (by positivity)]
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]

/-- Tensor product of two amplitude functions, without a normalization hypothesis. -/
private abbrev tensor {ι κ : Type*} (a : ι → ℂ) (b : κ → ℂ) (ij : ι × κ) : ℂ := a ij.1 * b ij.2
/-- The two independent Bell pairs after a unitary acts on their transmitted halves. The
indices are in test order: returned qubit, retained qubit, returned qubit, retained qubit. -/
private def wave (U : Matrix.unitaryGroup Pair ℂ) (p : Pair × Pair) : ℂ :=
  let group := Equiv.prodProdProdComm Qubit Qubit Qubit Qubit
  let input := (Ket.MES Qubit) ⊗ᵠ (Ket.MES Qubit)
  ((Matrix.unitary_kron U (1 : Matrix.unitaryGroup Pair ℂ)).val *ᵥ
    (input.relabel group).vec) (group p)

private lemma wave_sum (U : Matrix.unitaryGroup Pair ℂ) (p : Pair × Pair) :
    wave U p = ∑ x : Pair, U.val (p.1.1, p.2.1) x *
      ((Ket.MES Qubit) ⊗ᵠ (Ket.MES Qubit)).vec ((x.1, p.1.2), (x.2, p.2.2)) := by
  let b := (Ket.MES Qubit) ⊗ᵠ (Ket.MES Qubit)
  change (∑ t : Pair × Pair, (U.val (p.1.1, p.2.1) t.1 *
    (1 : Matrix Pair Pair ℂ) (p.1.2, p.2.2) t.2) * b.vec ((t.1.1, t.2.1), (t.1.2, t.2.2))) = _
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_eq_single (p.1.2, p.2.2)]
  · simp [b]
  · intro t _ ht; simp [Ne.symm ht]
  · simp

/-- **Joint outcome probability.** The verifier prepares two independent Bell pairs and uses
the same pass projector on each. A joint unitary acts only on the two transmitted qubits. The
first and second outcomes are indicated separately, with `true` denoting a pass.

Source: Molina and Watrous,
[two-test construction, p. 10](https://arxiv.org/pdf/1104.1140v2#page=10). -/
public def jointProbability (U : Matrix.unitaryGroup (Qubit × Qubit) ℂ) (i j : Bool) : ℝ :=
  (star (wave U) ⬝ᵥ (effect i ⊗ₖ effect j) *ᵥ wave U).re

private lemma wave_entry (U : Matrix.unitaryGroup Pair ℂ) (p : Pair × Pair) :
    wave U p = U.val (p.1.1, p.2.1) (p.1.2, p.2.2) * (1 / 2 : ℂ) := by
  rw [wave_sum, Finset.sum_eq_single (p.1.2, p.2.2)]
  · change _ * ((Ket.MES Qubit).vec (_, _) * (Ket.MES Qubit).vec (_, _)) = _
    simp only [bell_entry, ite_true]; congr 1
    rw [← Complex.ofReal_mul, show r * r = 1 / 2 by nlinarith only [r_sq]]; norm_num
  · rintro ⟨u, v⟩ _ h
    change _ * ((Ket.MES Qubit).vec (u, _) * (Ket.MES Qubit).vec (v, _)) = _
    rw [bell_entry, bell_entry]; split_ifs with e f <;> simp_all
  · simp

/-- **Hedging phase flip.** On the two transmitted qubits this diagonal unitary negates
$|00\rangle$ and fixes the other three computational basis vectors.

Source: Molina and Watrous, [the phase flip, p. 10](https://arxiv.org/pdf/1104.1140v2#page=10). -/
@[expose] public def phaseFlip : Matrix.unitaryGroup (Qubit × Qubit) ℂ :=
  ⟨Matrix.diagonal (fun p ↦ if p = (0, 0) then -1 else 1), by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext p q
    by_cases h : p = q
    · subst q; by_cases e : p = (0, 0) <;> simp [e]
    · simp [h]⟩

private lemma tensor_act {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι ι ℂ)
    (B : Matrix κ κ ℂ) (u : ι → ℂ) (v : κ → ℂ) :
    (A ⊗ₖ B) *ᵥ (tensor u v) = tensor (A *ᵥ u) (B *ᵥ v) := by
  funext ⟨i, j⟩; simp only [mulVec, dotProduct, tensor, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl
  intro x _; apply Finset.sum_congr rfl; intro y _; ring
private lemma tensor_dot {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u a : ι → ℂ) (v b : κ → ℂ) :
    star (tensor u v) ⬝ᵥ tensor a b = (star u ⬝ᵥ a) * (star v ⬝ᵥ b) := by
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, Pi.star_apply,
    tensor, star_mul']
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl
  intro y _; ring

private lemma bits_dot (a b x y : ℝ) (h k) :
    star (equalBits a b h).vec ⬝ᵥ (equalBits x y k).vec = ((a * x + b * y : ℝ) : ℂ) := by
  simp [equalBits, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
private lemma orth : star passKet.vec ⬝ᵥ rejectKet.vec = 0 := by
  change star (equalBits c s _).vec ⬝ᵥ (equalBits (-s) c _).vec = _
  rw [bits_dot, show c * (-s) + s * c = 0 by ring, Complex.ofReal_zero]
private lemma unit_dot {ι : Type*} [Fintype ι] (u : Ket ι) :
    star u.vec ⬝ᵥ u.vec = 1 := by
  classical
  have h := (MState.pure u).tr'
  change (vecMulVec u.vec (star u.vec)).trace = 1 at h
  rwa [trace_vecMulVec, dotProduct_comm] at h
private lemma orth' : star rejectKet.vec ⬝ᵥ passKet.vec = 0 := by
  change star (equalBits (-s) c _).vec ⬝ᵥ (equalBits c s _).vec = _
  rw [bits_dot, show (-s) * c + c * s = 0 by ring, Complex.ofReal_zero]
private lemma projection_v : (MState.pure passKet).m *ᵥ passKet.vec = passKet.vec := by
  change vecMulVec _ (star passKet.vec) *ᵥ _ = _; rw [vecMulVec_mulVec, unit_dot]; simp; rfl
private lemma projection_w : (MState.pure passKet).m *ᵥ rejectKet.vec = 0 := by
  change vecMulVec _ (star passKet.vec) *ᵥ _ = _; rw [vecMulVec_mulVec, orth]; simp
private lemma effect_v (i : Bool) : effect i *ᵥ passKet.vec = if i then passKet.vec else 0 := by
  cases i <;> simp [effect, Matrix.sub_mulVec, projection_v]
private lemma effect_w (i : Bool) : effect i *ᵥ rejectKet.vec = if i then 0 else rejectKet.vec := by
  cases i <;> simp [effect, Matrix.sub_mulVec, projection_w]

private lemma flipped : wave phaseFlip = (r : ℂ) •
    (tensor passKet.vec rejectKet.vec + tensor rejectKet.vec passKet.vec) := by
  funext ⟨⟨i, j⟩, k, l⟩
  rw [wave_entry]; dsimp only [phaseFlip, Pi.smul_apply, smul_eq_mul, Pi.add_apply, tensor,
    passKet, rejectKet, equalBits]
  have e₁ : r * (c * (-s) + (-s) * c) = -(1 / 2) := by
    nlinarith only [congrArg (r * ·) angles.1, r_sq]
  have e₂ : r * (c * c + (-s) * s) = 1 / 2 := by nlinarith only [congrArg (r * ·) angles.2, r_sq]
  have e₃ : r * (s * c + c * s) = 1 / 2 := by nlinarith only [congrArg (r * ·) angles.1, r_sq]
  generalize c = C at *; generalize s = S at *; generalize r = R at *
  have h₁ := congrArg Complex.ofReal e₁; have h₂ := congrArg Complex.ofReal e₂
  have h₃ := congrArg Complex.ofReal e₃; push_cast at h₁ h₂ h₃
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Matrix.diagonal_apply] <;>
      first | linear_combination -h₁ | linear_combination -h₂ | linear_combination -h₃

/-- **Perfect hedging in two tests.** The received-qubit phase flip passes exactly one of
two independently administered tests. Each mixed outcome has probability one half; the
two equal outcomes both have probability zero.

Source: A. Molina and J. Watrous, *Hedging bets with correlated quantum strategies*,
Proc. R. Soc. A 468 (2012), no. 2145, 2614–2629,
[DOI](https://doi.org/10.1098/rspa.2011.0621), read in
[arXiv:1104.1140v2, two-test outcomes, p. 10](https://arxiv.org/pdf/1104.1140v2#page=10). -/
public theorem perfect_hedging (i j : Bool) :
    jointProbability phaseFlip i j = if i = j then 0 else 1 / 2 := by
  let v := passKet.vec; let w := rejectKet.vec
  let a := tensor v w; let b := tensor w v
  have aa : star a ⬝ᵥ a = 1 := by rw [tensor_dot, unit_dot, unit_dot, mul_one]
  have bb : star b ⬝ᵥ b = 1 := by rw [tensor_dot, unit_dot, unit_dot, mul_one]
  have ab : star a ⬝ᵥ b = 0 := by rw [tensor_dot, orth, zero_mul]
  have ba : star b ⬝ᵥ a = 0 := by rw [tensor_dot, orth', zero_mul]
  have sm (u : Pair → ℂ) : tensor u (0 : Pair → ℂ) = 0 ∧ tensor (0 : Pair → ℂ) u = 0 :=
    ⟨funext (by intro p; simp [tensor]), funext (by intro p; simp [tensor])⟩
  -- The two product terms are orthonormal and have opposite local measurement outcomes.
  have action (k l : Bool) : (effect k ⊗ₖ effect l) *ᵥ (a + b) =
      (if k && !l then a else 0) + (if !k && l then b else 0) := by
    rw [Matrix.mulVec_add, tensor_act, tensor_act, effect_v, effect_w, effect_w, effect_v]
    cases k <;> cases l <;> simp [sm] <;> rfl
  have ψ : wave phaseFlip = (r : ℂ) • (a + b) := flipped
  rw [jointProbability, ψ, Matrix.mulVec_smul, action, star_smul, star_add, dotProduct_smul,
    smul_dotProduct, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← Complex.ofReal_mul, ← pow_two, r_sq]
  cases i <;> cases j <;> simp [add_dotProduct, aa, bb, ab, ba]

/-- **Independent identity responses.** When the prover returns both qubits untouched,
the probability of failing both tests is the square of the single-test failure probability.
In particular it is positive, unlike the double failure probability under the phase flip.

Source: Molina and Watrous,
[the independent-test comparison, p. 2](https://arxiv.org/pdf/1104.1140v2#page=2)
and [the qubit example, pp. 9–10](https://arxiv.org/pdf/1104.1140v2#page=9).
The double-failure value for this test is derived here. -/
public theorem identity_double_failure :
    jointProbability 1 false false = (1 - singlePass CPTPMap.id) ^ 2 ∧
      0 < jointProbability 1 false false := by
  let u := (Ket.MES Qubit).vec
  let P := (MState.pure passKet).m
  have waveId : wave 1 = tensor u u := by
    funext ⟨⟨i, j⟩, k, l⟩; rw [wave_entry]
    change ((1 : Matrix Pair Pair ℂ) (i, k) (j, l)) * _ = u (i, j) * u (k, l)
    simp only [Matrix.one_apply, Prod.mk.injEq, u, bell_entry]
    by_cases h : i = j <;> by_cases h' : k = l <;> simp [h, h']
    simpa [r, pow_two, one_div] using (congrArg Complex.ofReal r_sq).symm
  have score : star u ⬝ᵥ P *ᵥ u = (singlePass CPTPMap.id : ℂ) := by
    have e : star u ⬝ᵥ P *ᵥ u = (P * (MState.pure (Ket.MES Qubit)).m).trace := by
      change _ = (P * vecMulVec u (star u)).trace
      rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    rw [e, singlePass, returned_id]; change _ = (((P * _).trace.re : ℝ) : ℂ)
    exact (HermitianMat.inner_eq_trace_rc (MState.pure passKet).M
      (MState.pure (Ket.MES Qubit)).M).symm
  have fail : star u ⬝ᵥ effect false *ᵥ u = (1 - singlePass CPTPMap.id : ℝ) := by
    change star u ⬝ᵥ (1 - P) *ᵥ u = _
    rw [Matrix.sub_mulVec, one_mulVec, dotProduct_sub, unit_dot, score]; push_cast; rfl
  have both : jointProbability 1 false false = (1 - singlePass CPTPMap.id) ^ 2 := by
    rw [jointProbability, waveId, tensor_act, tensor_dot, fail, ← Complex.ofReal_mul,
      Complex.ofReal_re, pow_two]
  refine ⟨both, ?_⟩; rw [both, id_value]; exact sq_pos_of_pos (sub_pos.mpr single_optimum.2.2)

end PhyslibExt.QuantumInfo.QuantumHedging
