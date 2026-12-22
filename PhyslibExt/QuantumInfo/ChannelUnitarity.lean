/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Channels.CPTP

/-!
# Channel unitarity and the purity of the Choi state

## i. The traceless Liouville block

The identity and traceless subspaces are orthogonal for the Hilbert–Schmidt product. Unitarity
uses the squared Hilbert–Schmidt norm of the transfer operator compressed to the latter.

## ii. Normalized Choi state and equality

Trace preservation removes the identity output component for traceless inputs, but does not
remove the image of the identity input. Accounting for that column gives a purity identity
and two nonnegative deficits. A pure normalized Choi state yields one square Kraus operator.
-/

noncomputable section
open Matrix
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace
namespace PhyslibExt.QuantumInfo.ChannelUnitarity

variable {d : ℕ}
/-- Matrices on the physical system. -/
private abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
/-- Transfer matrices in Hilbert–Schmidt matrix-unit coordinates. -/
private abbrev T (d : ℕ) := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ
/-- Scalar projection onto the identity direction. -/
private def center (d : ℕ) : MatrixMap (Fin d) (Fin d) ℂ where
  toFun X := ((d : ℂ)⁻¹ * X.trace) • 1
  map_add' X Y := by rw [trace_add, mul_add, add_smul]
  map_smul' r X := by rw [trace_smul, smul_smul]; simp [smul_eq_mul]; congr 1; ring
/-- Transfer matrix for the identity-direction projector. -/
private abbrev Q (d : ℕ) : T d := MatrixMap.toMatrix (center d)
/-- **Orthogonal projector onto traceless operators.** In the matrix-unit coordinates on the
complex Hilbert–Schmidt space this represents $X\mapsto X-\operatorname{tr}(X)I/d$.

Source: J. Wallman, C. Granade, R. Harper and S. T. Flammia, *Estimating the Coherence of Noise*,
New J. Phys. 17 (2015), 113020, [DOI](https://doi.org/10.1088/1367-2630/17/11/113020), read in
[arXiv:1503.07865v4, (18)–(20), pp. 4–5](https://arxiv.org/pdf/1503.07865v4#page=5). -/
public def tracelessProjector (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := 1 - Q d
/-- Squared Hilbert–Schmidt norm as an operator trace. -/
private abbrev sqHS {a : Type*} [Fintype a] (A : Matrix a a ℂ) : ℝ := (Aᴴ * A).trace.re
/-- **Unitarity of a channel.** Write $P$ for the orthogonal projector onto traceless matrices
and $L$ for the channel's Hilbert–Schmidt transfer matrix. This is the operator trace of
$(PLP)^*(PLP)$ divided by $d^2-1$; the normalization is used for $d\ge2$.

Source: Wallman, Granade, Harper and Flammia, New J. Phys. 17 (2015), 113020,
[DOI](https://doi.org/10.1088/1367-2630/17/11/113020), read in
[arXiv:1503.07865v4, Prop. 1, (19), p. 5](https://arxiv.org/pdf/1503.07865v4#page=5).
Their proposition identifies this expression with the Haar average (4); that equivalence is not
formalized here. -/
public def unitarity (Λ : CPTPMap (Fin d) (Fin d)) : ℝ :=
  let B := tracelessProjector d * MatrixMap.toMatrix Λ.map * tracelessProjector d
  (Bᴴ * B).trace.re / ((d : ℝ) ^ 2 - 1)
private lemma entry (F : MatrixMap (Fin d) (Fin d) ℂ) (a b i j : Fin d) :
    MatrixMap.toMatrix F (a, b) (i, j) = F (Matrix.single i j 1) a b := by
  simp [MatrixMap.toMatrix, LinearMap.toMatrix_apply, Matrix.stdBasis,
    ← Matrix.single_eq_of_single_single]
private lemma q_ent (a b i j : Fin d) : Q d (a, b) (i, j) =
    if a = b ∧ i = j then (d : ℂ)⁻¹ else 0 := by
  rw [Q, entry]; change (((d : ℂ)⁻¹ * (Matrix.single i j 1).trace) • (1 : M d)) a b = _
  by_cases h : a = b <;> by_cases e : i = j <;> simp [Matrix.trace, h, e]
private lemma q_herm : (Q d)ᴴ = Q d := by
  ext ⟨a, b⟩ ⟨i, j⟩; simp only [conjTranspose_apply, q_ent]; split_ifs <;> simp_all [and_comm]
private lemma q_idem [NeZero d] : Q d * Q d = Q d := by
  rw [Q, ← MatrixMap.toMatrix_comp]; apply congrArg MatrixMap.toMatrix; ext1 X
  change ((d : ℂ)⁻¹ * (((d : ℂ)⁻¹ * X.trace) • (1 : M d)).trace) • (1 : M d) = _
  simp [center, NeZero.ne d, mul_comm]
private lemma q_tp (Λ : CPTPMap (Fin d) (Fin d)) : Q d * MatrixMap.toMatrix Λ.map = Q d := by
  rw [Q, ← MatrixMap.toMatrix_comp]; apply congrArg MatrixMap.toMatrix; ext1 X
  change ((d : ℂ)⁻¹ * (Λ.map X).trace) • (1 : M d) = ((d : ℂ)⁻¹ * X.trace) • (1 : M d); rw [Λ.TP X]
private lemma compression [NeZero d] (Λ : CPTPMap (Fin d) (Fin d)) :
    tracelessProjector d * MatrixMap.toMatrix Λ.map * tracelessProjector d=
      MatrixMap.toMatrix Λ.map * tracelessProjector d := by
  let L := MatrixMap.toMatrix Λ.map; have h : Q d * L = Q d := q_tp Λ
  dsimp only [tracelessProjector]; change (1 - Q d) * L * (1 - Q d) = L * (1 - Q d)
  rw [Matrix.sub_mul, Matrix.one_mul, h, Matrix.sub_mul, Matrix.mul_sub (Q d),
    Matrix.mul_one, q_idem, sub_self, sub_zero]
private lemma energy_projector {a : Type*} [Fintype a] (L P : Matrix a a ℂ)
    (h : Pᴴ = P) (h₂ : P * P = P) :
    sqHS (L * P) = (P * (Lᴴ * L)).trace.re := by
  unfold sqHS; rw [conjTranspose_mul, h, ← Matrix.mul_assoc (P * Lᴴ), trace_mul_cycle]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P P, h₂]
private lemma splitting [NeZero d] (L : T d) :
    sqHS (L * tracelessProjector d) + sqHS (L * Q d) = sqHS L := by
  let P := tracelessProjector d
  have ph : Pᴴ = P := by simp [P, tracelessProjector, q_herm]
  have pi : P * P = P := by simp [P, tracelessProjector, Matrix.sub_mul, Matrix.mul_sub, q_idem]
  rw [energy_projector L P ph pi, energy_projector L (Q d) q_herm q_idem,
    ← Complex.add_re, ← trace_add, ← Matrix.add_mul]
  simp [P, tracelessProjector, sqHS]
private lemma sum_sq {a : Type*} [Fintype a] (A : Matrix a a ℂ) :
    sqHS A = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  unfold sqHS
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re]
  rw [Finset.sum_comm]
-- Choi reshuffling permutes the four matrix indices and preserves the sum of squared moduli.
private lemma reshuffle (Λ : CPTPMap (Fin d) (Fin d)) :
    sqHS (MatrixMap.toMatrix Λ.map) = sqHS Λ.choi := by
  simp only [sum_sq, Fintype.sum_prod_type, entry, CPTPMap.choi, MatrixMap.choi_matrix]
  apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]
/-- **Normalized Choi state of a channel.** The density operator
$(\Lambda\otimes\mathrm{id})(\Phi_d)$ in output–input order, where $\Phi_d$ is the normalized
maximally entangled projector.

Source: Wallman, Granade, Harper and Flammia, New J. Phys. 17 (2015), 113020,
[DOI](https://doi.org/10.1088/1367-2630/17/11/113020), read in
[arXiv:1503.07865v4, Prop. 9, (47), p. 8](https://arxiv.org/pdf/1503.07865v4#page=8). -/
@[expose] public def choiState [NeZero d] (Λ : CPTPMap (Fin d) (Fin d)) : MState (Fin d × Fin d) :=
  (Λ.prod (CPTPMap.id : CPTPMap (Fin d) (Fin d))) (MState.pure (Ket.MES (Fin d)))
private lemma choi_scale [NeZero d] (Λ : CPTPMap (Fin d) (Fin d)) :
    Λ.choi = (d : ℂ) • (choiState Λ).m := by
  change Λ.map.choi_matrix = (d : ℂ) • (Λ.map.kron (LinearMap.id : MatrixMap (Fin d) (Fin d) ℂ))
    (MState.pure (Ket.MES (Fin d))).m
  simpa only [Fintype.card_fin] using MatrixMap.choi_matrix_state_rep Λ.map
private lemma purity_trace {a : Type*} [Fintype a] [DecidableEq a] (ρ : MState a) :
    (ρ.purity : ℝ) = (ρ.m * ρ.m).trace.re := by
  change inner ℝ ρ.M ρ.M = _; rw [HermitianMat.inner_eq_re_trace]; rfl
private lemma choi_energy [NeZero d] (Λ : CPTPMap (Fin d) (Fin d)) :
    sqHS Λ.choi = (d : ℝ) ^ 2 * (choiState Λ).purity := by
  rw [choi_scale, sqHS, conjTranspose_smul, (choiState Λ).Hermitian.eq,
    Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, purity_trace]
  simp [Complex.mul_re, pow_two, mul_assoc]
private lemma uniform_mat [NeZero d] : (MState.uniform : MState (Fin d)).m = (d : ℂ)⁻¹ • 1 := by
  ext i j; change diagonal (fun k : Fin d ↦ ((ProbDistribution.uniform k : ℝ) : ℂ)) i j = _
  by_cases e : i = j <;> simp [ProbDistribution.uniform_def, e]
private lemma col_ent [NeZero d] (Λ : CPTPMap (Fin d) (Fin d)) (a b i j : Fin d) :
    (MatrixMap.toMatrix Λ.map * Q d) (a, b) (i, j) =
      if i = j then (Λ MState.uniform).m a b else 0 := by
  rw [Q, ← MatrixMap.toMatrix_comp, entry]
  change (Λ.map (((d : ℂ)⁻¹ * (Matrix.single i j 1).trace) • 1)) a b = _
  by_cases e : i = j
  · subst j; simp only [Matrix.trace_single_eq_same, mul_one, ite_true]
    change _ = Λ.map (MState.uniform : MState (Fin d)).m a b; rw [uniform_mat]
  · simp [Matrix.trace, e]
private lemma col_energy [NeZero d] (Λ : CPTPMap (Fin d) (Fin d)) :
    sqHS (MatrixMap.toMatrix Λ.map * Q d) = d * ((Λ MState.uniform).purity : ℝ) := by
  have v : sqHS (Λ MState.uniform).m = ((Λ MState.uniform).purity : ℝ) := by
    rw [sqHS, (Λ MState.uniform).Hermitian.eq, purity_trace]
  rw [← v, sum_sq, sum_sq]; simp only [Fintype.sum_prod_type, col_ent]
  simp [apply_ite, Finset.sum_ite_eq, Finset.mul_sum]

/-- **Unitarity from two state purities.** For a completely positive trace-preserving channel
in dimension $d\ge2$,
let $J=(\Lambda\otimes\mathrm{id})(\Phi_d)$ for the normalized maximally entangled projector
$\Phi_d$, and let $\sigma=\Lambda(I/d)$. The traceless-block unitarity satisfies
$(d^2-1)u(\Lambda)=d^2\operatorname{tr}(J^2)-d\operatorname{tr}(\sigma^2)$.

Source: Wallman, Granade, Harper and Flammia, New J. Phys. 17 (2015), 113020,
[DOI](https://doi.org/10.1088/1367-2630/17/11/113020), read in arXiv:1503.07865v4,
[Prop. 1, (19), p. 5](https://arxiv.org/pdf/1503.07865v4#page=5) and
[Prop. 9, (47)–(49), p. 8](https://arxiv.org/pdf/1503.07865v4#page=8).
This is the trace-preserving case of (47); writing its nonunital term through
$\operatorname{tr}(\sigma^2)$ is derived here. -/
public theorem purity_identity [NeZero d] (hd : 2 ≤ d) (Λ : CPTPMap (Fin d) (Fin d)) :
    ((d : ℝ) ^ 2 - 1) * unitarity Λ =
      (d : ℝ) ^ 2 * (choiState Λ).purity - d * (Λ MState.uniform).purity := by
  have h := splitting (MatrixMap.toMatrix Λ.map); rw [reshuffle, choi_energy, col_energy] at h
  have ne : (d : ℝ) ^ 2 - 1 ≠ 0 := by
    have h2 : 2 ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith [sq_nonneg ((d : ℝ) - 2)]
  unfold unitarity; rw [compression]; change _ * (sqHS _ / _) = _; field_simp; linarith

private lemma uniform_purity [NeZero d] :
    ((MState.uniform : MState (Fin d)).purity : ℝ) = (d : ℝ)⁻¹ := by
  rw [purity_trace, uniform_mat, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, trace_smul, trace_smul]
  simp [NeZero.ne d]
private lemma purity_excess [NeZero d] (σ : MState (Fin d)) :
    sqHS (σ.m - (MState.uniform : MState (Fin d)).m) = (σ.purity : ℝ) - (d : ℝ)⁻¹ := by
  rw [sqHS, conjTranspose_sub, σ.Hermitian.eq, (MState.uniform : MState (Fin d)).Hermitian.eq,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Complex.sub_re, Complex.sub_re, Complex.sub_re, ← purity_trace, ← purity_trace, uniform_purity]
  rw [uniform_mat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.trace_smul, σ.tr']; simp
private lemma hs_nonneg {a : Type*} [Fintype a] (X : Matrix a a ℂ) : 0 ≤ sqHS X :=
  (RCLike.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).trace_nonneg).1
private lemma choi_U (U : unitaryGroup (Fin d) ℂ) (a b i j : Fin d) :
    (CPTPMap.ofUnitary U).choi (a, i) (b, j) = U.val a i * star (U.val b j) := by
  change (U.val * (Matrix.single i j 1 : M d) * U.valᴴ) a b = _
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, conjTranspose_apply, Finset.sum_ite_eq]
-- Reshape the pure Choi vector into one Kraus matrix. Its input marginal gives K* K = I.
private lemma pure_choi_unitary [NeZero d] (Λ : CPTPMap (Fin d) (Fin d))
    (hp : (choiState Λ).purity = 1) : Λ.IsUnitary := by
  obtain ⟨v, hv⟩ := (MState.pure_iff_purity_one _).2 hp
  let K : M d := of fun a i ↦ (Real.sqrt d : ℂ) * v (a, i)
  have sc : (Real.sqrt d : ℂ) ^ 2 = (d : ℂ) := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ (d : ℝ) by positivity)
  have e (a b i j) : Λ.choi (a, i) (b, j) = K a i * star (K b j) := by
    rw [choi_scale, hv, Matrix.smul_apply, MState.pure_apply]
    simp only [K, of_apply, smul_eq_mul, RCLike.star_def, map_mul, Complex.conj_ofReal]
    linear_combination -(v (a, i) * (starRingEnd ℂ) (v (b, j))) * sc
  have tp : Λ.choi.traceLeft = 1 := (Λ.map.IsTracePreserving_iff_trace_choi).mp Λ.TP
  have u : Kᴴ * K = 1 := by
    ext i j; have z := congrFun₂ tp j i
    change ∑ a, Λ.choi (a, j) (a, i) = (1 : M d) j i at z
    simp_rw [e] at z; rw [Matrix.mul_apply]
    simpa only [conjTranspose_apply, mul_comm, Matrix.one_apply, eq_comm] using z
  let U : unitaryGroup (Fin d) ℂ := ⟨K, mem_unitaryGroup_iff'.2 u⟩
  refine ⟨U, CPTPMap.choi_ext ?_⟩; ext ⟨a, i⟩ ⟨b, j⟩; rw [choi_U, e]
private lemma unitary_choi_pure [NeZero d] (U : unitaryGroup (Fin d) ℂ) :
    ((choiState (CPTPMap.ofUnitary U)).purity : ℝ) = 1 := by
  let Λ := CPTPMap.ofUnitary U
  let v (p : Fin d × Fin d) := U.val p.1 p.2
  have c : Λ.choi = vecMulVec v (star v) := by ext ⟨a, i⟩ ⟨b, j⟩; exact choi_U U a b i j
  have val : star v ⬝ᵥ v = (d : ℂ) := by
    rw [dotProduct_comm, ← trace_vecMulVec, ← c, Λ.Tr_of_choi_of_CPTP]; simp
  have sq : Λ.choi * Λ.choi = (d : ℂ) • Λ.choi := by
    rw [c, vecMulVec_mul_vecMulVec, val]
    ext i j; simp [vecMulVec_apply]; ring
  have h := congrArg (fun X : T d ↦ X.trace.re) sq
  rw [Matrix.trace_smul, Λ.Tr_of_choi_of_CPTP] at h
  have e := choi_energy Λ; rw [sqHS, Λ.choi_PSD_of_CPTP.1.eq] at e
  change ((choiState Λ).purity : ℝ) = 1; simp [Complex.mul_re] at h
  have p : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  apply (mul_left_cancel₀ (pow_ne_zero 2 p.ne') : _); nlinarith [h, e]
private lemma uniform_fixed [NeZero d] (U : unitaryGroup (Fin d) ℂ) :
    (CPTPMap.ofUnitary U) MState.uniform = (MState.uniform : MState (Fin d)) := by
  apply MState.ext_m; change U.val * MState.uniform.m * U.valᴴ = MState.uniform.m
  rw [uniform_mat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  congr 1; exact mem_unitaryGroup_iff.mp U.2

/-- **Channel unitarity is at most one, with equality exactly for unitary conjugations.** The
channel is completely positive and trace preserving on a single system of dimension $d\ge2$;
it need not be unital. Unitary conjugation means one fixed unitary acting on every input.

Source: Wallman, Granade, Harper and Flammia, *Estimating the Coherence of Noise*,
New J. Phys. 17 (2015), 113020, [DOI](https://doi.org/10.1088/1367-2630/17/11/113020),
read in [arXiv:1503.07865v4, Prop. 7, p. 7](https://arxiv.org/pdf/1503.07865v4#page=7).
This is the CPTP case of their bound and equality characterization. -/
public theorem le_one_and_eq_iff [NeZero d] (hd : 2 ≤ d) (Λ : CPTPMap (Fin d) (Fin d)) :
    unitarity Λ ≤ 1 ∧ (unitarity Λ = 1 ↔ Λ.IsUnitary) := by
  let σ := Λ MState.uniform; let J := choiState Λ
  have id := purity_identity hd Λ; have excess := purity_excess σ
  let A := σ.m - (MState.uniform : MState (Fin d)).m
  have nn := hs_nonneg A; have cj : 0 ≤ 1 - (J.purity : ℝ) := sub_nonneg.mpr J.purity.2.2
  have p : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have den : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by
    have h2 : 2 ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith [sq_nonneg ((d : ℝ) - 2)]
  have deficit : ((d : ℝ) ^ 2 - 1) * (1 - unitarity Λ) =
      (d : ℝ) ^ 2 * (1 - (J.purity : ℝ)) + (d : ℝ) * sqHS A := by
    change sqHS A = _ at excess; rw [excess]; dsimp only [J, σ]
    have inv : (d : ℝ) * (d : ℝ)⁻¹ = 1 := mul_inv_cancel₀ p.ne'
    linear_combination - id + inv
  have a := mul_nonneg (sq_nonneg (d : ℝ)) cj; have b := mul_nonneg p.le nn
  constructor
  · exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left den).mp (deficit.symm ▸ add_nonneg a b))
  · constructor
    · intro h; rw [h, sub_self, mul_zero] at deficit; apply pure_choi_unitary
      apply Subtype.ext; change (J.purity : ℝ) = 1
      have eq : (d : ℝ) ^ 2 * (1 - (J.purity : ℝ)) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (pow_ne_zero 2 p.ne')) |>.symm
    · rintro ⟨U, rfl⟩; have h := purity_identity hd (CPTPMap.ofUnitary U)
      rw [unitary_choi_pure, uniform_fixed, uniform_purity, mul_one, mul_inv_cancel₀ p.ne'] at h
      apply (mul_left_cancel₀ den.ne'); simpa using h

end PhyslibExt.QuantumInfo.ChannelUnitarity
