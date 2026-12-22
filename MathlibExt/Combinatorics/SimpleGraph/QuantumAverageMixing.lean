/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Average mixing for the continuous-time adjacency walk

Frequencies with the same eigenvalue must be grouped before taking the entrywise square.
The diagonal compression of the projection onto commuting matrices gives the time average.
A rational polynomial in the commutator computes the projection without approximating
eigenvalues. For small graphs, a rational trial matrix can certify one column directly.
-/
namespace SimpleGraph.QuantumMixing
open Matrix Finset Unitary
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℝ} (hA : A.IsHermitian)
private noncomputable abbrev Q := (hA.eigenvectorUnitary : Matrix V V ℝ)
private noncomputable abbrev θ := hA.eigenvalues
private lemma orth₁ : (Q hA)ᵀ * Q hA = 1 := by
  simpa only [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    using Unitary.coe_star_mul_self hA.eigenvectorUnitary
private lemma orth₂ : Q hA * (Q hA)ᵀ = 1 := by
  simpa only [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose,
    Unitary.coe_star, Q]
    using Unitary.coe_mul_star_self hA.eigenvectorUnitary
private lemma spec : A = Q hA * diagonal (θ hA) * (Q hA)ᵀ := by
  simpa [conjStarAlgAut_apply, star_eq_conjTranspose] using hA.spectral_theorem

private def conjugate (S X : Matrix V V ℝ) := S * X * Sᵀ
private lemma cp_mul (S X Y : Matrix V V ℝ) (h : Sᵀ * S = 1) :
    conjugate S X * conjugate S Y = conjugate S (X * Y) := by
  unfold conjugate; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Sᵀ S, h, one_mul]
private lemma cp_inv (S X : Matrix V V ℝ) (h : S * Sᵀ = 1) : conjugate S (conjugate Sᵀ X) = X := by
  unfold conjugate; rw [transpose_transpose]; simp only [← Matrix.mul_assoc]
  rw [h, one_mul, Matrix.mul_assoc X, h, mul_one]
private noncomputable def mask (d : V → ℝ) (X : Matrix V V ℝ) : Matrix V V ℝ :=
  .of fun i j => if d i = d j then X i j else 0
private lemma mask_comm (d : V → ℝ) (X : Matrix V V ℝ) :
    diagonal d * mask d X = mask d X * diagonal d := by
  ext i j; rw [diagonal_mul, mul_diagonal]; by_cases eq : d i = d j <;> simp [mask, eq, mul_comm]
private lemma mask_fixed (d : V → ℝ) (X : Matrix V V ℝ)
    (h : diagonal d * X = X * diagonal d) : mask d X = X := by
  ext i j; by_cases eq : d i = d j
  · simp [mask, eq]
  · have entry := congrFun (congrFun h i) j; rw [diagonal_mul, mul_diagonal] at entry
    have z : (d i - d j) * X i j = 0 := by linarith
    simp [mask, eq, (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr eq)]

/-- **Projection onto the commutant.** In an orthonormal eigenbasis of the real symmetric
matrix $A$, keep exactly the entries indexed by equal eigenvalues. Conjugate back to
the vertex basis. This retains entire repeated-eigenvalue blocks, not just their diagonals.

Source: Coutinho, Godsil, Guo and Zhan, [*A new perspective on the average mixing matrix*, §2, Lemma 2 and Corollary 3, p. 4](https://pure.uva.nl/ws/files/198207835/A_new_perspective_on_the_average_mixing_matrix.pdf#page=5). -/
public noncomputable def dephase (X : Matrix V V ℝ) : Matrix V V ℝ :=
  let S : Matrix V V ℝ := hA.eigenvectorUnitary
  S * (Matrix.of (fun i j => if hA.eigenvalues i = hA.eigenvalues j then
    (Sᵀ * X * S) i j else 0)) * Sᵀ

private lemma dep (X : Matrix V V ℝ) :
    dephase hA X = conjugate (Q hA) (mask (θ hA) (conjugate (Q hA)ᵀ X)) := by
  simp [dephase, conjugate, mask]
private abbrev frob (X Y : Matrix V V ℝ) := (Xᵀ * Y).trace
omit [DecidableEq V] in
private lemma frob_sum (X Y : Matrix V V ℝ) : frob X Y = ∑ i, ∑ j, X i j * Y i j := by
  simp only [frob, Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply]; rw [sum_comm]
omit [DecidableEq V] in
private lemma adj_cp (S X Y : Matrix V V ℝ) : frob (conjugate S X) Y = frob X (conjugate Sᵀ Y) := by
  unfold conjugate frob; simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm S]; simp only [Matrix.mul_assoc]
omit [DecidableEq V] in
private lemma adj_mask (d : V → ℝ) (X Y : Matrix V V ℝ) :
    frob (mask d X) Y = frob X (mask d Y) := by
  rw [frob_sum, frob_sum]; apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  simp [mask, ite_mul, mul_ite]

/-- **Orthogonal projection characterization of dephasing.** Every output commutes with
$A$, every matrix commuting with $A$ is fixed, and the operation is self-adjoint for
the trace inner product. In particular applying it twice has no further effect.

Source: Coutinho et al., [§2, Lemma 2 and Corollary 3, p. 4](https://pure.uva.nl/ws/files/198207835/A_new_perspective_on_the_average_mixing_matrix.pdf#page=5). -/
public theorem commutant_projection (X Y : Matrix V V ℝ) :
    A * dephase hA X = dephase hA X * A ∧ (dephase hA X = X ↔ A * X = X * A) ∧
    ((dephase hA X)ᵀ * Y).trace = (Xᵀ * dephase hA Y).trace := by
  let S := Q hA; let d := θ hA; have eq : A = conjugate S (diagonal d) := spec hA
  have comm : A * dephase hA X = dephase hA X * A := by
    rw [dep]
    change A * conjugate S (mask d (conjugate Sᵀ X)) =
      conjugate S (mask d (conjugate Sᵀ X)) * A
    rw [eq, cp_mul _ _ _ (orth₁ hA), cp_mul _ _ _ (orth₁ hA), mask_comm]
  refine ⟨comm, ⟨fun h => h ▸ comm, ?_⟩, ?_⟩
  · intro h; let B := conjugate Sᵀ X
    have rev : X = conjugate S B := (cp_inv S X (orth₂ hA)).symm
    have h' : diagonal d * B = B * diagonal d := by
      rw [eq, rev, cp_mul _ _ _ (orth₁ hA), cp_mul _ _ _ (orth₁ hA)] at h
      have h'' := congrArg (conjugate Sᵀ) h
      have inv (M : Matrix V V ℝ) : conjugate Sᵀ (conjugate S M) = M := by
        have hh := cp_inv Sᵀ M (by simpa [S] using orth₁ hA)
        simpa only [transpose_transpose] using hh
      change conjugate Sᵀ (conjugate S (diagonal d * B)) =
        conjugate Sᵀ (conjugate S (B * diagonal d)) at h''
      simpa only [inv] using h''
    rw [dep, mask_fixed _ _ h']; exact rev.symm
  · change frob (dephase hA X) Y = frob X (dephase hA Y)
    rw [dep, adj_cp, adj_mask, adj_cp, transpose_transpose, ← dep]

private def delta (v : V) : Matrix V V ℝ := diagonal (Pi.single v 1)
/-- **Average mixing matrix of an adjacency walk.** The $(u,v)$ entry is the $u$-th
diagonal entry after projecting the pure state at $v$ onto matrices commuting with the
adjacency matrix. The average mixing matrix is this diagonal compression, not the full
projection on matrix space.

Source: Coutinho et al., [§3, Theorem 5 and §4, Lemma 8, pp. 5–6](https://pure.uva.nl/ws/files/198207835/A_new_perspective_on_the_average_mixing_matrix.pdf#page=6). -/
public noncomputable def average (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun u v => dephase (G.isHermitian_adjMatrix ℝ) (diagonal (Pi.single v 1)) u u

private lemma frob_delta (x : V) (Y : Matrix V V ℝ) : frob (delta x) Y = Y x x := by
  simp [frob, delta, Matrix.trace, Matrix.diag, diagonal_mul, Pi.single_apply, ite_mul]
/-- **Gram representation of average mixing.** Each entry is the trace inner product of
the two dephased vertex states. In particular no sign or phase choice for eigenvectors
is required to compare vertices.

Source: Coutinho et al., [§3, Theorem 5, p. 5](https://pure.uva.nl/ws/files/198207835/A_new_perspective_on_the_average_mixing_matrix.pdf#page=6). -/
public theorem average_gram (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    average G i j = ((dephase (G.isHermitian_adjMatrix ℝ) (diagonal (Pi.single i 1)))ᵀ *
      dephase (G.isHermitian_adjMatrix ℝ) (diagonal (Pi.single j 1))).trace := by
  let h := G.isHermitian_adjMatrix ℝ
  let D := dephase h (delta j)
  have fixed := ((commutant_projection h D D).2.1).mpr
    (commutant_projection h (delta j) D).1
  have h' := (commutant_projection h (delta i) D).2.2
  rw [fixed] at h'; exact (frob_delta i D).symm.trans h'.symm

section Exact
open Polynomial
/-- **Commutator of a rational Hamiltonian.** The linear map on vertex-indexed matrices
sending $X$ to $BX-XB$. Its kernel is the commutant, including for repeated eigenvalues.

Source: Coutinho et al., [§2, pp. 3–4](https://pure.uva.nl/ws/files/198207835/A_new_perspective_on_the_average_mixing_matrix.pdf#page=4), for the commutant of the adjacency matrix. -/
@[expose] public def ad (B : Matrix V V ℚ) : Module.End ℚ (Matrix V V ℚ) :=
  LinearMap.mulLeft ℚ B - LinearMap.mulRight ℚ B

private noncomputable abbrev liftM (B : Matrix V V ℚ) := (Rat.castHom ℝ).mapMatrix B
private noncomputable def coord (S : Matrix V V ℝ) (X : Matrix V V ℚ) := Sᵀ * liftM X * S
private lemma coord_add (S : Matrix V V ℝ) (X Y : Matrix V V ℚ) :
    coord S (X + Y) = coord S X + coord S Y := by
  simp only [coord, liftM, map_add, Matrix.mul_add, Matrix.add_mul]
private lemma coord_smul (S : Matrix V V ℝ) (r : ℚ) (X : Matrix V V ℚ) :
    coord S (r • X) = (r : ℝ) • coord S X := by
  have lift : liftM (r • X) = (r : ℝ) • liftM X := by ext i j; simp [liftM, RingHom.mapMatrix_apply]
  simp only [coord, lift, Matrix.mul_smul, Matrix.smul_mul]
private lemma coord_ad (B X : Matrix V V ℚ) (S : Matrix V V ℝ) (d : V → ℝ) (o : Sᵀ * S = 1)
    (eq : liftM B = S * diagonal d * Sᵀ) (i j : V) :
    coord S (ad B X) i j = (d i - d j) * coord S X i j := by
  have h₁ : Sᵀ * liftM B = diagonal d * Sᵀ := by
    rw [eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, o, one_mul]
  have h₂ : liftM B * S = S * diagonal d := by rw [eq, Matrix.mul_assoc _ Sᵀ, o, mul_one]
  have action : coord S (ad B X) = diagonal d * coord S X - coord S X * diagonal d := by
    change Sᵀ * liftM (B * X - X * B) * S = _
    simp only [liftM, map_sub, map_mul, Matrix.mul_sub, Matrix.sub_mul]
    change Sᵀ * (liftM B * liftM X) * S - Sᵀ * (liftM X * liftM B) * S = _
    rw [← Matrix.mul_assoc Sᵀ (liftM B), h₁]; simp only [coord, Matrix.mul_assoc, h₂]
  rw [action, Matrix.sub_apply, diagonal_mul, mul_diagonal]; ring

-- In eigen-coordinates the commutator acts by the eigenvalue difference on each entry.
private lemma polynomial_action (B X : Matrix V V ℚ) (S : Matrix V V ℝ) (d : V → ℝ) (o : Sᵀ * S = 1)
    (eq : liftM B = S * diagonal d * Sᵀ) (p : ℚ[X]) (i j : V) :
    coord S ((aeval (ad B) p) X) i j = p.eval₂ (Rat.castHom ℝ) (d i - d j) * coord S X i j := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, LinearMap.add_apply, coord_add, Matrix.add_apply, eval₂_add,
      add_mul, hf, hg]
  | monomial k r =>
    have pow (k : ℕ) : coord S (((ad B) ^ k) X) i j = (d i - d j) ^ k * coord S X i j := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_apply_eq_comp, coord_ad B _ S d o eq, ih, pow_succ']; ring
    rw [← C_mul_X_pow_eq_monomial, aeval_mul, aeval_C, map_pow, aeval_X, mul_apply_eq_comp,
      Algebra.algebraMap_eq_smul_one]
    simp [coord_smul, pow, eval₂_pow, mul_assoc]

/-- **Zero-eigenspace filter polynomial.** Remove the full power of $X$ dividing the
characteristic polynomial of the commutator on rational matrices. The remaining
factor has nonzero constant term; its normalization is used in the exact projection.

Source: Coutinho et al., [§2, Corollary 3, p. 4](https://pure.uva.nl/ws/files/198207835/A_new_perspective_on_the_average_mixing_matrix.pdf#page=5), for the commutant projection; this polynomial realizes it over the rationals. -/
public noncomputable def residual (B : Matrix V V ℚ) :=
  let p := (ad B).charpoly; p /ₘ (Polynomial.X - Polynomial.C 0) ^ p.rootMultiplicity 0

/-- **Rational polynomial certificate for an average state.** Apply a polynomial in the
commutator $X\mapsto BX-XB$ to the initial rational matrix, normalizing by its constant
term. For real symmetric $B$, if $p(0)\ne 0$ and $p$ vanishes at every nonzero eigenvalue
difference of $B$, the result is the orthogonal projection onto its commutant after real
base change. No eigenvectors are needed to evaluate the expression.

Source: Coutinho et al., [§2, Corollary 3, p. 4](https://pure.uva.nl/ws/files/198207835/A_new_perspective_on_the_average_mixing_matrix.pdf#page=5),
for the projection being computed. The commutator-polynomial calculation is derived here. -/
public noncomputable def filterState (B X : Matrix V V ℚ) (p : ℚ[X]) : Matrix V V ℚ :=
  (p.eval 0)⁻¹ • (aeval (ad B) p) X

/-- **Exact rational computation of dephasing.** For rational symmetric $B$, delete the
entire zero-root factor from the characteristic polynomial of its commutator. Applying
the remaining polynomial and normalizing at zero computes the orthogonal projection of
any rational matrix onto the commutant, exactly. No simple-spectrum assumption is made.

Source: Coutinho, Godsil, Guo and Zhan, [§2, Lemma 2 and Corollary 3, p.
4](https://pure.uva.nl/ws/files/198207835/A_new_perspective_on_the_average_mixing_matrix.pdf#page=5),
identify the orthogonal projection; their [§4, Lemma 8, p.
6](https://pure.uva.nl/ws/files/198207835/A_new_perspective_on_the_average_mixing_matrix.pdf#page=7)
identifies its diagonal compression. The rational commutator-polynomial construction and the
residual certificate are the realizations proved here, not a new rationality theorem. -/
public theorem rational_dephase (B X : Matrix V V ℚ)
    (h : ((Rat.castHom ℝ).mapMatrix B).IsHermitian) :
    let p := residual B
    p.eval 0 ≠ 0 ∧ (Rat.castHom ℝ).mapMatrix (filterState B X p) =
      dephase h ((Rat.castHom ℝ).mapMatrix X) := by
  classical
  intro p; let S := Q h; let d := θ h; let q := (ad B).charpoly
  have h₀ : p.eval 0 ≠ 0 :=
    Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero 0 (ad B).charpoly_monic.ne_zero
  have o : Sᵀ * S = 1 := orth₁ h
  have eq : liftM B = S * diagonal d * Sᵀ := spec h
  have action (f : ℚ[X]) := polynomial_action B X S d o eq f
  have ch := LinearMap.aeval_self_charpoly (ad B)
  have zero (i j) : q.eval₂ (Rat.castHom ℝ) (d i - d j) * coord S X i j = 0 := by
    rw [← action]; change coord S ((aeval (ad B) (ad B).charpoly) X) i j = 0
    rw [ch]; simp [coord]
  -- Cayley–Hamilton kills the nonzero frequencies, even if the eigenvalues are irrational.
  have main : coord S (filterState B X p) = mask d (coord S X) := by
    ext i j; change coord S ((p.eval 0)⁻¹ • (aeval (ad B) p) X) i j = _
    rw [coord_smul, Matrix.smul_apply, smul_eq_mul, action]
    by_cases same : d i = d j
    · simp [mask, same, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, h₀]
    · have neq := sub_ne_zero.mpr same; have z := zero i j
      have fact : (Polynomial.X - Polynomial.C 0) ^ q.rootMultiplicity 0 * p = q :=
        q.pow_mul_divByMonic_rootMultiplicity_eq 0
      rw [← fact, eval₂_mul, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C, map_zero, sub_zero,
        mul_assoc] at z
      have vanish := (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ neq)
      simp [mask, same, vanish]
  refine ⟨h₀, ?_⟩; rw [dep]; change liftM _ = conjugate S (mask d (conjugate Sᵀ (liftM X)))
  have exactMask : mask d (conjugate Sᵀ (liftM X)) = coord S (filterState B X p) := by
    simpa [conjugate, coord] using main.symm
  rw [exactMask]
  simpa [conjugate, coord] using (cp_inv S (liftM (filterState B X p)) (orth₂ h)).symm

end Exact

/-- **Continuous-time adjacency propagator.** At real time $t$, this is the complex
matrix exponential $\exp(itA)$ for the ordinary unweighted adjacency matrix. A transition
probability is the squared modulus of the corresponding entry.

Source: Godsil, [*Average Mixing of Continuous Quantum Walks*, arXiv v3, §1, Lemma 1.1, pp.
2–3](https://arxiv.org/pdf/1103.2578v3#page=2), for the propagator, time averaging and the
Schur-square sum over distinct eigenvalues. -/
public noncomputable def transfer (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) : Matrix V V ℂ :=
  NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ)

private noncomputable def phase (d t : ℝ) := Complex.exp ((d : ℂ) * Complex.I * t)
private lemma phase_norm (d t : ℝ) : ‖phase d t‖ = 1 := by simp [phase, Complex.norm_exp]
private lemma phase_pair (r s t : ℝ) :
    phase r t * (starRingEnd ℂ) (phase s t) = phase (r - s) t := by
  simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_add, Complex.ofReal_sub]; congr 1; ring

private noncomputable abbrev gh (G : SimpleGraph V) [DecidableRel G.Adj] :=
  G.isHermitian_adjMatrix ℝ
private noncomputable abbrev component (S : Matrix V V ℝ) (i j a : V) := S i a * S j a
private lemma transfer_entry (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) (i j : V) :
    transfer G t i j = ∑ a, (component (Q (gh G)) i j a : ℂ) * phase (θ (gh G) a) t := by
  let S := Q (gh G); let d := θ (gh G); let h := Complex.ofRealHom
  let C := h.mapMatrix S
  have ct : h.mapMatrix Sᵀ = Cᵀ := rfl
  have inv : C * Cᵀ = 1 := by rw [← ct, ← map_mul, orth₂, map_one]
  have coeA : h.mapMatrix (G.adjMatrix ℝ) = G.adjMatrix ℂ := by
    ext u v; by_cases edge : G.Adj u v <;>
      simp [h, adjMatrix_apply, edge, RingHom.mapMatrix_apply]
  have specA : G.adjMatrix ℂ = C * diagonal (fun a => (d a : ℂ)) * C⁻¹ := by
    rw [← coeA, spec (gh G), map_mul, map_mul, Matrix.inv_eq_right_inv inv, ← ct]; congr 2
    ext u v; by_cases eq : u = v <;> simp [RingHom.mapMatrix_apply, h, d, eq]
  have right : Cᵀ * C = 1 := by rw [← ct, ← map_mul, orth₁, map_one]
  have unit : IsUnit C := ⟨⟨C, Cᵀ, inv, right⟩, rfl⟩
  have matrix : transfer G t = C * diagonal (fun a => phase (d a) t) * Cᵀ := by
    rw [transfer, specA, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul,
      Matrix.exp_conj _ _ unit, Matrix.exp_diagonal, Matrix.inv_eq_right_inv inv]
    congr 2; apply congrArg diagonal; funext a; rw [Pi.coe_exp]
    change NormedSpace.exp (((t : ℂ) * Complex.I) * (d a : ℂ)) = _
    rw [← Complex.exp_eq_exp_ℂ]; unfold phase; congr 1; ring
  rw [matrix, Matrix.mul_apply]; apply sum_congr rfl; intro a _; rw [mul_diagonal, transpose_apply]
  change ((S i a : ℂ) * _) * (S j a : ℂ) = ((S i a * S j a : ℝ) : ℂ) * _
  push_cast; ring

private lemma delta_coord (S : Matrix V V ℝ) (v a b : V) :
    (Sᵀ * delta v * S) a b = S v a * S v b := by
  rw [Matrix.mul_apply]; simp [delta, mul_diagonal, Pi.single_apply, mul_ite, ite_mul]
private lemma avg_entries (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    average G i j = ∑ a, ∑ b, if θ (gh G) a = θ (gh G) b then
      component (Q (gh G)) i j a * component (Q (gh G)) i j b else 0 := by
  let S := Q (gh G); let d := θ (gh G)
  change (dephase (gh G) (delta j)) i i = _; rw [dep]; unfold conjugate
  rw [transpose_transpose]
  let B := Sᵀ * delta j * S
  change (S * mask d B * Sᵀ) i i = _
  rw [Matrix.mul_apply]; have entry (b : V) : (S * mask d B) i b = ∑ a, S i a * mask d B a b := rfl
  simp_rw [entry, sum_mul]; rw [sum_comm]
  apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
  change S i a * (if d a = d b then (Sᵀ * delta j * S) a b else 0) * S i b =
    if d a = d b then component S i j a * component S i j b else 0
  rw [delta_coord]; split_ifs <;> simp [component]; ring

open Filter MeasureTheory Topology
private lemma mean_phase (r : ℝ) : Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, phase r t)
    atTop (𝓝 (if r = 0 then 1 else 0)) := by
  split_ifs with eq
  · subst r; apply tendsto_const_nhds.congr'; filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp [phase, intervalIntegral.integral_const, Complex.real_smul, ne_of_gt hT]
  · let c : ℂ := r * Complex.I
    have ne : c ≠ 0 := mul_ne_zero (by exact_mod_cast eq) Complex.I_ne_zero
    apply squeeze_zero_norm' (a := fun T : ℝ => (2 / ‖c‖) / T)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      change ‖(T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, Complex.exp (c * t)‖ ≤ _
      rw [integral_exp_mul_complex ne]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT, norm_div]
      have bd : ‖Complex.exp (c * T) - 1‖ ≤ 2 :=
        (norm_sub_le ..).trans (by
          rw [show ‖Complex.exp (c * T)‖ = 1 from phase_norm r T, norm_one]; norm_num)
      calc _ ≤ T⁻¹ * (2 / ‖c‖) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right bd (norm_nonneg _))
                (inv_nonneg.mpr hT.le)
           _ = _ := by ring
    · exact tendsto_const_nhds.div_atTop tendsto_id

private lemma probabilities (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) (t : ℝ) :
    (Complex.normSq (transfer G t i j) : ℂ) = ∑ a, ∑ b,
      ((component (Q (gh G)) i j a * component (Q (gh G)) i j b : ℝ) : ℂ) *
        phase (θ (gh G) a - θ (gh G) b) t := by
  rw [← Complex.mul_conj, transfer_entry, map_sum]
  simp only [sum_mul, mul_sum, map_mul, Complex.conj_ofReal]; rw [sum_comm]
  apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
  rw [← phase_pair]; push_cast; ring

/-- **Long-time average of the quantum transition probabilities.** The entrywise time
average of $|\exp(itA)_{uv}|^2$ over $[0,T]$ converges as $T\to\infty$ to the average
mixing matrix, whether or not the instantaneous probabilities converge. Equal spectral
frequencies survive; unequal frequencies have zero time average.

Source: Godsil, [*Average Mixing of Continuous Quantum Walks*, arXiv v3, §1, Lemma 1.1, pp.
2–3](https://arxiv.org/pdf/1103.2578v3#page=2), for the propagator, time averaging and the
Schur-square sum over distinct eigenvalues. Coutinho et al., [§1, (1), p.
2](https://pure.uva.nl/ws/files/198207835/A_new_perspective_on_the_average_mixing_matrix.pdf#page=3),
use the same time average. -/
public theorem time_average (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, Complex.normSq (transfer G t i j))
      atTop (𝓝 (average G i j)) := by
  let S := Q (gh G); let d := θ (gh G)
  let c (a b : V) : ℂ := (component S i j a * component S i j b : ℝ)
  have h (a b : V) := (mean_phase (d a - d b)).const_mul (c a b)
  have lim := tendsto_finsetSum univ (fun a _ => tendsto_finsetSum univ (fun b _ => h a b))
  have calcMean (T : ℝ) : ((T⁻¹ * ∫ t in (0 : ℝ)..T, Complex.normSq (transfer G t i j) : ℝ) : ℂ) =
      ∑ a, ∑ b, c a b * ((T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, phase (d a - d b) t) := by
    push_cast; rw [← intervalIntegral.integral_ofReal]; simp_rw [probabilities G i j]
    have cont (a b) : Continuous (fun t : ℝ => c a b * phase (d a - d b) t) := by
      unfold phase; fun_prop
    change _ * (∫ t in (0 : ℝ)..T, ∑ a, ∑ b, c a b * phase (d a - d b) t) = _
    rw [intervalIntegral.integral_finsetSum (fun a _ =>
      (continuous_finsetSum _ (fun b _ => cont a b)).intervalIntegrable ..)]
    simp_rw [intervalIntegral.integral_finsetSum (fun b _ => (cont _ b).intervalIntegrable ..),
      intervalIntegral.integral_const_mul, mul_sum]
    apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; ring
  have value : (∑ a, ∑ b, c a b * (if d a - d b = 0 then 1 else 0)) = (average G i j : ℂ) := by
    rw [avg_entries]; push_cast; apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
    change _ = ((if d a = d b then component S i j a * component S i j b else 0 : ℝ) : ℂ)
    by_cases eq : d a = d b <;> simp [eq, c, sub_eq_zero]
  rw [value] at lim
  exact_mod_cast (Complex.continuous_re.continuousAt.tendsto.comp
    (lim.congr (fun T => (calcMean T).symm)))

omit [DecidableEq V] in
private lemma cp_sum {ι : Type*} [Fintype ι] (S : Matrix V V ℝ) (Z : ι → Matrix V V ℝ) :
    conjugate S (∑ a, Z a) = ∑ a, conjugate S (Z a) := by
  simp [conjugate, Matrix.mul_sum, Matrix.sum_mul]
omit [Fintype V] [DecidableEq V] in
private lemma mask_sum {ι : Type*} [Fintype ι] (d : V → ℝ) (Z : ι → Matrix V V ℝ) :
    mask d (∑ a, Z a) = ∑ a, mask d (Z a) := by
  ext i j; by_cases eq : d i = d j <;> simp [mask, eq, Matrix.sum_apply]
private lemma dep_sum {ι : Type*} [Fintype ι] (Z : ι → Matrix V V ℝ) :
    dephase hA (∑ a, Z a) = ∑ a, dephase hA (Z a) := by simp only [dep, cp_sum, mask_sum]

private noncomputable def states (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V (V × V) ℝ :=
  .of fun i p => dephase (gh G) (delta i) p.1 p.2

private lemma gram_factor (G : SimpleGraph V) [DecidableRel G.Adj] :
    average G = states G * (states G)ᵀ := by
  ext i j; rw [average_gram, Matrix.mul_apply, Fintype.sum_prod_type]
  exact frob_sum (dephase (gh G) (delta i)) (dephase (gh G) (delta j))

/-- **Rank of the average mixing matrix.** Its real rank is the dimension of the space
spanned by the dephased vertex states, viewed as functions of two vertex indices. Thus
linear dependence among those states is visible in an ordinary vertex-by-vertex matrix.

Source: Coutinho et al., [§3, Corollary 6, p. 6](https://pure.uva.nl/ws/files/198207835/A_new_perspective_on_the_average_mixing_matrix.pdf#page=7). -/
public theorem average_rank (G : SimpleGraph V) [DecidableRel G.Adj] :
    (average G).rank = Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i (p : V × V) =>
      dephase (G.isHermitian_adjMatrix ℝ) (diagonal (Pi.single i 1)) p.1 p.2))) := by
  rw [gram_factor, Matrix.rank_self_mul_transpose, Matrix.rank_eq_finrank_span_row]; rfl

/-- **Stochasticity and positive semidefiniteness of average mixing.** On any finite
graph, the matrix is symmetric, positive semidefinite, and doubly stochastic. Positive
semidefiniteness is distinct from entrywise nonnegativity: the former comes from a Gram
representation and the latter from time-averaging nonnegative probabilities.

Source: Godsil, [§1, Lemma 1.1, and §2, pp. 2–3](https://arxiv.org/pdf/1103.2578v3#page=3), for
the spectral formula, symmetry, positive semidefiniteness and double stochasticity. See also
Coutinho et al., [§3, Theorem 5, p.
5](https://pure.uva.nl/ws/files/198207835/A_new_perspective_on_the_average_mixing_matrix.pdf#page=6),
for the Gram representation. -/
public theorem average_properties (G : SimpleGraph V) [DecidableRel G.Adj] :
    (average G).IsSymm ∧ (average G).PosSemidef ∧ average G ∈ doublyStochastic ℝ V := by
  let h := gh G
  let W := states G; have gram := gram_factor G
  have sym : (average G).IsSymm := by rw [gram]; exact Matrix.isSymm_mul_transpose_self _
  refine ⟨sym, ?_, ?_⟩
  · rw [gram]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose W
  have total : ∑ j, delta j = (1 : Matrix V V ℝ) := by
    ext i k; by_cases eq : i = k <;>
      simp [delta, Matrix.sum_apply, Pi.single_apply, Matrix.one_apply, eq]
  have row (i : V) : ∑ j, average G i j = 1 := by
    have fix : dephase h 1 = 1 := ((commutant_projection h 1 1).2.1).mpr (by simp)
    have eq := congrFun (congrFun (dep_sum h (fun j => delta j)) i) i
    rw [total, fix, Matrix.one_apply_eq, Matrix.sum_apply] at eq; exact eq.symm
  have nonneg (i j) : 0 ≤ average G i j := by
    apply ge_of_tendsto (time_average G i j); filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact mul_nonneg (inv_nonneg.mpr hT.le)
      (intervalIntegral.integral_nonneg hT.le fun t _ => Complex.normSq_nonneg _)
  apply mem_doublyStochastic_iff_sum.mpr; refine ⟨nonneg, row, fun j => ?_⟩
  simpa only [show ∀ i, average G i j = average G j i from fun i => sym.apply _ _] using row j

private lemma adj_lift (G : SimpleGraph V) [DecidableRel G.Adj] :
    liftM (G.adjMatrix ℚ) = G.adjMatrix ℝ := by
  ext i j; by_cases eq : G.Adj i j <;> simp [liftM, RingHom.mapMatrix_apply, adjMatrix_apply, eq]
private lemma lift_delta (v : V) : liftM (diagonal (Pi.single v (1 : ℚ))) = delta v := by
  ext i j; by_cases eq : i = j <;> by_cases e : i = v <;>
    simp [liftM, delta, RingHom.mapMatrix_apply, diagonal_apply, Pi.single_apply, eq, e] <;>
    split_ifs <;> norm_num

/-- **Rational average mixing matrix.** Evaluate the commutator's zero-root filter on
each diagonal vertex state of the rational adjacency matrix and read its diagonal.
The resulting rational entry is exact, even when individual eigenvalues are irrational.

Source: Godsil, [§2, Lemma 2.3, p. 4](https://arxiv.org/pdf/1103.2578v3#page=4), proves
rationality by Galois invariance. Coutinho, Godsil, Guo and Zhan, [§2, Lemma 2 and Corollary 3,
p.
4](https://pure.uva.nl/ws/files/198207835/A_new_perspective_on_the_average_mixing_matrix.pdf#page=5),
identify the orthogonal projection; their [§4, Lemma 8, p.
6](https://pure.uva.nl/ws/files/198207835/A_new_perspective_on_the_average_mixing_matrix.pdf#page=7)
identifies its diagonal compression. The rational commutator-polynomial construction and the
residual certificate are the realizations proved here, not a new rationality theorem. -/
public noncomputable def rationalAverage (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  let B := G.adjMatrix ℚ
  .of fun i j => filterState B (diagonal (Pi.single j 1)) (residual B) i i

/-- **Rationality for the actual time average.** Casting the rational average mixing
matrix to the reals gives the same matrix as orthogonal projection and time averaging.

Source: Godsil, [§2, Lemma 2.3, p. 4](https://arxiv.org/pdf/1103.2578v3#page=4), proves
rationality by Galois invariance. Coutinho, Godsil, Guo and Zhan, [§2, Lemma 2 and Corollary 3,
p.
4](https://pure.uva.nl/ws/files/198207835/A_new_perspective_on_the_average_mixing_matrix.pdf#page=5),
identify the orthogonal projection; their [§4, Lemma 8, p.
6](https://pure.uva.nl/ws/files/198207835/A_new_perspective_on_the_average_mixing_matrix.pdf#page=7)
identifies its diagonal compression. The rational commutator-polynomial construction and the
residual certificate are the realizations proved here, not a new rationality theorem. -/
public theorem rationalAverage_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Rat.castHom ℝ).mapMatrix (rationalAverage G) = average G := by
  have eq := adj_lift G; let B := G.adjMatrix ℚ
  have herm : (liftM B).IsHermitian := eq.symm ▸ gh G
  ext i j; have cert := (rational_dephase B (diagonal (Pi.single j 1)) herm).2
  have e := congrFun (congrFun cert i) i
  change _ = dephase (gh G) (delta j) i i
  have hD : (Rat.castHom ℝ).mapMatrix (diagonal (Pi.single j (1 : ℚ))) = delta j := lift_delta j
  rw [hD] at e
  have same : dephase herm (delta j) = dephase (gh G) (delta j) := by congr 1
  exact e.trans (congrFun (congrFun same i) i)

/-- **Exact residual certificate for a dephased matrix.** Suppose rational matrices
satisfy $X=M+BY-YB$, where $B$ is real-symmetric after casting. If $M$ commutes with
$B$, its real lift is the average state of $X$. This checks concrete examples using only
matrix multiplication, without computing eigenvectors or characteristic polynomials.

Source: Coutinho et al., [§2, Corollary 3, p. 4](https://pure.uva.nl/ws/files/198207835/A_new_perspective_on_the_average_mixing_matrix.pdf#page=5), by orthogonality of the commutator range to the commutant. -/
public theorem state_certificate (B X M Y : Matrix V V ℚ)
    (h : ((Rat.castHom ℝ).mapMatrix B).IsHermitian)
    (comm : B * M = M * B) (split : X = M + (B * Y - Y * B)) :
    dephase h ((Rat.castHom ℝ).mapMatrix X) = (Rat.castHom ℝ).mapMatrix M := by
  let S := Q h; let d := θ h; have o : Sᵀ * S = 1 := orth₁ h
  have eq : liftM B = S * diagonal d * Sᵀ := spec h
  have commute : ad B M = 0 := sub_eq_zero.mpr comm
  have kill (i j) : (d i - d j) * coord S M i j = 0 := by
    rw [← coord_ad B M S d o eq, commute]; simp [coord]
  have trunc : mask d (coord S X) = coord S M := by
    change X = M + ad B Y at split
    rw [split, coord_add]; ext i j
    rw [mask, Matrix.of_apply, Matrix.add_apply, coord_ad B Y S d o eq]
    by_cases same : d i = d j
    · simp [same]
    · simp [same, (mul_eq_zero.mp (kill i j)).resolve_left (sub_ne_zero.mpr same)]
  rw [dep]
  have coord_eq (N : Matrix V V ℚ) : conjugate Sᵀ (liftM N) = coord S N := by
    simp [conjugate, coord]
  change conjugate S (mask d (conjugate Sᵀ (liftM X))) = _
  rw [coord_eq, trunc, ← coord_eq, cp_inv _ _ (orth₂ h)]

/-- **Spectral sum of Schur squares.** For each *distinct* adjacency eigenvalue, project
onto its whole eigenspace, square each entry of that projector, then add the resulting
matrices. Summing squared rank-one contributions separately inside a repeated eigenspace
would omit its surviving interference terms.

Source: Godsil, [*Average Mixing of Continuous Quantum Walks*, arXiv v3, §1, Lemma 1.1, pp.
2–3](https://arxiv.org/pdf/1103.2578v3#page=2), for the propagator, time averaging and the
Schur-square sum over distinct eigenvalues. -/
public theorem schur_squares (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    let h := G.isHermitian_adjMatrix ℝ; let U : Matrix V V ℝ := h.eigenvectorUnitary
    average G i j = ∑ r ∈ univ.image h.eigenvalues,
      (∑ a ∈ univ.filter (fun a => h.eigenvalues a = r), U i a * U j a) ^ 2 := by
  classical
  intro h U; let d := h.eigenvalues; let c := component U i j
  rw [avg_entries]; change (∑ a, ∑ b, if d a = d b then c a * c b else 0) = _
  let agg (r : ℝ) := ∑ b ∈ univ.filter (fun b => d b = r), c b
  have line (a) : (∑ b, if d a = d b then c a * c b else 0) = c a * agg (d a) := by
    dsimp only [agg]; rw [mul_sum, sum_filter]; simp only [eq_comm]
  simp_rw [line]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image d) (g := d)
    (fun a _ => mem_image.mpr ⟨a, mem_univ _, rfl⟩)]
  apply sum_congr rfl; intro r _
  change (∑ a ∈ univ.filter (fun a => d a = r), c a * agg (d a)) = agg r ^ 2
  rw [pow_two]; change _ = (∑ a ∈ univ.filter (fun a => d a = r), c a) * agg r
  rw [sum_mul]; exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

/-- **Rational evaluation of a commutator correction.** A list gives polynomial
coefficients in ascending order. Horner evaluation with $X$ as the input state and the
commutator as the variable builds a matrix using only rational arithmetic.

Source: Coutinho et al., [§2, Corollary 3, p. 4](https://pure.uva.nl/ws/files/198207835/A_new_perspective_on_the_average_mixing_matrix.pdf#page=5), for the projection characterized by the certificate below; the evaluation routine is supplied here. -/
@[expose] public def correction (B X : Matrix V V ℚ) : List ℚ → Matrix V V ℚ
  | [] => 0
  | r :: l => r • X + ad B (correction B X l)

/-- **Checkable rational column of the average mixing matrix.** Start with the diagonal
vertex state $D_j$ and subtract the commutator of a rational trial matrix. If the result
commutes with the adjacency matrix, its diagonal is exactly column $j$ of the average
mixing matrix. No guessed spectrum or rounded approximation is trusted.

Source: Coutinho et al., [§2, Corollary 3 and §4, Lemma 8, pp. 4, 6](https://pure.uva.nl/ws/files/198207835/A_new_perspective_on_the_average_mixing_matrix.pdf#page=5), via the exact commutator certificate. -/
public theorem column_certificate (G : SimpleGraph V) [DecidableRel G.Adj]
    (j : V) (Y : Matrix V V ℚ) :
    let B := G.adjMatrix ℚ; let D : Matrix V V ℚ := diagonal (Pi.single j 1)
    let M := D - ad B Y
    B * M = M * B → ∀ i, average G i j = (M i i : ℝ) := by
  intro B D M comm i; have eq : liftM B = G.adjMatrix ℝ := adj_lift G
  have h : (liftM B).IsHermitian := eq.symm ▸ gh G
  have cert := state_certificate B D M Y h comm (by change D = D - ad B Y + ad B Y; abel)
  have hD : (Rat.castHom ℝ).mapMatrix D = delta j := lift_delta j
  rw [hD] at cert
  have same : dephase (gh G) (delta j) = dephase h (delta j) := by congr 1; exact eq.symm
  exact congrFun (congrFun (same.trans cert) i) i

end SimpleGraph.QuantumMixing
