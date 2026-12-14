/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Operators.Unitary
public import QuantumInfo.States.Mixed.TraceDistance
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Homogenization by partial swaps

## i. Overview

A system qubit collides, one qubit at a time, with a reservoir of independent copies of a
state $\xi$. Each collision applies $cI+isS$ to the product of the current system marginal
and a fresh copy of $\xi$, where $S$ swaps the qubits, $c=\cos\theta$ and $s=\sin\theta$.
The outgoing reservoir qubit is not used again. The trace distance here is half the trace
norm, so orthogonal pure states are distance one apart. This differs from the normalization
in (3.7) of the paper but does not change any contraction factor.

In an eigenbasis of $\xi$ with eigenvalues $p,1-p$, a difference of qubit states has the
form $\begin{pmatrix}t&v\\\bar v&-t\end{pmatrix}$, with squared trace distance $t^2+|v|^2$.
The system channel multiplies $t$ by $c^2$ and $v$ by $c^2+ics(2p-1)$. The latter has larger or
equal magnitude; differences of two orthogonal, equal-amplitude superpositions attain it.
Thus the best coefficient for this fixed reservoir is $T=|c|\sqrt{c^2+(2p-1)^2s^2}$.

## ii. Key results

* `QubitHomogenization.collision_marginals` gives both states with opposite commutators.
* `QubitHomogenization.marginal_bounds` and `QubitHomogenization.attains_system_factor` give
  the trace-distance bound and its sharpness for each reservoir spectrum.
* `QubitHomogenization.fresh_collision_bounds` controls both the system after $n$ collisions
  and the reservoir qubit leaving collision $n+1$.

## iii. Table of contents

* A. The collision and its two marginals
* B. Trace distance in the reservoir eigenbasis
* C. Optimal coefficient and sequential homogenization

## iv. References

M. Ziman, P. Štelmachovič, V. Bužek, M. Hillery, V. Scarani and N. Gisin,
*Diluting quantum information: An analysis of information transfer in system-reservoir
interactions*, Phys. Rev. A 65 (2002), no. 4, 042105,
[DOI](https://doi.org/10.1103/PhysRevA.65.042105), read in *Quantum homogenization*,
[arXiv:quant-ph/0110164v1](https://arxiv.org/pdf/quant-ph/0110164v1), §II (2.3)–(2.10),
p. 3; §III (3.1)–(3.8), pp. 3–4; §V (5.1)–(5.5), p. 5. The squared directional ratio is
given just after (3.8); the paper bounds it uniformly over reservoir states. Here we optimize
for a fixed reservoir, exhibit states attaining the optimum and bound each outgoing marginal.
-/

@[expose] public section

noncomputable section

open Matrix Complex Finset
open scoped Matrix Kronecker ComplexOrder

namespace QubitHomogenization

/-! ## A. The collision and its two marginals -/

local notation "Q" => Fin 2
local notation "P" => (Fin 2 × Fin 2)

/-- Complex square matrices. -/
private abbrev M (d : Type) :=
  Matrix d d ℂ

/-- Swap permutation on the computational basis. -/
private def S : M P :=
  Matrix.of fun i j ↦ if j = i.swap then 1 else 0

private lemma swapL (X : M P) (a b : P) : (S * X) a b = X a.swap b := by
  simp [S, Matrix.mul_apply, ite_mul]

private lemma swapR (X : M P) (a b : P) : (X * S) a b = X a b.swap := by
  have e (k : P) : b = k.swap ↔ k = b.swap := by
    rcases b with ⟨b, c⟩
    rcases k with ⟨i, j⟩; simp [eq_comm, and_comm]
  simp [S, Matrix.mul_apply, e, mul_ite]

private lemma swapH : Sᴴ = S := by
  ext ⟨i, j⟩ ⟨a, b⟩
  simp [S, Matrix.conjTranspose_apply, apply_ite, eq_comm, and_comm]

private lemma swap2 : S * S = 1 := by
  ext a b; rw [swapL]
  simp [S, Matrix.one_apply, eq_comm]

/-- Linear combination of identity and swap used for the collision unitary. -/
private def mix (c s : ℝ) : M P :=
  (c : ℂ) • 1 + (I * (s : ℂ)) • S

private lemma adj (c s : ℝ) : (mix c s)ᴴ = (c : ℂ) • 1 - (I * (s : ℂ)) • S := by
  simp [mix, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, swapH,
    sub_eq_add_neg]

private lemma product (c s : ℝ) (X : M P) :
    mix c s * X * (mix c s)ᴴ =
      (c : ℂ) ^ 2 • X + (s : ℂ) ^ 2 • (S * X * S) + (I * c * s) • (S * X - X * S) := by
  rw [adj, mix]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one, smul_add, smul_sub, smul_smul]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sub_apply]
  ring_nf; norm_num

/-- **Partial-swap interaction.** On an ordered pair of qubits use the unitary
$U=\cos(\theta)I+i\sin(\theta)S$, where $S|a,b\rangle=|b,a\rangle$. The positive imaginary
sign fixes both commutator signs below.

Source: M. Ziman, P. Štelmachovič, V. Bužek, M. Hillery, V. Scarani and N. Gisin,
*Diluting quantum information: An analysis of information transfer in system-reservoir
interactions*, Phys. Rev. A 65 (2002), no. 4, 042105,
[DOI](https://doi.org/10.1103/PhysRevA.65.042105), read in *Quantum homogenization*,
[arXiv:quant-ph/0110164v1](https://arxiv.org/pdf/quant-ph/0110164v1#page=2),
§II, (2.1)–(2.3), pp. 2–3. -/
def partialSwap (θ : ℝ) : Matrix.unitaryGroup P ℂ :=
  ⟨(Real.cos θ : ℂ) • 1 + (I * Real.sin θ) •
      Matrix.of (fun i j : P ↦ if j = i.swap then 1 else 0),
    by
    apply Matrix.mem_unitaryGroup_iff.mpr; change mix _ _ * (mix _ _)ᴴ = 1
    have h := product (Real.cos θ) (Real.sin θ) 1
    rw [Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, swap2, sub_self, smul_zero,
      add_zero, ← add_smul] at h
    have e : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    rwa [e, one_smul] at h⟩

/-- Joint output on system and fresh reservoir, before either partial trace. -/
private def collision (θ : ℝ) (ρ ξ : MState Q) : MState P :=
  (ρ.prod ξ).uConj (partialSwap θ)

/-- **System marginal after one collision.** The system starts in $\rho$ and a fresh
reservoir qubit in $\xi$, independently. Apply the partial swap to $\rho\otimes\xi$ and
trace out the second qubit.

Source: M. Ziman, P. Štelmachovič, V. Bužek, M. Hillery, V. Scarani and N. Gisin,
*Diluting quantum information: An analysis of information transfer in system-reservoir
interactions*, Phys. Rev. A 65 (2002), no. 4, 042105,
[DOI](https://doi.org/10.1103/PhysRevA.65.042105), read in *Quantum homogenization*,
[arXiv:quant-ph/0110164v1](https://arxiv.org/pdf/quant-ph/0110164v1#page=3),
§II, (2.3)–(2.4), p. 3. -/
def systemOutput (θ : ℝ) (ξ ρ : MState Q) : MState Q :=
  ((ρ.prod ξ).uConj (partialSwap θ)).traceRight

/-- **Outgoing reservoir marginal.** The second qubit starts in $\xi$ independently
of the first, in $\rho$. Apply the partial swap to their product and trace out the first qubit.

Source: M. Ziman, P. Štelmachovič, V. Bužek, M. Hillery, V. Scarani and N. Gisin,
*Diluting quantum information: An analysis of information transfer in system-reservoir
interactions*, Phys. Rev. A 65 (2002), no. 4, 042105,
[DOI](https://doi.org/10.1103/PhysRevA.65.042105), read in *Quantum homogenization*,
[arXiv:quant-ph/0110164v1](https://arxiv.org/pdf/quant-ph/0110164v1#page=3),
§II, (2.3), (2.5), p. 3. -/
def reservoirOutput (θ : ℝ) (ξ ρ : MState Q) : MState Q :=
  ((ρ.prod ξ).uConj (partialSwap θ)).traceLeft

private lemma coeff (θ : ℝ) (ρ ξ : MState Q) (a b u v : Q) :
    (collision θ ρ ξ).m (a, b) (u, v) =
      (Real.cos θ : ℂ) ^ 2 * (ρ.m a u * ξ.m b v) +
          (Real.sin θ : ℂ) ^ 2 * (ρ.m b v * ξ.m a u) +
        (I * Real.cos θ * Real.sin θ) * (ρ.m b u * ξ.m a v - ρ.m a v * ξ.m b u) := by
  change (mix _ _ * (ρ.m ⊗ₖ ξ.m) * (mix _ _)ᴴ) _ _ = _; rw [product]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    swapL, swapR, Matrix.kroneckerMap_apply, Prod.swap_prod_mk]

/-- **Two partial traces.** Let $c=\cos\theta$, $s=\sin\theta$ and $[A,B]=AB-BA$.
After applying $cI+isS$ to $\rho\otimes\xi$, the system state is
$c^2\rho+s^2\xi+ics[\xi,\rho]$, and the outgoing reservoir state is
$s^2\rho+c^2\xi+ics[\rho,\xi]$. No commutation hypothesis is required.

Source: M. Ziman, P. Štelmachovič, V. Bužek, M. Hillery, V. Scarani and N. Gisin,
*Diluting quantum information: An analysis of information transfer in system-reservoir
interactions*, Phys. Rev. A 65 (2002), no. 4, 042105,
[DOI](https://doi.org/10.1103/PhysRevA.65.042105), read in *Quantum homogenization*,
[arXiv:quant-ph/0110164v1](https://arxiv.org/pdf/quant-ph/0110164v1#page=3),
§II, (2.3)–(2.7), p. 3. -/
lemma collision_marginals (θ : ℝ) (ξ ρ : MState Q) :
    (systemOutput θ ξ ρ).m =
        (Real.cos θ : ℂ) ^ 2 • ρ.m + (Real.sin θ : ℂ) ^ 2 • ξ.m +
          (I * Real.cos θ * Real.sin θ) • (ξ.m * ρ.m - ρ.m * ξ.m) ∧
      (reservoirOutput θ ξ ρ).m =
        (Real.sin θ : ℂ) ^ 2 • ρ.m + (Real.cos θ : ℂ) ^ 2 • ξ.m +
          (I * Real.cos θ * Real.sin θ) • (ρ.m * ξ.m - ξ.m * ρ.m) := by
  have tr (r : MState Q) : ∑ j, r.m j j = 1 := r.tr'
  constructor <;> ext a b
  · change ∑ j : Q, (collision θ ρ ξ).m (a, j) (b, j) = _; simp_rw [coeff]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, smul_eq_mul, tr, mul_one, one_mul]
    congr 2; apply congrArg₂ (· - ·) <;> apply sum_congr rfl <;> intros <;> ring
  · change ∑ j : Q, (collision θ ρ ξ).m (j, a) (j, b) = _; simp_rw [coeff]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, smul_eq_mul, tr, mul_one, one_mul]
    simp_rw [mul_comm (ρ.m _ b) (ξ.m a _)]; ring

/-! ## B. Trace distance in the reservoir eigenbasis -/

/-- Conjugate a matrix by a change of orthonormal basis. -/
private def rot {d : Type} [Fintype d] [DecidableEq d] (U : Matrix.unitaryGroup d ℂ)
    (X : M d) : M d :=
  U.val * X * U.valᴴ

private lemma rot_sub {U : Matrix.unitaryGroup Q ℂ} (X Y : M Q) :
    rot U (X - Y) = rot U X - rot U Y := by simp [rot, Matrix.mul_sub, Matrix.sub_mul]

private lemma rot_mul {U : Matrix.unitaryGroup Q ℂ} (X Y : M Q) :
    rot U (X * Y) = rot U X * rot U Y := by
  have h : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  simp only [rot, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U.valᴴ U.val, h, Matrix.one_mul]

private lemma rot_add {U : Matrix.unitaryGroup Q ℂ} (X Y : M Q) :
    rot U (X + Y) = rot U X + rot U Y := by simp [rot, Matrix.mul_add, Matrix.add_mul]

private lemma rot_smul {U : Matrix.unitaryGroup Q ℂ} (α : ℂ) (X : M Q) :
    rot U (α • X) = α • rot U X := by
  simp only [rot, Matrix.mul_smul, Matrix.smul_mul]

private lemma rot_inv (U : Matrix.unitaryGroup Q ℂ) (X : M Q) :
    rot (star U) (rot U X) = X := by
  have h : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  change U.valᴴ * (U.val * X * U.valᴴ) * (U.valᴴ)ᴴ = _
  rw [Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U.valᴴ U.val, h, Matrix.one_mul, Matrix.mul_one]

/-- Linear part of either reduced evolution on a state difference. -/
private def lin (a b : ℝ) (Z X : M Q) : M Q :=
  (a : ℂ) • X + (I * b) • (Z * X - X * Z)

private lemma cov (U : Matrix.unitaryGroup Q ℂ) (a b : ℝ) (Z X : M Q) :
    rot U (lin a b Z X) = lin a b (rot U Z) (rot U X) := by
  simp only [lin, rot_add, rot_smul, rot_sub, rot_mul]

private lemma differences (θ : ℝ) (ξ ρ σ : MState Q) :
    (systemOutput θ ξ ρ).m - (systemOutput θ ξ σ).m =
        lin (Real.cos θ ^ 2) (Real.cos θ * Real.sin θ) ξ.m (ρ.m - σ.m) ∧
      (reservoirOutput θ ξ ρ).m - (reservoirOutput θ ξ σ).m =
        lin (Real.sin θ ^ 2) (-(Real.cos θ * Real.sin θ)) ξ.m (ρ.m - σ.m) := by
  constructor
  · rw [(collision_marginals θ ξ ρ).1, (collision_marginals θ ξ σ).1]
    simp only [lin, Complex.ofReal_pow, Complex.ofReal_mul, Matrix.mul_sub,
      Matrix.sub_mul, smul_sub]
    module
  · rw [(collision_marginals θ ξ ρ).2, (collision_marginals θ ξ σ).2]
    simp only [lin, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_mul,
      Matrix.mul_sub, Matrix.sub_mul, smul_sub]
    module

/-- Diagonal reservoir in its eigenbasis. -/
private def Z (p : ℝ) : M Q :=
  diagonal ![(p : ℂ), 1 - (p : ℂ)]

/-- **Reservoir eigenvalue parameter.** A qubit with spectrum $p,1-p$ admits an
orthonormal basis in which its density matrix is diagonal with these two entries. No order
on the entries is prescribed.

Source: M. Ziman, P. Štelmachovič, V. Bužek, M. Hillery, V. Scarani and N. Gisin,
*Diluting quantum information: An analysis of information transfer in system-reservoir
interactions*, Phys. Rev. A 65 (2002), no. 4, 042105,
[DOI](https://doi.org/10.1103/PhysRevA.65.042105), read in *Quantum homogenization*,
[arXiv:quant-ph/0110164v1](https://arxiv.org/pdf/quant-ph/0110164v1#page=3),
§III, (3.1), p. 3 and the calculation following (3.8), p. 4.
The eigenbasis formulation is defined here. -/
def HasSpectrum (ξ : MState Q) (p : ℝ) : Prop :=
  ∃ U : Matrix.unitaryGroup Q ℂ, ξ.m = U.val * diagonal ![(p : ℂ), 1 - (p : ℂ)] * U.valᴴ

/-- **Every reservoir is covered.** For every qubit density operator there is a real
$p\in[0,1]$ such that its spectrum is $p,1-p$. Thus the eigenbasis analysis is not restricted
to states diagonal in the computational basis.

Source: M. Ziman, P. Štelmachovič, V. Bužek, M. Hillery, V. Scarani and N. Gisin,
*Diluting quantum information: An analysis of information transfer in system-reservoir
interactions*, Phys. Rev. A 65 (2002), no. 4, 042105,
[DOI](https://doi.org/10.1103/PhysRevA.65.042105), read in *Quantum homogenization*,
[arXiv:quant-ph/0110164v1](https://arxiv.org/pdf/quant-ph/0110164v1#page=3),
§III, (3.1), p. 3 and the calculation following (3.8), p. 4.
The eigenbasis formulation is proved here. -/
lemma exists_spectrum (ξ : MState Q) : ∃ p ∈ Set.Icc (0 : ℝ) 1, HasSpectrum ξ p := by
  let h := ξ.Hermitian; let p := h.eigenvalues 0; let q := h.eigenvalues 1
  have e : p + q = 1 := by
    have t := congrArg Complex.re h.trace_eq_sum_eigenvalues
    rw [ξ.tr', Fin.sum_univ_two] at t; exact t.symm
  have hn : 0 ≤ p := ξ.psd.eigenvalues_nonneg 0
  have hq : 0 ≤ q := ξ.psd.eigenvalues_nonneg 1
  refine ⟨p, ⟨hn, by linarith⟩, h.eigenvectorUnitary, ?_⟩
  have z : diagonal (RCLike.ofReal ∘ h.eigenvalues) = Z p := by
    congr 1; funext i
    fin_cases i
    · rfl
    · change (q : ℂ) = 1 - p
      exact_mod_cast (by linarith : q = 1 - p)
  change ξ.m = rot _ (Z p)
  rw [← z]; exact h.spectral_theorem

private lemma detR (U : Matrix.unitaryGroup Q ℂ) (X : M Q) : (rot U X).det = X.det := by
  have h :=
    congrArg Matrix.det
      (show U.val * U.valᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp U.property)
  rw [Matrix.det_mul, Matrix.det_one] at h
  rw [rot, Matrix.det_mul, Matrix.det_mul, mul_right_comm, h, one_mul]

private lemma trR (U : Matrix.unitaryGroup Q ℂ) (X : M Q) :
    (rot U X).trace = X.trace := by
  rw [rot, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    show U.valᴴ * U.val = 1 from Matrix.mem_unitaryGroup_iff'.mp U.property,
    Matrix.one_mul]

private lemma hermR (U : Matrix.unitaryGroup Q ℂ) (X : M Q) (h : X.IsHermitian) :
    (rot U X).IsHermitian := by
  change (U.val * X * U.valᴴ)ᴴ = _
  simp [Matrix.conjTranspose_mul, h.eq, rot, Matrix.mul_assoc]

private lemma distdet (ρ σ : MState Q) :
    (TrDistance ρ σ) ^ 2 = -((ρ.m - σ.m).det).re := by
  let h := ρ.Hermitian.sub σ.Hermitian; let x := h.eigenvalues 0
  let y := h.eigenvalues 1
  have tr := h.trace_eq_sum_eigenvalues
  rw [Matrix.trace_sub, ρ.tr', σ.tr', sub_self, Fin.sum_univ_two] at tr
  have ex := congrArg Complex.re tr; change (0 : ℝ) = x + y at ex
  have ey : y = -x := by linarith
  change ((1 / 2 : ℝ) * (ρ.m - σ.m).traceNorm) ^ 2 = _
  rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues h, Fin.sum_univ_two,
    h.det_eq_prod_eigenvalues, Fin.prod_univ_two]
  change (1 / 2 * (|x| + |y|)) ^ 2 = -((x : ℂ) * (y : ℂ)).re; rw [ey, abs_neg]
  simp [Complex.mul_re]; ring_nf; rw [sq_abs]

/-- Traceless Hermitian matrix with real population difference and complex coherence. -/
private def X (t : ℝ) (v : ℂ) : M Q :=
  !![(t : ℂ), v; star v, -(t : ℂ)]

private lemma form {A : M Q} (ha : A.IsHermitian) (ht : A.trace = 0) :
    A = X (A 0 0).re (A 0 1) := by
  have h0 := congrFun₂ ha.eq 0 0; change star (A 0 0) = A 0 0 at h0
  have im := congrArg Complex.im h0; change -(A 0 0).im = (A 0 0).im at im
  have e0 : (A 0 0).im = 0 := by linarith
  have e : ((A 0 0).re : ℂ) = A 0 0 := Complex.ext rfl (by simp [e0])
  change (∑ i, A i i) = 0 at ht; rw [Fin.sum_univ_two] at ht
  have h1 : A 1 1 = -A 0 0 := by linear_combination ht
  ext i j; fin_cases i <;> fin_cases j
  · exact e.symm
  · rfl
  · exact (congrFun₂ ha.eq 1 0).symm
  · change A 1 1 = -((A 0 0).re : ℂ); rw [e, h1]

/-- Magnitude of the off-diagonal multiplier in the reservoir eigenbasis. -/
private def fac (a b p : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 + (b * (2 * p - 1)) ^ 2)

private lemma fsq (a b p : ℝ) : fac a b p ^ 2 = a ^ 2 + (b * (2 * p - 1)) ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma xx (t : ℝ) (v : ℂ) : -(X t v).det.re = t ^ 2 + Complex.normSq v := by
  rw [Matrix.det_fin_two]
  simp [X, Complex.sub_re, Complex.mul_re, Complex.normSq_apply]; ring

private lemma diagLin (a b p t : ℝ) (v : ℂ) :
    lin a b (Z p) (X t v) = X (a * t) (((a : ℂ) + I * (b * (2 * p - 1))) * v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
        norm_num [lin, Z, X, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two, Complex.star_def] <;>
      ring_nf <;>
    simp

private lemma coeffSq (a b p : ℝ) :
    Complex.normSq ((a : ℂ) + I * (b * (2 * p - 1))) = fac a b p ^ 2 := by
  rw [fsq, Complex.normSq_apply]; simp [Complex.mul_re, Complex.mul_im]; ring

private lemma rotatedsq (U : Matrix.unitaryGroup Q ℂ) (A : M Q) (ha : A.IsHermitian)
    (ht : A.trace = 0) (p a b : ℝ) :
    let D := rot (star U) A;
    -(lin a b (rot U (Z p)) A).det.re =
        (a * (D 0 0).re) ^ 2 + fac a b p ^ 2 * Complex.normSq (D 0 1) ∧
      -A.det.re = (D 0 0).re ^ 2 + Complex.normSq (D 0 1) := by
  let D := rot (star U) A
  have hD := form (A := D) (hermR _ _ ha) (by rw [trR, ht])
  constructor
  · rw [← detR (star U), cov, rot_inv]; change -(lin a b (Z p) D).det.re = _
    conv_lhs => rw [hD, diagLin, xx, Complex.normSq_mul, coeffSq]
  · rw [← detR (star U) A]; change -D.det.re = _; conv_lhs => rw [hD, xx]

-- Keep the trace norm abstract while comparing squares.
attribute [local irreducible] TrDistance in
private lemma control {ρ σ ρ' σ' ξ : MState Q} {p a b : ℝ} (hs : HasSpectrum ξ p)
    (he : ρ'.m - σ'.m = lin a b ξ.m (ρ.m - σ.m)) :
    TrDistance ρ' σ' ≤ fac a b p * TrDistance ρ σ := by
  obtain ⟨U, hu⟩ := hs
  change ξ.m = rot U (Z p) at hu
  have e :=
    rotatedsq U _ (ρ.Hermitian.sub σ.Hermitian)
      (by rw [Matrix.trace_sub, ρ.tr', σ.tr', sub_self]) p a b
  have t0 (x y : MState Q) : 0 ≤ TrDistance x y := by
    unfold TrDistance
    exact mul_nonneg (by norm_num) (Matrix.traceNorm_nonneg _)
  apply
    (sq_le_sq₀ (t0 ρ' σ')
        (mul_nonneg (show 0 ≤ fac a b p from Real.sqrt_nonneg _) (t0 ρ σ))).mp
  rw [mul_pow, distdet ρ' σ', distdet ρ σ, he, hu, e.1, e.2]
  have h : a ^ 2 ≤ fac a b p ^ 2 := by
    rw [fsq]
    nlinarith [sq_nonneg (b * (2 * p - 1))]
  nlinarith [mul_le_mul_of_nonneg_right h
      (sq_nonneg ((rot (star U) (ρ.m - σ.m)) 0 0).re)]

/-! ## C. Optimal coefficient and sequential homogenization -/

/-- **Spectrum-dependent factor.** For $c=\cos\theta$, $s=\sin\theta$ and reservoir
eigenvalues $p,1-p$, the sharp system contraction factor is
$|c|\sqrt{c^2+((2p-1)s)^2}$. Interchanging $c$ and $s$ gives the outgoing reservoir bound.
The expression is symmetric under exchanging the eigenvalues.

Source: M. Ziman, P. Štelmachovič, V. Bužek, M. Hillery, V. Scarani and N. Gisin,
*Diluting quantum information: An analysis of information transfer in system-reservoir
interactions*, Phys. Rev. A 65 (2002), no. 4, 042105,
[DOI](https://doi.org/10.1103/PhysRevA.65.042105), read in *Quantum homogenization*,
[arXiv:quant-ph/0110164v1](https://arxiv.org/pdf/quant-ph/0110164v1#page=4),
§III, (3.7)–(3.8) and the directional ratio immediately after (3.8), p. 4.
The fixed-spectrum optimum is derived here. -/
def factor (c s p : ℝ) : ℝ :=
  |c| * Real.sqrt (c ^ 2 + ((2 * p - 1) * s) ^ 2)

private lemma rateg (c s p : ℝ) : fac (c ^ 2) (c * s) p = factor c s p := by
  unfold fac factor
  rw [show
      (c ^ 2) ^ 2 + (c * s * (2 * p - 1)) ^ 2 =
        c ^ 2 * (c ^ 2 + ((2 * p - 1) * s) ^ 2)
      by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

private lemma rateb (c s p : ℝ) : fac (s ^ 2) (-(c * s)) p = factor s c p := by
  rw [← rateg]; unfold fac; congr 1; ring

private lemma nonnegD (x y : MState Q) : 0 ≤ TrDistance x y := by
  unfold TrDistance
  exact mul_nonneg (by norm_num) (Matrix.traceNorm_nonneg _)

private lemma rate0 (c s p : ℝ) : 0 ≤ factor c s p := by unfold factor; positivity

private lemma upper {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    factor (Real.cos θ) (Real.sin θ) p ≤ |Real.cos θ| := by
  have h : (2 * p - 1) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hp.2)]
  unfold factor
  apply (mul_le_mul_of_nonneg_left _ (abs_nonneg _)).trans_eq (mul_one _)
  rw [Real.sqrt_le_one]; rw [mul_pow]
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (Real.sin θ)),
    Real.cos_sq_add_sin_sq θ]

/-- **Trace-distance bounds for both outputs.** Use the same fresh reservoir qubit
$\xi$, of spectrum $p,1-p$, for two different system inputs. The system distance is at most
$T$ times the input distance and the outgoing reservoir distance is at most $R$ times it,
where $T=|c|\sqrt{c^2+((2p-1)s)^2}$ and $R=|s|\sqrt{s^2+((2p-1)c)^2}$.
Here $c=\cos\theta$, $s=\sin\theta$ and distance is half the trace norm.

Source: M. Ziman, P. Štelmachovič, V. Bužek, M. Hillery, V. Scarani and N. Gisin,
*Diluting quantum information: An analysis of information transfer in system-reservoir
interactions*, Phys. Rev. A 65 (2002), no. 4, 042105,
[DOI](https://doi.org/10.1103/PhysRevA.65.042105), read in *Quantum homogenization*,
[arXiv:quant-ph/0110164v1](https://arxiv.org/pdf/quant-ph/0110164v1#page=4),
§II, (2.4)–(2.5), p. 3; §III, (3.7)–(3.8) and following paragraph, p. 4.
The fixed-spectrum bounds for the two marginals are derived here. -/
lemma marginal_bounds {ξ : MState Q} {p : ℝ} (hs : HasSpectrum ξ p) (θ : ℝ) (ρ σ : MState Q) :
    TrDistance (systemOutput θ ξ ρ) (systemOutput θ ξ σ) ≤
        factor (Real.cos θ) (Real.sin θ) p * TrDistance ρ σ ∧
      TrDistance (reservoirOutput θ ξ ρ) (reservoirOutput θ ξ σ) ≤
        factor (Real.sin θ) (Real.cos θ) p * TrDistance ρ σ := by
  constructor
  · rw [← rateg]; exact control hs (differences θ ξ ρ σ).1
  · rw [← rateb]; exact control hs (differences θ ξ ρ σ).2

/-- **Identical inputs remain fixed.** For every qubit state $\xi$ and every angle,
if both independent inputs are in state $\xi$, each output marginal is again $\xi$.

Source: M. Ziman, P. Štelmachovič, V. Bužek, M. Hillery, V. Scarani and N. Gisin,
*Diluting quantum information: An analysis of information transfer in system-reservoir
interactions*, Phys. Rev. A 65 (2002), no. 4, 042105,
[DOI](https://doi.org/10.1103/PhysRevA.65.042105), read in *Quantum homogenization*,
[arXiv:quant-ph/0110164v1](https://arxiv.org/pdf/quant-ph/0110164v1#page=3),
§II, (2.4)–(2.5), p. 3; §III, (3.5)–(3.6), p. 4. -/
lemma identical_inputs (ξ : MState Q) (θ : ℝ) :
    systemOutput θ ξ ξ = ξ ∧ reservoirOutput θ ξ ξ = ξ := by
  have h : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  constructor <;> apply MState.ext_m
  · rw [(collision_marginals θ ξ ξ).1]
    simp only [sub_self, smul_zero, add_zero, ← add_smul, h, one_smul]
  · rw [(collision_marginals θ ξ ξ).2]
    simp only [sub_self, smul_zero, add_zero, ← add_smul,
      add_comm ((Real.sin θ : ℂ) ^ 2), h, one_smul]

/-- Plus or minus equal-amplitude superposition, used in the attaining pair. -/
private def equator (v : Bool) : Ket Q
    where
  vec k := (Real.sqrt 2 : ℂ)⁻¹ * (if k = 0 ∨ v then 1 else -1)
  normalized' := by cases v <;> norm_num [Fin.sum_univ_two, inv_pow, Real.sq_sqrt]

private lemma eqdiff :
    (MState.pure (equator true)).m - (MState.pure (equator false)).m = X 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [equator, MState.pure_apply, X, Ket.apply, ← mul_inv,
      ← Complex.ofReal_mul, Real.mul_self_sqrt]

/-- **Attainment of the system coefficient.** For each fixed reservoir of eigenvalues
$p,1-p$ and every angle there are two system inputs at trace distance one whose system
outputs are exactly $|c|\sqrt{c^2+((2p-1)s)^2}$ apart. Take the plus and minus equal
superpositions in a reservoir eigenbasis. This includes the fully mixed reservoir, for which
no preferred eigenbasis is needed.

Source: M. Ziman, P. Štelmachovič, V. Bužek, M. Hillery, V. Scarani and N. Gisin,
*Diluting quantum information: An analysis of information transfer in system-reservoir
interactions*, Phys. Rev. A 65 (2002), no. 4, 042105,
[DOI](https://doi.org/10.1103/PhysRevA.65.042105), read in *Quantum homogenization*,
[arXiv:quant-ph/0110164v1](https://arxiv.org/pdf/quant-ph/0110164v1#page=4),
§III, directional ratio after (3.8), p. 4.
The explicit pair attaining the fixed-spectrum optimum is derived here. -/
lemma attains_system_factor {ξ : MState Q} {p : ℝ} (h : HasSpectrum ξ p) (θ : ℝ) :
    ∃ ρ σ : MState Q,
      TrDistance ρ σ = 1 ∧
        TrDistance (systemOutput θ ξ ρ) (systemOutput θ ξ σ) =
          factor (Real.cos θ) (Real.sin θ) p := by
  obtain ⟨U, hU⟩ := h
  change ξ.m = rot U (Z p) at hU
  let ρ := (MState.pure (equator true)).uConj U
  let σ := (MState.pure (equator false)).uConj U
  have e : ρ.m - σ.m = rot U (X 0 1) := by rw [← eqdiff, rot_sub]; rfl
  have tr : TrDistance ρ σ = 1 := by
    apply (sq_eq_sq₀ (nonnegD _ _) zero_le_one).mp
    rw [distdet, e, detR, xx]; norm_num
  refine ⟨ρ, σ, tr, ?_⟩; rw [← rateg]
  apply (sq_eq_sq₀ (nonnegD _ _) (Real.sqrt_nonneg _)).mp
  rw [distdet, (differences θ ξ ρ σ).1, e, hU, ← cov, detR, diagLin, xx,
    Complex.normSq_mul, coeffSq]
  simp [fac]

/-- **System after fresh collisions.** At step zero the state is $\rho$. At each next
step take its system marginal, tensor it with a fresh independent qubit in state $\xi$,
apply the same partial swap, and retain the system. No outgoing qubit interacts twice.

Source: M. Ziman, P. Štelmachovič, V. Bužek, M. Hillery, V. Scarani and N. Gisin,
*Diluting quantum information: An analysis of information transfer in system-reservoir
interactions*, Phys. Rev. A 65 (2002), no. 4, 042105,
[DOI](https://doi.org/10.1103/PhysRevA.65.042105), read in *Quantum homogenization*,
[arXiv:quant-ph/0110164v1](https://arxiv.org/pdf/quant-ph/0110164v1#page=3),
§II, (2.3)–(2.7), p. 3; §III, (3.6), p. 4. -/
def systemAfter (θ : ℝ) (ξ ρ : MState Q) : ℕ → MState Q
  | 0 => ρ
  | n + 1 => systemOutput θ ξ (systemAfter θ ξ ρ n)

/-- **Finite collision bounds.** Write $D$ for half the trace norm of a state difference,
$T$ for the system factor and $R$ for the outgoing reservoir factor. With fresh qubits in the
same state $\xi$ and the same collision angle throughout, $D(\rho_n,\xi)\le T^n D(\rho_0,\xi)$.
The qubit leaving collision $n+1$ deviates from its initial state by at most
$R T^n D(\rho_0,\xi)$. The first outgoing qubit corresponds to $n=0$.

Source: M. Ziman, P. Štelmachovič, V. Bužek, M. Hillery, V. Scarani and N. Gisin,
*Diluting quantum information: An analysis of information transfer in system-reservoir
interactions*, Phys. Rev. A 65 (2002), no. 4, 042105,
[DOI](https://doi.org/10.1103/PhysRevA.65.042105), read in *Quantum homogenization*,
[arXiv:quant-ph/0110164v1](https://arxiv.org/pdf/quant-ph/0110164v1#page=3),
§II, (2.6)–(2.10), p. 3; §III, (3.6)–(3.8), p. 4; §V, p. 5.
These spectrum-dependent bounds for the two distances are derived here. -/
lemma fresh_collision_bounds {ξ : MState Q} {p : ℝ} (hs : HasSpectrum ξ p) (θ : ℝ) (ρ : MState Q)
    (n : ℕ) :
    let T := factor (Real.cos θ) (Real.sin θ) p
    let R := factor (Real.sin θ) (Real.cos θ) p
    TrDistance (systemAfter θ ξ ρ n) ξ ≤ T ^ n * TrDistance ρ ξ ∧
      TrDistance (reservoirOutput θ ξ (systemAfter θ ξ ρ n)) ξ ≤ R * T ^ n * TrDistance ρ ξ := by
  let T := factor (Real.cos θ) (Real.sin θ) p
  have h (k : ℕ) : TrDistance (systemAfter θ ξ ρ k) ξ ≤ T ^ k * TrDistance ρ ξ := by
    induction k with
    | zero => simp [systemAfter]
    | succ k ih =>
      have e := (marginal_bounds hs θ (systemAfter θ ξ ρ k) ξ).1; rw [(identical_inputs ξ θ).1] at e
      apply e.trans
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (rate0 _ _ _)
  refine ⟨h n, ?_⟩
  have e := (marginal_bounds hs θ (systemAfter θ ξ ρ n) ξ).2
  rw [(identical_inputs ξ θ).2] at e
  apply e.trans; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h n) (rate0 ..)

/-- **Homogenization of the system.** When $|\cos\theta|<1$, repeated collisions with
fresh independent copies of any qubit state $\xi$ bring the system trace distance to $\xi$
to zero for every initial state. At angles with $|\cos\theta|=1$ the collisions cause no
change in the system, so strictness matters.

Source: M. Ziman, P. Štelmachovič, V. Bužek, M. Hillery, V. Scarani and N. Gisin,
*Diluting quantum information: An analysis of information transfer in system-reservoir
interactions*, Phys. Rev. A 65 (2002), no. 4, 042105,
[DOI](https://doi.org/10.1103/PhysRevA.65.042105), read in *Quantum homogenization*,
[arXiv:quant-ph/0110164v1](https://arxiv.org/pdf/quant-ph/0110164v1#page=4),
§III, (3.6)–(3.8) and the following contraction argument, p. 4. -/
lemma tendsto_reservoir {ξ : MState Q} {p : ℝ} (hs : HasSpectrum ξ p)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {θ : ℝ} (hc : |Real.cos θ| < 1) (ρ : MState Q) :
    Filter.Tendsto (fun n ↦ TrDistance (systemAfter θ ξ ρ n) ξ) Filter.atTop (nhds 0) := by
  have h :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (rate0 _ _ _) ((upper hp θ).trans_lt hc)
  apply squeeze_zero (fun _ ↦ nonnegD _ _) (fun n ↦ (fresh_collision_bounds hs θ ρ n).1)
  simpa using h.mul_const (TrDistance ρ ξ)

end QubitHomogenization
