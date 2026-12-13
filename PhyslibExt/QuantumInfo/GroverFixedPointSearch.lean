/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Pure.Braket
public import QuantumInfo.ForMathlib.HermitianMat.Unitary
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Grover's fixed-point search with selective π/3 phases

## i. Overview

Let $U$ prepare $v=U|s\rangle$ from a normalized ket and let $P$ be any orthogonal projector
onto the marked subspace. The initial failure probability is $\varepsilon=\|(I-P)v\|^2$.
With $z=e^{i\pi/3}$, the two selective shifts are $R_s=I+(z-1)|s\rangle\langle s|$ and
$R_t=I+(z-1)P$. Replacing $U$ by $U R_s U^* R_t U$ cubes the failure probability.

In fact the whole unmarked vector is multiplied by $z\varepsilon$. This avoids choosing a
basis in the marked or unmarked subspace and needs no division by the success probability.
The recursive circuit and its adjoint are represented by a gate expression whose evaluation
is a unitary matrix. Counting target-phase leaves, including those under adjoints, gives the
query count independently of their matrix values. The recursive construction uses different
unitaries at successive levels; it does not repeat a single fixed unitary on a changing state.

## ii. Key results

* `FixedPointSearch.one_step` gives the unmarked vector and failure after one improvement.
* `FixedPointSearch.query_count` counts calls to the marked phase in the actual circuit tree.
* `FixedPointSearch.recursive_failure` gives failure both by recursion depth and by query count.

## iii. Table of contents

* A. Selective phase operators and one improvement
* B. Recursive circuit, oracle cost and exact failure law

## iv. References

L. K. Grover, *Fixed-Point Quantum Search*, Phys. Rev. Lett. 95 (2005), 150501,
[DOI](https://doi.org/10.1103/PhysRevLett.95.150501), read in
[arXiv:quant-ph/0503205v1](https://arxiv.org/pdf/quant-ph/0503205v1), titled *A different kind
of quantum search*: §2, (1), p. 2; state/subspace formulation, p. 3, and the non-target
amplitude calculation in §3, p. 4; §4, (3)–(4) and the query exponent, p. 5.
-/

@[expose] public section

noncomputable section

open Matrix Finset Complex
open scoped Matrix

namespace FixedPointSearch

/-! ## A. Selective phase operators and one improvement -/

/-- The unit phase $e^{i\pi/3}$. -/
private def z : ℂ :=
  Complex.exp ((↑(Real.pi / 3 : ℝ) : ℂ) * I)

/-- The increment added on the range of a selected projector. -/
private def a : ℂ :=
  z - 1

private lemma root : z = ⟨1 / 2, Real.sqrt 3 / 2⟩ := by
  unfold z
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> norm_num

private lemma ident :
    a * z = -1 ∧ a * a = -z ∧ a + star a + star a * a = 0 ∧ Complex.normSq z = 1 := by
  rw [a, root]
  norm_num [Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.normSq_apply]
  repeat' apply And.intro
  all_goals nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Square matrices on the finite register. -/
private abbrev M (d : Type*) :=
  Matrix d d ℂ

/-- Selective phase in additive matrix form. -/
private def shift {d : Type*} [DecidableEq d] (P : M d) : M d :=
  1 + a • P

/-- Rank-one outer product of an amplitude vector and its conjugate. -/
private def outer {d : Type*} (x : d → ℂ) : M d :=
  Matrix.vecMulVec x (star x)

/-- Squared Euclidean norm of a vector of complex amplitudes. -/
private def wt {d : Type*} [Fintype d] (x : d → ℂ) : ℝ :=
  ∑ i, Complex.normSq (x i)

private lemma normInner {d : Type*} [Fintype d] (x : d → ℂ) :
    star x ⬝ᵥ x = (wt x : ℂ) := by
  unfold wt; push_cast; apply sum_congr rfl; intro i _
  exact Complex.normSq_eq_conj_mul_self.symm

private lemma outerAct {d : Type*} [Fintype d] (x y : d → ℂ) :
    (outer x) *ᵥ y = (star x ⬝ᵥ y) • x := by
  rw [outer, Matrix.vecMulVec_mulVec]
  funext i; exact mul_comm _ _

private lemma pureProj {d : Type*} [Fintype d] (s : Ket d) :
    IsStarProjection (outer s.vec) := by
  refine ⟨?_, ?_⟩
  · change outer s.vec * outer s.vec = outer s.vec
    rw [outer, Matrix.vecMulVec_mul_vecMulVec, normInner,
      show wt s.vec = 1 from s.normalized]
    simp
  · change (outer s.vec)ᴴ = outer s.vec; rw [outer, Matrix.conjTranspose_vecMulVec]
    simp

private lemma unit {d : Type*} [Fintype d] [DecidableEq d] (P : M d)
    (hp : IsStarProjection P) : (shift P)ᴴ * shift P = 1 ∧ shift P * (shift P)ᴴ = 1 := by
  have hH : Pᴴ = P := hp.isSelfAdjoint; have hI : P * P = P := hp.isIdempotentElem
  have mult (c e : ℂ) : (1 + c • P) * (1 + e • P) = 1 + (c + e + c * e) • P := by
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hI,
      smul_smul, add_smul, mul_comm e c]
    abel
  have adj : (shift P)ᴴ = 1 + star a • P := by
    simp [shift, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH]
  have he : star a + a + star a * a = 0 := by rw [add_comm (star a)]; exact ident.2.2.1
  have hf : a + star a + a * star a = 0 := by rw [mul_comm a]; exact ident.2.2.1
  rw [adj, shift, mult, mult, he, hf]; simp

/-- **Selective π/3 phase.** For an orthogonal projector $P$ on a finite-dimensional complex
space, the unitary $I+(e^{i\pi/3}-1)P$ multiplies exactly the marked subspace by
$e^{i\pi/3}$ and leaves its orthogonal complement unchanged.

Source: L. K. Grover, *Fixed-Point Quantum Search*, Phys. Rev. Lett. 95 (2005), 150501,
[DOI](https://doi.org/10.1103/PhysRevLett.95.150501), read in
[arXiv:quant-ph/0503205v1, §2, (1), p. 2](https://arxiv.org/pdf/quant-ph/0503205v1#page=2),
and the state/subspace formulation, p. 3.
The arbitrary-projector operator is defined here. -/
def selectivePhase {d : Type*} [Fintype d] [DecidableEq d] (P : Matrix d d ℂ)
    (hp : IsStarProjection P) : Matrix.unitaryGroup d ℂ :=
  ⟨1 + (Complex.exp ((↑(Real.pi / 3 : ℝ) : ℂ) * I) - 1) • P, by exact unit P hp⟩

/-- **One fixed-point improvement.** Given a preparation unitary $U$, a normalized start
ket $s$, and an orthogonal projector $P$, apply $U R_s U^* R_t U$ (rightmost gate first).
The source phase is selected by $|s\rangle\langle s|$ and the target phase by $P$; both angles
are $\pi/3$. The input to the improved preparation is the original start ket.

Source: L. K. Grover, *Fixed-Point Quantum Search*, Phys. Rev. Lett. 95 (2005), 150501,
[DOI](https://doi.org/10.1103/PhysRevLett.95.150501), read in
[arXiv:quant-ph/0503205v1, §2, (1), p. 2](https://arxiv.org/pdf/quant-ph/0503205v1#page=2),
and the state/subspace formulation, p. 3. -/
def improve {d : Type*} [Fintype d] [DecidableEq d] (U : Matrix.unitaryGroup d ℂ)
    (s : Ket d) (P : Matrix d d ℂ) (hp : IsStarProjection P) : Matrix.unitaryGroup d ℂ :=
  U * selectivePhase (Matrix.vecMulVec s.vec (star s.vec)) (by exact pureProj s) * U⁻¹ *
    selectivePhase P hp * U

/-- Compute $\|(I-P)U|s\rangle\|^2$. When $P$ is the marked orthogonal projector, this is the
failure probability for the marked-subspace measurement.

Source: L. K. Grover, *Fixed-Point Quantum Search*, Phys. Rev. Lett. 95 (2005), 150501,
[DOI](https://doi.org/10.1103/PhysRevLett.95.150501), read in
[arXiv:quant-ph/0503205v1, §§2–3, pp. 3–4](https://arxiv.org/pdf/quant-ph/0503205v1#page=3). -/
def failure {d : Type*} [Fintype d] [DecidableEq d] (P : Matrix d d ℂ)
    (U : Matrix.unitaryGroup d ℂ) (s : Ket d) : ℝ :=
  ∑ i, Complex.normSq (((1 - P) *ᵥ (U.val *ᵥ s.vec)) i)

/-- **Action of the marked phase on both subspaces.** For an orthogonal projector $P$, the
selected unitary acts by $e^{i\pi/3}$ on its range and by the identity on its orthogonal
complement. Both identities are matrix equalities, including for $P=0$ and $P=I$.

Source: L. K. Grover, *Fixed-Point Quantum Search*, Phys. Rev. Lett. 95 (2005), 150501,
[DOI](https://doi.org/10.1103/PhysRevLett.95.150501), read in
[arXiv:quant-ph/0503205v1, §2, (1), pp. 2–3](https://arxiv.org/pdf/quant-ph/0503205v1#page=2).
These projector identities are derived here. -/
lemma phase_on_subspaces {d : Type*} [Fintype d] [DecidableEq d] (P : Matrix d d ℂ)
    (hp : IsStarProjection P) :
    (selectivePhase P hp).val * P = Complex.exp ((↑(Real.pi / 3 : ℝ) : ℂ) * I) • P ∧
    (selectivePhase P hp).val * (1 - P) = 1 - P := by
  change shift P * P = z • P ∧ shift P * (1 - P) = 1 - P
  simp only [shift, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    show P * P = P from hp.isIdempotentElem, hp.mul_one_sub_self, smul_zero, add_zero, and_true]
  unfold a; module

private lemma transport {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (x : d → ℂ) :
    U.val * shift (outer x) * U.valᴴ = shift (outer (U.val *ᵥ x)) := by
  have hu : U.val * U.valᴴ = 1 := U.property.2
  rw [shift, shift, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hu, Matrix.mul_smul,
    Matrix.smul_mul, outer, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, outer,
    Matrix.star_mulVec]

-- Write the target shift on v as z • v − (z−1) • w, where w is its unmarked part.
-- The inner product of v with w is the squared norm of w by orthogonal projection.
private lemma amp {d : Type*} [Fintype d] [DecidableEq d] (U : Matrix.unitaryGroup d ℂ)
    (s : Ket d) (P : M d) (hp : IsStarProjection P) :
    (1 - P) *ᵥ ((improve U s P hp).val *ᵥ s.vec) =
      (z * (failure P U s : ℂ)) • ((1 - P) *ᵥ (U.val *ᵥ s.vec)) := by
  let v := U.val *ᵥ s.vec; let R : M d := 1 - P; let w := R *ᵥ v
  have hv : star v ⬝ᵥ v = 1 := by
    unfold v
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      show U.valᴴ * U.val = 1 from U.property.1, Matrix.one_mulVec, normInner,
      show wt s.vec = 1 from s.normalized, Complex.ofReal_one]
  have hRw : R *ᵥ w = w := by
    change R *ᵥ (R *ᵥ v) = _
    rw [Matrix.mulVec_mulVec, show R * R = R from hp.one_sub.isIdempotentElem]
  have ws : star w = star v ᵥ* Rᴴ := Matrix.star_mulVec _ _
  have hw : star v ⬝ᵥ w = (failure P U s : ℂ) := by
    change _ = (wt w : ℂ)
    rw [← normInner, ws, ← Matrix.dotProduct_mulVec,
      show Rᴴ = R from hp.one_sub.isSelfAdjoint, hRw]
  have hvp : P *ᵥ v = v - w := by
    change _ = v - (1 - P) *ᵥ v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  have hr : shift P *ᵥ v = z • v - a • w := by
    rw [shift, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hvp, smul_sub]
    unfold a; module
  have hz : star v ⬝ᵥ (shift P *ᵥ v) = z - a * (failure P U s : ℂ) := by
    rw [hr, dotProduct_sub, dotProduct_smul, dotProduct_smul, hv, hw]; simp
  have hR : R *ᵥ (shift P *ᵥ v) = w := by
    rw [Matrix.mulVec_mulVec, shift, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      show R * P = 0 from hp.one_sub_mul_self]
    simp; rfl
  change R *ᵥ ((U.val * shift (outer s.vec) * U.valᴴ * shift P * U.val) *ᵥ s.vec) = _
  rw [transport, ← Matrix.mulVec_mulVec]
  change R *ᵥ ((shift (outer v) * shift P) *ᵥ v) = _
  rw [← Matrix.mulVec_mulVec, shift, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, outerAct, hz, Matrix.mulVec_add, hR, Matrix.mulVec_smul,
    Matrix.mulVec_smul]
  change w + a • ((z - a * (failure P U s : ℂ)) • w) = _
  have he : 1 + a * (z - a * (failure P U s : ℂ)) = z * (failure P U s : ℂ) := by
    rw [mul_sub, ← mul_assoc, ident.1, ident.2.1]; ring
  rw [smul_smul, ← he, add_smul, one_smul]

private lemma cube {d : Type*} [Fintype d] [DecidableEq d] (U : Matrix.unitaryGroup d ℂ)
    (s : Ket d) (P : M d) (hp : IsStarProjection P) :
    failure P (improve U s P hp) s = (failure P U s) ^ 3 := by
  unfold failure at ⊢; rw [amp]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, ident.2.2.2, one_mul,
    Complex.normSq_ofReal, ← Finset.mul_sum]
  change (failure P U s * failure P U s) * failure P U s = (failure P U s) ^ 3; ring

/-- **Exact cubic suppression in one step.** For an arbitrary marked orthogonal projector $P$,
let $w=(I-P)U|s\rangle$ and $\varepsilon=\|w\|^2$. The full unmarked component after the
$\pi/3$ improvement is $e^{i\pi/3}\varepsilon w$, so its squared norm is $\varepsilon^3$.
The statement includes zero initial overlap and initial success with certainty.

Source: L. K. Grover, *Fixed-Point Quantum Search*, Phys. Rev. Lett. 95 (2005), 150501,
[DOI](https://doi.org/10.1103/PhysRevLett.95.150501), read in
[arXiv:quant-ph/0503205v1, §§2–3, pp. 3–4](https://arxiv.org/pdf/quant-ph/0503205v1#page=3).
The explicit vector identity for an arbitrary orthogonal projector is derived here. -/
theorem one_step {d : Type*} [Fintype d] [DecidableEq d] (U : Matrix.unitaryGroup d ℂ)
    (s : Ket d) (P : Matrix d d ℂ) (hp : IsStarProjection P) :
    (1 - P) *ᵥ ((improve U s P hp).val *ᵥ s.vec) =
        (Complex.exp ((↑(Real.pi / 3 : ℝ) : ℂ) * I) * (failure P U s : ℂ)) •
          ((1 - P) *ᵥ (U.val *ᵥ s.vec)) ∧
      failure P (improve U s P hp) s = (failure P U s)^3 := ⟨amp U s P hp, cube U s P hp⟩

/-! ## B. Recursive circuit, oracle cost and exact failure law -/

/-- **Gate expressions for fixed-point search.** The primitive gates are an oracle-free initial
preparation, an oracle-free source shift, and one marked-subspace phase query. Expressions
compose or take the adjoint of any whole subcircuit, without simplifying gates by their values.

Source: L. K. Grover, *Fixed-Point Quantum Search*, Phys. Rev. Lett. 95 (2005), 150501,
[DOI](https://doi.org/10.1103/PhysRevLett.95.150501), read in
[arXiv:quant-ph/0503205v1, §4, (3)–(4), p. 5](https://arxiv.org/pdf/quant-ph/0503205v1#page=5).
This syntax for Grover's recursion is defined here. -/
inductive Circuit where
  /-- The initial oracle-free preparation. -/
  | prep
  /-- The selective phase on the known start state. -/
  | source
  /-- One query to the selective marked-subspace phase. -/
  | marked
  /-- Matrix product; the right-hand circuit acts first. -/
  | mul (left right : Circuit)
  /-- Reverse the circuit and adjoint its gates. -/
  | adj (body : Circuit)

/-- **Unitary evaluation of the search circuit.** Interpret the leaves as $U$, the source
phase, and the marked phase; interpret composition as matrix multiplication and the adjoint
of a subcircuit as its inverse unitary.

Source: L. K. Grover, *Fixed-Point Quantum Search*, Phys. Rev. Lett. 95 (2005), 150501,
[DOI](https://doi.org/10.1103/PhysRevLett.95.150501), read in
[arXiv:quant-ph/0503205v1, §4, (3)–(4), p. 5](https://arxiv.org/pdf/quant-ph/0503205v1#page=5).
This circuit interpretation is defined here. -/
def Circuit.eval {d : Type*} [Fintype d] [DecidableEq d] (U : Matrix.unitaryGroup d ℂ)
    (s : Ket d) (P : Matrix d d ℂ) (hp : IsStarProjection P) : Circuit → Matrix.unitaryGroup d ℂ
  | .prep => U
  | .source => selectivePhase (Matrix.vecMulVec s.vec (star s.vec)) (by exact pureProj s)
  | .marked => selectivePhase P hp
  | .mul l r => l.eval U s P hp * r.eval U s P hp
  | .adj c => (c.eval U s P hp)⁻¹

/-- **Marked-phase query cost.** Count a marked oracle leaf once, even inside an adjointed
subcircuit. Neither initial preparation nor the source phase costs a marked query. This cost
counts the written circuit; it is not a lower bound on equivalent optimized circuits.

Source: L. K. Grover, *Fixed-Point Quantum Search*, Phys. Rev. Lett. 95 (2005), 150501,
[DOI](https://doi.org/10.1103/PhysRevLett.95.150501), read in
[arXiv:quant-ph/0503205v1, §4, (3)–(4), p. 5](https://arxiv.org/pdf/quant-ph/0503205v1#page=5).
This structural query count is defined here. -/
def Circuit.queries : Circuit → ℕ
  | .prep | .source => 0
  | .marked => 1
  | .mul l r => l.queries + r.queries
  | .adj c => c.queries

/-- **Recursive fixed-point circuit.** At depth zero use the initial preparation. At the next
depth use $U_k R_s U_k^* R_t U_k$, where every occurrence of $U_k$ is the preceding circuit.

Source: L. K. Grover, *Fixed-Point Quantum Search*, Phys. Rev. Lett. 95 (2005), 150501,
[DOI](https://doi.org/10.1103/PhysRevLett.95.150501), read in
[arXiv:quant-ph/0503205v1, §4, (3)–(4), p. 5](https://arxiv.org/pdf/quant-ph/0503205v1#page=5). -/
def circuit : ℕ → Circuit
  | 0 => .prep
  | k + 1 => let u := circuit k; .mul (.mul (.mul (.mul u .source) (.adj u)) .marked) u

/-- **Exact query count.** The depth-$k$ circuit uses $q_k=(3^k-1)/2$ marked-phase queries,
counting each inverse query once. Its syntax gives $q_0=0$ and $q_{k+1}=3q_k+1$.

Source: L. K. Grover, *Fixed-Point Quantum Search*, Phys. Rev. Lett. 95 (2005), 150501,
[DOI](https://doi.org/10.1103/PhysRevLett.95.150501), read in
[arXiv:quant-ph/0503205v1, §4, (3)–(4), p. 5](https://arxiv.org/pdf/quant-ph/0503205v1#page=5).
Grover gives the depth and query exponents, citing [13] for the query form (as attributed, not
read). The count of forward and adjoint marked-phase calls is proved here from the recursive
circuit. -/
theorem query_count (k : ℕ) : (circuit 0).queries = 0 ∧
    (circuit (k + 1)).queries = 3 * (circuit k).queries + 1 ∧
    2 * (circuit k).queries + 1 = 3^k ∧ (circuit k).queries = (3^k - 1)/2 := by
  have next (j : ℕ) : (circuit (j + 1)).queries = 3 * (circuit j).queries + 1 := by
    simp only [circuit, Circuit.queries]; omega
  have eq (j : ℕ) : 2 * (circuit j).queries + 1 = 3^j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [next, pow_succ, ← ih]; omega
  exact ⟨rfl, next k, eq k, by rw [← eq k]; omega⟩

/-- **Depth and query forms of the failure law.** For initial failure probability
$\varepsilon$, the depth-$k$ recursive unitary has failure probability $\varepsilon^{3^k}$.
Equivalently this is $\varepsilon^{2q_k+1}$ for the circuit's own query count $q_k$.
At depth zero the initial preparation is used unchanged.

Source: L. K. Grover, *Fixed-Point Quantum Search*, Phys. Rev. Lett. 95 (2005), 150501,
[DOI](https://doi.org/10.1103/PhysRevLett.95.150501), read in
[arXiv:quant-ph/0503205v1, §4, (3)–(4), p. 5](https://arxiv.org/pdf/quant-ph/0503205v1#page=5).
Grover gives the depth and query exponents, citing [13] for the query form (as attributed, not
read). The count of forward and adjoint marked-phase calls is proved here from the recursive
circuit.
The operator formulation for arbitrary marked subspaces is proved here. -/
theorem recursive_failure {d : Type*} [Fintype d] [DecidableEq d] (U : Matrix.unitaryGroup d ℂ)
    (s : Ket d) (P : Matrix d d ℂ) (hp : IsStarProjection P) (k : ℕ) :
    let Uₖ := (circuit k).eval U s P hp
    (circuit (k + 1)).eval U s P hp = improve Uₖ s P hp ∧
      failure P Uₖ s = (failure P U s)^(3^k) ∧
      failure P Uₖ s = (failure P U s)^(2 * (circuit k).queries + 1) := by
  have he (j : ℕ) : failure P ((circuit j).eval U s P hp) s = (failure P U s)^(3^j) := by
    induction j with
    | zero => simp only [circuit, Circuit.eval, pow_zero, pow_one]
    | succ j ih =>
      change failure P (improve ((circuit j).eval U s P hp) s P hp) s = _
      rw [(one_step _ s P hp).2, ih, pow_succ 3 j, pow_mul]
  exact ⟨rfl, he k, (query_count k).2.2.1.symm ▸ he k⟩

/-- **Convergence without overshooting.** If the initial failure probability is below one,
the failure probabilities of the recursive circuits are nonincreasing in depth and tend to zero.
The strict hypothesis excludes an initial state with no marked component, which the cubic law
leaves unsuccessful at every depth.

Source: L. K. Grover, *Fixed-Point Quantum Search*, Phys. Rev. Lett. 95 (2005), 150501,
[DOI](https://doi.org/10.1103/PhysRevLett.95.150501), read in
[arXiv:quant-ph/0503205v1, §4 and §4.1, pp. 5–6](https://arxiv.org/pdf/quant-ph/0503205v1#page=5).
The limit formulation is derived here. -/
lemma fixed_point_limit {d : Type*} [Fintype d] [DecidableEq d] (U : Matrix.unitaryGroup d ℂ)
    (s : Ket d) (P : Matrix d d ℂ) (hp : IsStarProjection P) (hε : failure P U s < 1) :
    let e := fun k ↦ failure P ((circuit k).eval U s P hp) s
    Antitone e ∧ Filter.Tendsto e Filter.atTop (nhds 0) := by
  have hn : 0 ≤ failure P U s := sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have he (j : ℕ) := (recursive_failure U s P hp j).2.1
  dsimp only; simp_rw [he]
  refine ⟨fun i j h ↦ pow_le_pow_of_le_one hn hε.le (Nat.pow_le_pow_right (by decide) h), ?_⟩
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one hn hε).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (3 : ℕ)))

end FixedPointSearch
