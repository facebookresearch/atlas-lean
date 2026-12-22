/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Channels
public import Physlib.Relativity.PauliMatrices.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Gisin's elegant Bell inequality

## i. Overview

Alice has three binary measurements and Bob has four. A signed sum of twelve correlations
has local maximum $6$ and quantum maximum $4\sqrt{3}$. A Bell pair attains the latter with
Pauli measurements for Alice and tetrahedral measurements for Bob.

## ii. Key results

* `ElegantBell.local_maximum` treats arbitrary shared distributions on local response tables.
* `ElegantBell.quantum_bound` applies to any normalized positive state functional and
  cross-party commuting self-adjoint involutions, without dimension restrictions.
* `ElegantBell.quantum_maximum` gives the attained maximum over finite-dimensional tensor-product
  experiments and the twelve correlations of the two-qubit realization.

## iii. Table of contents

* A. The correlation expression and the local bound
* B. The dimension-free quantum bound
* C. The Bell pair and the matching measurements

## iv. References

O. Andersson, P. Badziąg, I. Bengtsson, I. Dumitru and A. Cabello, *Self-testing properties of
Gisin's elegant Bell inequality*, Physical Review A 96 (2017), 032119,
[DOI](https://doi.org/10.1103/PhysRevA.96.032119), read in arXiv:1706.02130v2, (1), p. 1;
(4)–(7) and Fig. 1, p. 2; (20a)–(20d) and the following square identity, p. 4. They credit
the inequality to N. Gisin [5] and the maximum quantum value to A. Acín, S. Pironio, T. Vértesi
and P. Wittek [6]; neither earlier work was consulted here.
-/

@[expose] public section

noncomputable section

open Matrix Complex HermitianMat PauliMatrix Real
open scoped Matrix ComplexOrder Kronecker

namespace ElegantBell

/-! ## A. The correlation expression and the local bound -/

/-- **Gisin's elegant Bell expression.** For the three-by-four table of correlations $E_{ij}$,
sum its entries with rows of signs $(+,+,-,-)$, $(+,-,+,-)$ and $(+,-,-,+)$, in that order.
The expression also applies to operator products before taking expectations.

Source: O. Andersson, P. Badziąg, I. Bengtsson, I. Dumitru and A. Cabello, *Self-testing
properties of Gisin's elegant Bell inequality*, Physical Review A 96 (2017), 032119,
[DOI](https://doi.org/10.1103/PhysRevA.96.032119), read in
[arXiv:1706.02130v2, (1), p. 1, and (7), p. 2](https://arxiv.org/pdf/1706.02130v2#page=1).
The authors attribute the inequality to Gisin [5], not consulted here. -/
def expression {R : Type*} [AddCommGroup R] (e : Fin 3 → Fin 4 → R) :=
  e 0 0 + e 0 1 - e 0 2 - e 0 3 + e 1 0 - e 1 1 + e 1 2 - e 1 3 +
    e 2 0 - e 2 1 - e 2 2 + e 2 3

private def column {R : Type*} [AddCommGroup R] (a : Fin 3 → R) : Fin 4 → R :=
  ![a 0 + a 1 + a 2, a 0 - a 1 - a 2, -a 0 + a 1 - a 2, -a 0 - a 1 + a 2]

private lemma column_sum {R : Type*} [Ring R] (a : Fin 3 → R) (b : Fin 4 → R) :
    ∑ j, column a j * b j = expression (fun i j ↦ a i * b j) := by
  simp [Fin.sum_univ_four, column, expression, add_mul, sub_mul]; abel

private def sign (b : Bool) : ℝ := if b then -1 else 1
private abbrev Strategy := (Fin 3 → Bool) × (Fin 4 → Bool)
private def localValue (v : Strategy) := expression fun i j ↦ sign (v.1 i) * sign (v.2 j)

private lemma local_bound (v : Strategy) : localValue v ≤ 6 := by
  unfold localValue; rw [← column_sum]
  have one (j : Fin 4) : column (fun i ↦ sign (v.1 i)) j * sign (v.2 j) ≤
      |column (fun i ↦ sign (v.1 i)) j| := by
    cases v.2 j <;> simp [sign, neg_le_abs, le_abs_self]
  apply (Finset.sum_le_sum (fun j _ ↦ one j)).trans
  simp only [Fin.sum_univ_four, column]
  cases v.1 0 <;> cases v.1 1 <;> cases v.1 2 <;> norm_num [sign]

private def localWitness : Strategy := (fun _ ↦ false, fun j ↦ j != 0)

/-- **Local maximum for Gisin's elegant Bell inequality.** A local model is a joint distribution
on a three-entry table of Alice's signs and a four-entry table of Bob's signs. Their outputs use
only their own settings. The largest expected value of the elegant Bell expression is six,
attained with Alice always returning $+1$ and Bob returning $(+1,-1,-1,-1)$.

Source: O. Andersson, P. Badziąg, I. Bengtsson, I. Dumitru and A. Cabello, *Self-testing
properties of Gisin's elegant Bell inequality*, Physical Review A 96 (2017), 032119,
[DOI](https://doi.org/10.1103/PhysRevA.96.032119), read in
[arXiv:1706.02130v2, (1), p. 1](https://arxiv.org/pdf/1706.02130v2#page=1), for Gisin's
inequality and local bound [5], not consulted in the original. The maximum over distributions
and the attaining assignment are proved here. -/
theorem local_maximum :
    IsGreatest (Set.range fun p : ProbDistribution ((Fin 3 → Bool) × (Fin 4 → Bool)) ↦
      ∑ v, (p v : ℝ) * expression (fun i j ↦ (if v.1 i then -1 else 1 : ℝ) *
        (if v.2 j then -1 else 1 : ℝ))) 6 := by
  change IsGreatest (Set.range fun p : ProbDistribution Strategy ↦ ∑ v, (p v : ℝ) * localValue v) 6
  refine ⟨⟨ProbDistribution.constant localWitness, ?_⟩, ?_⟩
  · change ∑ v, _ * localValue v = _; rw [Finset.sum_eq_single localWitness]
    · norm_num [ProbDistribution.constant, localWitness, localValue, expression, sign]
    · intro b _ h; simp [ProbDistribution.constant, Ne.symm h]
    · simp
  · rintro _ ⟨p, rfl⟩
    calc
      _ ≤ ∑ v, (p v : ℝ) * 6 := Finset.sum_le_sum fun v _ ↦
        mul_le_mul_of_nonneg_left (local_bound v) Prob.zero_le_coe
      _ = 6 := by rw [← Finset.sum_mul, p.normalized, one_mul]

/-! ## B. The dimension-free quantum bound -/

/-- **Commuting-operator bound for Gisin's elegant Bell inequality.** Let Alice's three and
Bob's four observables be self-adjoint involutions in a real star algebra, with every Alice
observable commuting with every Bob observable. In every normalized real-linear functional
nonnegative on $X^*X$, the elegant Bell expression is at most $4\sqrt{3}$. No finite dimension,
purity, or commutation within one party is assumed.

Source: O. Andersson, P. Badziąg, I. Bengtsson, I. Dumitru and A. Cabello, *Self-testing
properties of Gisin's elegant Bell inequality*, Physical Review A 96 (2017), 032119,
[DOI](https://doi.org/10.1103/PhysRevA.96.032119), read in
[arXiv:1706.02130v2, §III, (7), p. 2](https://arxiv.org/pdf/1706.02130v2#page=2) and
[§V, (20) and the following identity, p. 4](https://arxiv.org/pdf/1706.02130v2#page=4).
The inequality is credited to Gisin [5] and the sharp quantum bound to Acín, Pironio, Vértesi
and Wittek [6], neither consulted here. The star-algebra formulation is proved here. -/
theorem quantum_bound {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]
    (ω : R →ₗ[ℝ] ℝ) (h1 : ω 1 = 1) (hp : ∀ X, 0 ≤ ω (star X * X))
    (a : Fin 3 → R) (b : Fin 4 → R) (ha : ∀ i, IsSelfAdjoint (a i) ∧ a i * a i = 1)
    (hb : ∀ j, IsSelfAdjoint (b j) ∧ b j * b j = 1) (hc : ∀ i j, Commute (a i) (b j)) :
    expression (fun i j ↦ ω (a i * b j)) ≤ 4 * √3 := by
  let r := √3
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr2 : r*r = 3 := Real.mul_self_sqrt (by norm_num)
  have hsa (j : Fin 4) : star (column a j) = column a j := by
    fin_cases j <;> simp [column, fun i ↦ (ha i).1.star_eq]
  have commute (j : Fin 4) : b j * column a j = column a j * b j := by
    fin_cases j <;> simp [column, add_mul, sub_mul, mul_add, mul_sub, fun i j ↦ (hc i j).eq]
  have sumSq : ∑ j, column a j * column a j = (12 : ℕ) • (1 : R) := by
    have he : ∑ j, column a j * column a j = (4 : ℕ) • (a 0*a 0 + a 1*a 1 + a 2*a 2) := by
      simp only [Fin.sum_univ_four, column]; dsimp; noncomm_ring
    rw [he, (ha 0).2, (ha 1).2, (ha 2).2]; module
  let D (j : Fin 4) := column a j - r • b j
  have sq (j) : star (D j) * D j = column a j * column a j - (2*r) • (column a j * b j) +
      (r*r) • 1 := by
    simp only [D, star_sub, star_smul, star_trivial, hsa, (hb j).1.star_eq, sub_mul, mul_sub,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, (hb j).2, commute]; module
  have hh := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) ↦ hp (D j))
  simp_rw [sq, hr2, map_add, map_sub, map_smul, smul_eq_mul, h1, mul_one] at hh
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, sumSq, map_nsmul, h1,
    ← Finset.mul_sum, ← map_sum, column_sum] at hh
  simp only [expression, map_add, map_sub] at hh ⊢; norm_num at hh
  nlinarith [mul_pos hr (show (0 : ℝ) < 1 by norm_num)]

/-! ## C. The Bell pair and the matching measurements -/

private abbrev Q := Fin 2
private abbrev H (d : Type*) := HermitianMat d ℂ
private abbrev M (d : Type*) := Matrix d d ℂ
private def coefficient : Fin 3 → Fin 4 → ℝ := ![![1,1,-1,-1], ![1,-1,1,-1], ![1,-1,-1,1]]

/-- **Alice's observables for Gisin's elegant Bell inequality.** Alice measures $Z,X,Y$, in
that order, on the first qubit of the Bell pair.

Source: O. Andersson, P. Badziąg, I. Bengtsson, I. Dumitru and A. Cabello, *Self-testing
properties of Gisin's elegant Bell inequality*, Physical Review A 96 (2017), 032119,
[DOI](https://doi.org/10.1103/PhysRevA.96.032119), read in
[arXiv:1706.02130v2, (4)–(5), p. 2](https://arxiv.org/pdf/1706.02130v2#page=2). -/
def alicePauli (i : Fin 3) : HermitianMat (Fin 2) ℂ :=
  ⟨pauliMatrix (.inr (![2,0,1] i)), pauliMatrix_selfAdjoint _⟩

private def direction (j : Fin 4) (k : Fin 3) :=
  ![coefficient 1 j, -coefficient 2 j, coefficient 0 j] k / √3

private lemma direction_unit (j : Fin 4) : direction j ⬝ᵥ direction j = 1 := by
  have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3); have hpos : 0 < √3 := by positivity
  fin_cases j <;> simp [direction, coefficient, dotProduct, Fin.sum_univ_three] <;>
    field_simp <;> nlinarith

private lemma vector_hermitian (v : Fin 3 → ℝ) : (vectorMatrix v).IsHermitian := by
  unfold Matrix.IsHermitian vectorMatrix; simp [Matrix.conjTranspose_sum, pauliMatrix_selfAdjoint]

/-- **Bob's tetrahedral observables for Gisin's elegant Bell inequality.** In the fixed Pauli
basis these are $(Z+X-Y)/\sqrt{3}$, $(Z-X+Y)/\sqrt{3}$, $(-Z+X+Y)/\sqrt{3}$ and
$(-Z-X-Y)/\sqrt{3}$, acting on the second qubit.

Source: O. Andersson, P. Badziąg, I. Bengtsson, I. Dumitru and A. Cabello, *Self-testing
properties of Gisin's elegant Bell inequality*, Physical Review A 96 (2017), 032119,
[DOI](https://doi.org/10.1103/PhysRevA.96.032119), read in
[arXiv:1706.02130v2, (6a)–(6b) and Fig. 1, p. 2](https://arxiv.org/pdf/1706.02130v2#page=2). -/
def bobTetrahedron (j : Fin 4) : HermitianMat (Fin 2) ℂ :=
  let c : Fin 3 → Fin 4 → ℝ := ![![1,1,-1,-1], ![1,-1,1,-1], ![1,-1,-1,1]]
  ⟨vectorMatrix (fun k ↦ ![c 1 j, -c 2 j, c 0 j] k / √3), by exact vector_hermitian _⟩

private lemma alice_sq (i : Fin 3) : (alicePauli i).mat * (alicePauli i).mat = 1 :=
  pauliMatrix_mul_self _

private lemma bob_sq (j : Fin 4) : (bobTetrahedron j).mat * (bobTetrahedron j).mat = 1 := by
  have h := vectorMatrix_anticommutator (direction j) (direction j)
  rw [direction_unit] at h
  change vectorMatrix (direction j) * vectorMatrix (direction j) = _
  apply Matrix.ext; intro a b; have he := congrArg (fun C : M Q ↦ C a b) h
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at he
  norm_num only [mul_one, Complex.ofReal_ofNat] at he
  linear_combination (1/2 : ℂ) * he

private def bell := MState.pure (Ket.MES Q)

private lemma bell_entry (a b c d : Q) : bell.m (a,b) (c,d) =
    (if a = b then 1 else 0) * (if c = d then 1 else 0) / (2 : ℂ) := by
  unfold bell; rw [MState.pure_apply]; simp [Ket.MES, Ket.apply, apply_ite]
  split_ifs <;> simp_all [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt]

private lemma pair (A B : H Q) :
    bell.exp_val (A.kronecker B) = ((A.matᵀ * B.mat).trace / 2).re := by
  unfold MState.exp_val; rw [HermitianMat.inner_eq_re_trace]
  change (bell.m * (A.mat ⊗ₖ B.mat)).trace.re = _
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.kronecker_apply, bell_entry, Matrix.transpose_apply]
  norm_num; ring

private lemma correlations (i : Fin 3) (j : Fin 4) :
    bell.exp_val ((alicePauli i).kronecker (bobTetrahedron j)) = coefficient i j / √3 := by
  rw [pair]
  change (((pauliMatrix (.inr (![2,0,1] i)))ᵀ * vectorMatrix (direction j)).trace / 2).re = _
  have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3); have hpos : 0 < √3 := by positivity
  have hi : (√3)⁻¹ = √3/3 := by field_simp; nlinarith
  fin_cases i <;> fin_cases j <;>
    simp [coefficient, pauliMatrix, vectorMatrix, direction, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im, smul_eq_mul,
      div_eq_mul_inv, hi] <;> ring

variable {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]

private def experiment (ρ : MState (d × e)) (a : Fin 3 → H d) (b : Fin 4 → H e) :=
  expression (fun i j ↦ ρ.exp_val ((a i).kronecker (b j)))

private lemma attain : experiment bell alicePauli bobTetrahedron = 4 * √3 := by
  unfold experiment expression; simp_rw [correlations]; norm_num [coefficient]
  have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3); have hpos : 0 < √3 := by positivity
  field_simp; nlinarith

private def evaluate (ρ : MState d) : M d →ₗ[ℝ] ℝ where
  toFun C := (ρ.m * C).trace.re
  map_add' A B := by simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' r A := by simp [Matrix.trace_smul, Complex.real_smul, smul_eq_mul]

private lemma positive (ρ : MState d) (X : M d) : 0 ≤ evaluate ρ (star X * X) := by
  have h := Matrix.posSemidef_conjTranspose_mul_self X; let B : H d := ⟨Xᴴ*X, h.1⟩
  have hB : 0 ≤ B := HermitianMat.zero_le_iff.mpr h
  have he := ρ.exp_val_nonneg hB
  unfold MState.exp_val at he; rw [HermitianMat.inner_eq_re_trace] at he; exact he

private lemma tensor_bound (ρ : MState (d × e)) (a : Fin 3 → H d) (b : Fin 4 → H e)
    (ha : ∀ i, (a i).mat * (a i).mat = 1) (hb : ∀ j, (b j).mat * (b j).mat = 1) :
    experiment ρ a b ≤ 4 * √3 := by
  let A i := (a i).mat ⊗ₖ (1 : M e)
  let B j := (1 : M d) ⊗ₖ (b j).mat
  have hA (i) : IsSelfAdjoint (A i) ∧ A i * A i = 1 := by
    refine ⟨Matrix.kroneckerMap_IsHermitian (a i).H Matrix.isHermitian_one, ?_⟩
    simp [A, ← Matrix.mul_kronecker_mul, ha]
  have hB (j) : IsSelfAdjoint (B j) ∧ B j * B j = 1 := by
    refine ⟨Matrix.kroneckerMap_IsHermitian Matrix.isHermitian_one (b j).H, ?_⟩
    simp [B, ← Matrix.mul_kronecker_mul, hb]
  have hAB (i j) : Commute (A i) (B j) := by
    change A i * B j = B j * A i; simp [A, B, ← Matrix.mul_kronecker_mul]
  have h1 : evaluate ρ 1 = 1 := by change (ρ.m * 1).trace.re = 1; rw [mul_one, ρ.tr']; rfl
  have h := quantum_bound (evaluate ρ) h1 (positive ρ) A B hA hB hAB
  have eq (i j) : evaluate ρ (A i * B j) = ρ.exp_val ((a i).kronecker (b j)) := by
    simp only [A, B, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
    exact (HermitianMat.inner_eq_re_trace ρ.M ((a i).kronecker (b j))).symm
  simp_rw [eq] at h; exact h

/-- **Quantum maximum for Gisin's elegant Bell inequality.** The largest elegant Bell value over
all finite-dimensional bipartite density states and local self-adjoint involutions is
$4\sqrt{3}$. A two-qubit Bell pair with Alice's Pauli and Bob's tetrahedral observables attains
it. Every individual correlation is the sign of its Bell coefficient divided by $\sqrt{3}$.

Source: O. Andersson, P. Badziąg, I. Bengtsson, I. Dumitru and A. Cabello, *Self-testing
properties of Gisin's elegant Bell inequality*, Physical Review A 96 (2017), 032119,
[DOI](https://doi.org/10.1103/PhysRevA.96.032119), read in
[arXiv:1706.02130v2, §III, (4)–(7), p. 2](https://arxiv.org/pdf/1706.02130v2#page=2).
The authors give the Bell-pair realization and credit the inequality to Gisin [5] and its
maximum quantum value to Acín et al. [6], neither consulted here. No self-testing conclusion
is asserted. -/
theorem quantum_maximum :
    IsGreatest {s : ℝ | ∃ n m : ℕ, ∃ ρ : MState (Fin n × Fin m),
      ∃ a : Fin 3 → HermitianMat (Fin n) ℂ, ∃ b : Fin 4 → HermitianMat (Fin m) ℂ,
      (∀ i, (a i).mat * (a i).mat = 1) ∧ (∀ j, (b j).mat * (b j).mat = 1) ∧
        s = expression (fun i j ↦ ρ.exp_val ((a i).kronecker (b j)))} (4 * √3) ∧
    (∀ i, (alicePauli i).mat * (alicePauli i).mat = 1) ∧
    (∀ j, (bobTetrahedron j).mat * (bobTetrahedron j).mat = 1) ∧
    (∀ i j, (MState.pure (Ket.MES (Fin 2))).exp_val ((alicePauli i).kronecker (bobTetrahedron j)) =
      (![![1,1,-1,-1], ![1,-1,1,-1], ![1,-1,-1,1]] i j : ℝ) / √3) := by
  refine ⟨⟨⟨2, 2, bell, alicePauli, bobTetrahedron, alice_sq, bob_sq, attain.symm⟩, ?_⟩,
    alice_sq, bob_sq, correlations⟩
  rintro _ ⟨n, m, ρ, a, b, ha, hb, rfl⟩; exact tensor_bound ρ a b ha hb

end ElegantBell
