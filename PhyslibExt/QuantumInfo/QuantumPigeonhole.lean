/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Pure.Braket
public import QuantumInfo.ClassicalInfo.Distribution
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# The quantum pigeonhole effect under two different measurements

Pre- and postselection make a binary pair test differ from the same question read off a joint test.

## i. Overview

For $N>M\ge2$, every assignment of the particles to the boxes has a collision. Nevertheless,
fix a pair and measure *only* whether its two labels coincide. From a uniform product input
and a product postselection with one-box amplitudes $e^{i\pi k/M}/\sqrt M$, the conditional
probability of a collision in this test is zero. The common-box amplitude contains
$\sum_{k=0}^{M-1}z^{2k}=0$ for $z=e^{-i\pi/M}$, while the unmeasured overlap is
$(M^{-1}\sum_k z^k)^N\ne0$. The denominator in the conditional law is strictly positive.

For three particles in two boxes the states are $|+\rangle^{\otimes3}$ and
$|+i\rangle^{\otimes3}$. Measuring all three pair parities together produces four possible
patterns: all three pairs equal, or just one pair equal. Each pattern has conditional
probability $1/4$. Thus a fixed pair is equal with probability $1/2$ *in this measurement*,
not zero. Refining a projector splits an amplitude before taking squared moduli; the two
experiments do not give a contradiction to the ordinary pigeonhole principle.

## ii. Key results

* `Pigeonhole.fiber_measurement` proves the partition projectors form a projective measurement.
* `Pigeonhole.binary_exclusion` gives the zero conditional collision probability for any pair.
* `Pigeonhole.pair_parity` identifies the binary projectors with $(I\pm Z_i Z_j)/2$.
* `Pigeonhole.joint_projectors` identifies the simultaneous pair-parity measurement.
* `Pigeonhole.joint_probabilities` calculates its four conditional probabilities.

## iii. Table of contents

* A. Projective measurements and the conditional law
* B. A binary pair test with many boxes
* C. Measuring three parities together

## iv. References

Y. Aharonov, F. Colombo, S. Popescu, I. Sabadini, D. C. Struppa and J. Tollaksen,
*Quantum violation of the pigeonhole principle and the nature of quantum correlations*,
Proc. Natl. Acad. Sci. USA 113 (2016), no. 3, 532–535,
[DOI](https://doi.org/10.1073/pnas.1522411112), read in
[arXiv:1407.3194v1](https://arxiv.org/pdf/1407.3194v1), titled *The quantum pigeonhole
principle and the nature of quantum correlations*: (1)–(7), pp. 1–2; (8)–(9), p. 2;
(13)–(16), p. 3; (17)–(22), pp. 5–6. The conditional rule is their (13), p. 3, which they credit
to Y. Aharonov, P. Bergmann and J. Lebowitz (their reference [4]). The explicit joint-parity
probabilities are derived here.
-/

@[expose] public section

noncomputable section

open Matrix Complex Finset
open scoped Matrix ComplexOrder

namespace Pigeonhole

/-! ## A. Projective measurements and the conditional law -/

/-- **Projector for a recorded outcome.** For a function $f$ of the computational basis
label, the projector for outcome $k$ is diagonal with entry one at labels $s$ satisfying
$f(s)=k$ and zero elsewhere. It retains coherence between basis states in the same fiber.

Source: Y. Aharonov, F. Colombo, S. Popescu, I. Sabadini, D. C. Struppa and J. Tollaksen,
*Quantum violation of the pigeonhole principle and the nature of quantum correlations*,
Proc. Natl. Acad. Sci. USA 113 (2016), no. 3, 532–535,
[DOI](https://doi.org/10.1073/pnas.1522411112), read in
[arXiv:1407.3194v1, (4)–(7), pp. 1–2](https://arxiv.org/pdf/1407.3194v1#page=1).
The finite partition formulation is defined here. -/
def fiberProjector {d o : Type*} [DecidableEq d] [DecidableEq o] (f : d → o) (k : o) :
    Matrix d d ℂ :=
  diagonal fun x ↦ if f x = k then 1 else 0

/-- **Projective measurement of a partition.** The fiber projectors of an outcome function
on a finite basis are Hermitian and idempotent. Distinct outcomes have orthogonal ranges,
and the sum over a finite outcome type is the identity. An empty fiber gives the zero projector.

Source: Y. Aharonov, F. Colombo, S. Popescu, I. Sabadini, D. C. Struppa and J. Tollaksen,
*Quantum violation of the pigeonhole principle and the nature of quantum correlations*,
Proc. Natl. Acad. Sci. USA 113 (2016), no. 3, 532–535,
[DOI](https://doi.org/10.1073/pnas.1522411112), read in
[arXiv:1407.3194v1, (4)–(7), pp. 1–2](https://arxiv.org/pdf/1407.3194v1#page=1).
The general partition identities are proved here. -/
lemma fiber_measurement {d o : Type*} [Fintype d] [DecidableEq d] [DecidableEq o] [Fintype o]
    (f : d → o) :
    (∀ k, (fiberProjector f k).IsHermitian ∧
      fiberProjector f k * fiberProjector f k = fiberProjector f k) ∧
      (∀ k l, k ≠ l → fiberProjector f k * fiberProjector f l = 0) ∧
      ∑ k, fiberProjector f k = 1 := by
  constructor
  · intro k; constructor
    · change (fiberProjector f k)ᴴ = fiberProjector f k
      rw [fiberProjector, Matrix.diagonal_conjTranspose]; congr 1
      funext i; split <;> simp_all
    · rw [fiberProjector, Matrix.diagonal_mul_diagonal]; congr 1; funext i; split <;> simp_all
  constructor
  · intro k l hn; rw [fiberProjector, fiberProjector, Matrix.diagonal_mul_diagonal]; ext i j
    by_cases e : i = j <;> simp [e]; grind
  · ext i j
    simp [fiberProjector, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply,
      Finset.sum_ite_irrel]

/-- **Postselected transition amplitude.** Given normalized initial and final kets
$|x\rangle,|y\rangle$ and an intermediate outcome projector $P$, its branch amplitude is
$\langle y|P|x\rangle$. The squared modulus is the joint weight before conditioning.

Source: Y. Aharonov, F. Colombo, S. Popescu, I. Sabadini, D. C. Struppa and J. Tollaksen,
*Quantum violation of the pigeonhole principle and the nature of quantum correlations*,
Proc. Natl. Acad. Sci. USA 113 (2016), no. 3, 532–535,
[DOI](https://doi.org/10.1073/pnas.1522411112), read in
[arXiv:1407.3194v1, (13)–(16), p. 3](https://arxiv.org/pdf/1407.3194v1#page=3). -/
def transition {d : Type*} [Fintype d] (x y : Ket d) (P : Matrix d d ℂ) :=
  star y.vec ⬝ᵥ (P *ᵥ x.vec)

/-- **Total postselection weight.** For finite intermediate projective outcomes, sum the
squared moduli of their transition amplitudes. This is the normalization for the specified
measurement; resolving a degenerate outcome can change the normalization.

Source: Y. Aharonov, F. Colombo, S. Popescu, I. Sabadini, D. C. Struppa and J. Tollaksen,
*Quantum violation of the pigeonhole principle and the nature of quantum correlations*,
Proc. Natl. Acad. Sci. USA 113 (2016), no. 3, 532–535,
[DOI](https://doi.org/10.1073/pnas.1522411112), read in
[arXiv:1407.3194v1, (13)–(16), p. 3](https://arxiv.org/pdf/1407.3194v1#page=3). -/
def totalWeight {d o : Type*} [Fintype d] [Fintype o] (x y : Ket d) (P : o → Matrix d d ℂ) :=
  ∑ k, Complex.normSq (transition x y (P k))

/-- **Conditional law of the intermediate outcome.** For a finite projective measurement
$\{P_k\}$ between pure preselection $x$ and postselection $y$, normalize the joint weights
$|\langle y|P_k|x\rangle|^2$. A positive total weight is required. The formula normalizes an
arbitrary matrix family as well; its projective-measurement interpretation assumes projectors.

Source: Y. Aharonov, F. Colombo, S. Popescu, I. Sabadini, D. C. Struppa and J. Tollaksen,
*Quantum violation of the pigeonhole principle and the nature of quantum correlations*,
Proc. Natl. Acad. Sci. USA 113 (2016), no. 3, 532–535,
[DOI](https://doi.org/10.1073/pnas.1522411112), read in
[arXiv:1407.3194v1, (13)–(16), p. 3](https://arxiv.org/pdf/1407.3194v1#page=3).
The conditional rule is their (13), p. 3, which they credit to Aharonov, Bergmann and Lebowitz
(their reference [4]). -/
def conditionalLaw {d o : Type*} [Fintype d] [Fintype o] (x y : Ket d) (P : o → Matrix d d ℂ)
    (h : 0 < totalWeight x y P) : ProbDistribution o :=
  ProbDistribution.mk' (fun k ↦ Complex.normSq (transition x y (P k)) / totalWeight x y P)
    (fun _ ↦ div_nonneg (Complex.normSq_nonneg _) h.le)
    (by rw [← sum_div]; exact div_self h.ne')

/-- **Aharonov–Bergmann–Lebowitz rule.** For preselected and postselected pure states,
the conditional probability of a projective outcome is $|\langle y|P_k|x\rangle|^2/D$, where
$D$ sums those squared moduli over all intermediate outcomes. When $D>0$ the probabilities
sum to one. No conditional law is assigned by this formula when $D=0$.

Source: Y. Aharonov, F. Colombo, S. Popescu, I. Sabadini, D. C. Struppa and J. Tollaksen,
*Quantum violation of the pigeonhole principle and the nature of quantum correlations*,
Proc. Natl. Acad. Sci. USA 113 (2016), no. 3, 532–535,
[DOI](https://doi.org/10.1073/pnas.1522411112), read in
[arXiv:1407.3194v1, (13)–(16), p. 3](https://arxiv.org/pdf/1407.3194v1#page=3).
The conditional rule is their (13), p. 3, which they credit to Aharonov, Bergmann and Lebowitz
(their reference [4]). -/
theorem abl_rule {d o : Type*} [Fintype d] [Fintype o] (x y : Ket d) (P : o → Matrix d d ℂ)
    (h : 0 < totalWeight x y P) :
    (∀ k, (conditionalLaw x y P h k : ℝ) =
      Complex.normSq (transition x y (P k)) / totalWeight x y P) ∧
    ∑ k, (conditionalLaw x y P h k : ℝ) = 1 := ⟨fun _ ↦ rfl, (conditionalLaw x y P h).normalized⟩

private lemma fiber {d o : Type*} [Fintype d] [DecidableEq d] [DecidableEq o]
    (x y : Ket d) (f : d → o) (k : o) :
    transition x y (fiberProjector f k) = ∑ a, if f a = k then star (y a) * x a else 0 := by
  simp [transition, fiberProjector, dotProduct, Matrix.mulVec_diagonal, Ket.apply, mul_ite, ite_mul]

/-! ## B. A binary pair test with many boxes -/

private lemma isolate {n : ℕ} (i j : Fin n) (hij : i ≠ j) (f : Fin n → ℂ) :
    ∏ k, f k = (∏ k ∈ (univ.erase i).erase j, f k) * f j * f i := by
  rw [prod_erase_mul _ _ (mem_erase.mpr ⟨hij.symm, mem_univ _⟩),
    prod_erase_mul _ _ (mem_univ _)]

/-- One-site transition weight restricted to a fixed box at two distinguished sites. -/
private def pin {n m : ℕ} (i j : Fin n) (b : Fin m) (w : Fin m → ℂ) (k : Fin n)
    (u : Fin m) :=
  if k = i ∨ k = j then (if u = b then w u else 0) else w u

private lemma rest {n : ℕ} (i j : Fin n) {k : Fin n} (hk : k ∈ (univ.erase i).erase j) :
    ¬ (k = i ∨ k = j) := by
  simpa [mem_erase] using
    And.intro (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1

private lemma both {n m : ℕ} (i j : Fin n) (hij : i ≠ j) (b : Fin m) (w : Fin m → ℂ)
    (x : Fin n → Fin m) :
    (∏ k, pin i j b w k (x k)) = if x i = b ∧ x j = b then ∏ k, w (x k) else 0 := by
  rw [isolate i j hij, isolate i j hij (fun k ↦ w (x k))]
  have e :
    (∏ k ∈ (univ.erase i).erase j, pin i j b w k (x k)) =
      ∏ k ∈ (univ.erase i).erase j, w (x k) :=
    prod_congr rfl fun k hk ↦ by simp [pin, rest i j hk]
  rw [e]; simp [pin]; split_ifs <;> simp_all

private lemma singleSum {n m : ℕ} (i j : Fin n) (hij : i ≠ j) (b : Fin m)
    (w : Fin m → ℂ) :
    (∑ x : Fin n → Fin m, if x i = b ∧ x j = b then ∏ k, w (x k) else 0) =
      (∑ u, w u) ^ (n - 2) * w b ^ 2 := by
  simp_rw [← both i j hij]; rw [← Fintype.prod_sum, isolate i j hij]
  have e :
    (∏ k ∈ (univ.erase i).erase j, ∑ u, pin i j b w k u) = (∑ u, w u) ^ (n - 2) := by
    calc
      _ = ∏ _k ∈ (univ.erase i).erase j, ∑ u, w u :=
        prod_congr rfl fun k hk ↦ by simp [pin, rest i j hk]
      _ = _ := by
        rw [prod_const, card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ _⟩),
          card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
        rfl
  rw [e]; simp [pin, pow_two, mul_assoc]

private lemma together {n m : ℕ} (i j : Fin n) (hij : i ≠ j) (w : Fin m → ℂ) :
    (∑ x : Fin n → Fin m, if x i = x j then ∏ k, w (x k) else 0) =
      (∑ u, w u) ^ (n - 2) * ∑ b, w b ^ 2 := by
  rw [Finset.mul_sum]; simp_rw [← singleSum i j hij]; rw [sum_comm]
  apply sum_congr rfl; intro x _; by_cases h : x i = x j
  · simp [h]
  · simp [h, show ∀ b, ¬ (x i = b ∧ x j = b) from fun b ⟨h₁, h₂⟩ ↦ h (h₁.trans h₂.symm)]

/-- Phase ratio in the conjugate final amplitudes for zero-based box labels. -/
private def root (m : ℕ) : ℂ :=
  exp (-((Real.pi : ℂ) * I / m))

private lemma rn (m : ℕ) : ‖root m‖ = 1 := by
  simp [root, Complex.norm_exp, Complex.div_natCast_re, Complex.mul_re]

private lemma roots (m : ℕ) (hm : 1 < m) :
    (root m) ^ m = -1 ∧ IsPrimitiveRoot (root m ^ 2) m := by
  have h : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  constructor
  · rw [root, ← Complex.exp_nat_mul,
      show (m : ℂ) * -(Real.pi * I / m) = -(Real.pi * I) by field_simp, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  · have R : root m ^ 2 = (exp (2 * Real.pi * I / m))⁻¹ := by
      rw [root, ← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring
    rw [R]; exact (Complex.isPrimitiveRoot_exp m (by omega)).inv

private lemma sums (m : ℕ) (hm : 1 < m) :
    (∑ k : Fin m, (root m) ^ k.val) ≠ 0 ∧ (∑ k : Fin m, (root m ^ 2) ^ k.val) = 0 := by
  obtain ⟨hh, hr⟩ := roots m hm; constructor
  · rw [Fin.sum_univ_eq_sum_range]; intro h; have e := geom_sum_mul (root m) m
    rw [h, hh] at e; norm_num at e
  · rw [Fin.sum_univ_eq_sum_range]; exact hr.geom_sum_eq_zero hm

/-- One-particle amplitude magnitude for a uniform distribution of box labels. -/
private def scale (m : ℕ) : ℂ :=
  ((Real.sqrt m : ℝ) : ℂ)⁻¹

/-- Normalized one-particle state with a constant phase ratio between successive labels. -/
private def localKet (m : ℕ) [NeZero m] (t : ℂ) (ht : ‖t‖ = 1) : Ket (Fin m) where
  vec k := scale m * t ^ k.val
  normalized' := by
    simp [scale, ht, inv_pow, Real.sq_sqrt (Nat.cast_nonneg m), NeZero.ne m]

/-- **Initial and final pigeonhole states.** For $N$ particles and $M>0$ boxes, the initial
ket is the tensor product of $N$ uniform one-particle kets. The final ket is the product of
kets with amplitudes $e^{i\pi k/M}/\sqrt M$ at $k=0,\ldots,M-1$. The paper labels boxes
from one; shifting the labels changes its final state only by a global phase.

Source: Y. Aharonov, F. Colombo, S. Popescu, I. Sabadini, D. C. Struppa and J. Tollaksen,
*Quantum violation of the pigeonhole principle and the nature of quantum correlations*,
Proc. Natl. Acad. Sci. USA 113 (2016), no. 3, 532–535,
[DOI](https://doi.org/10.1073/pnas.1522411112), read in
[arXiv:1407.3194v1, (8)–(9), p. 2,
and (17)–(22), pp. 5–6](https://arxiv.org/pdf/1407.3194v1#page=5).
The zero-based product states are defined here. -/
def productState (n m : ℕ) [NeZero m] (post : Bool) : Ket (Fin n → Fin m) :=
  let z := Complex.exp (-((Real.pi : ℂ) * I / m))
  let t := if post then star z else 1
  Ket.piProd fun _ ↦ ({
    vec := fun k ↦ ((Real.sqrt m : ℝ) : ℂ)⁻¹ * t ^ k.val
    normalized' := by
      have ht : ‖t‖ = 1 := by
        cases post <;> simp [t, z, Complex.norm_exp, Complex.div_natCast_re, Complex.mul_re]
      simp [ht, inv_pow, Real.sq_sqrt (Nat.cast_nonneg m), NeZero.ne m]
  } : Ket (Fin m))

/-- **Binary collision test.** On a configuration of particles in boxes, record true if
the specified particles occupy the same box and false otherwise. Measuring this function alone
does not resolve the box labels inside either outcome.

Source: Y. Aharonov, F. Colombo, S. Popescu, I. Sabadini, D. C. Struppa and J. Tollaksen,
*Quantum violation of the pigeonhole principle and the nature of quantum correlations*,
Proc. Natl. Acad. Sci. USA 113 (2016), no. 3, 532–535,
[DOI](https://doi.org/10.1073/pnas.1522411112), read in
[arXiv:1407.3194v1, (4)–(7), pp. 1–2](https://arxiv.org/pdf/1407.3194v1#page=1). -/
def sameBox {n m : ℕ} (i j : Fin n) (x : Fin n → Fin m) : Bool :=
  decide (x i = x j)

/-- Product of the initial amplitude and conjugate final amplitude for one box. -/
private def w (m : ℕ) (k : Fin m) : ℂ :=
  (m : ℂ)⁻¹ * (root m) ^ k.val

private lemma lw (m : ℕ) [NeZero m] (k : Fin m) :
    star (localKet m (star (root m)) (by simp [rn]) k) * localKet m 1 (by simp) k =
      w m k := by
  suffices ((Real.sqrt m : ℂ)⁻¹ * root m ^ k.val) * (Real.sqrt m : ℂ)⁻¹ =
      (m : ℂ)⁻¹ * root m ^ k.val by simpa [localKet, Ket.apply, scale, w] using this
  rw [mul_right_comm, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg m)]
  simp

private lemma particle {n m : ℕ} [NeZero m] (x : Fin n → Fin m) :
    star (productState n m true x) * productState n m false x = ∏ k, w m (x k) := by
  simp only [productState, ite_true, ite_false, Bool.false_eq_true, Ket.piProd_apply]
  change (starRingEnd ℂ) (∏ k, _) * (∏ k, _) = _
  rw [map_prod, ← Finset.prod_mul_distrib]; apply prod_congr rfl; intro k _
  exact lw m _

private lemma wtot (m : ℕ) (hm : 1 < m) : (∑ u, w m u) ≠ 0 ∧ (∑ u, w m u ^ 2) = 0 := by
  obtain ⟨e, f⟩ := sums m hm; constructor
  · simp [w, ← Finset.mul_sum, e, show m ≠ 0 by omega]
  · simp only [w, mul_pow, ← pow_mul, ← Finset.mul_sum]
    have e : (∑ k : Fin m, root m ^ (k.val * 2)) = 0 := by
      simpa only [← pow_mul, Nat.mul_comm 2] using f
    rw [e, mul_zero]

private lemma collision {n m : ℕ} [NeZero m] (hm : 1 < m) (i j : Fin n) (hij : i ≠ j) :
    let a := fun b ↦ transition (productState n m false) (productState n m true)
      (fiberProjector (sameBox (m := m) i j) b)
    a true = 0 ∧ a false = (∑ u, w m u) ^ n := by
  dsimp only
  have h : transition (productState n m false) (productState n m true)
      (fiberProjector (sameBox i j) true) = 0 := by
    rw [fiber]; simp only [sameBox, decide_eq_true_eq, particle]
    rw [together i j hij, (wtot m hm).2, mul_zero]
  refine ⟨h, ?_⟩
  have su :
    transition (productState n m false) (productState n m true)
          (fiberProjector (sameBox i j) false) +
        transition (productState n m false) (productState n m true)
          (fiberProjector (sameBox i j) true) =
      (∑ u, w m u) ^ n := by
    rw [fiber, fiber, ← Finset.sum_add_distrib, Fintype.sum_pow]
    apply sum_congr rfl; intro x _; rw [particle]; cases sameBox i j x <;> simp
  simpa [h] using su

private lemma pairprobs {n m : ℕ} [NeZero m] (hm : 1 < m) (i j : Fin n) (hij : i ≠ j) :
    let x := productState n m false
    let y := productState n m true
    let P := fiberProjector (sameBox (m := m) i j)
    ∃ h : 0 < totalWeight x y P,
      (conditionalLaw x y P h true : ℝ) = 0 ∧ (conditionalLaw x y P h false : ℝ) = 1 := by
  dsimp only; obtain ⟨e, f⟩ := collision hm i j hij; dsimp only at e f
  have hp : 0 < Complex.normSq ((∑ u, w m u) ^ n) :=
    Complex.normSq_pos.mpr (pow_ne_zero _ (wtot m hm).1)
  have hd :
    totalWeight (productState n m false) (productState n m true) (fiberProjector (sameBox i j)) =
      Complex.normSq ((∑ u, w m u) ^ n) :=
    by simp [totalWeight, e, f]
  refine ⟨hd ▸ hp, ?_, ?_⟩ <;> change Complex.normSq _ / totalWeight _ _ _ = _
  · rw [e]; simp
  · rw [f, hd, div_self hp.ne']

/-- **Binary pigeonhole effect.** For $N>M\ge2$, every definite configuration of $N$
particles in $M$ boxes has a collision. Yet, for each fixed pair of distinct particles, if
only their equality is measured between the uniform input and the phase-ramped postselection,
the same-box amplitude is zero. The total weight is positive, and the conditional probabilities
of same and different are zero and one respectively. This is not a simultaneous assignment
of different boxes to every pair.

Source: Y. Aharonov, F. Colombo, S. Popescu, I. Sabadini, D. C. Struppa and J. Tollaksen,
*Quantum violation of the pigeonhole principle and the nature of quantum correlations*,
Proc. Natl. Acad. Sci. USA 113 (2016), no. 3, 532–535,
[DOI](https://doi.org/10.1073/pnas.1522411112), read in
[arXiv:1407.3194v1, (8)–(9), p. 2,
and (17)–(22), pp. 5–6](https://arxiv.org/pdf/1407.3194v1#page=5).
See also (1)–(7), pp. 1–2, for three particles in two boxes. -/
theorem binary_exclusion {n m : ℕ} [NeZero m] (hm : 1 < m) (hn : m < n) :
    (∀ x : Fin n → Fin m, ∃ i j, i ≠ j ∧ sameBox i j x = true) ∧
      ∀ i j : Fin n,
        i ≠ j →
          let x := productState n m false
          let y := productState n m true
          let P := fiberProjector (sameBox (m := m) i j)
          transition x y (P true) = 0 ∧
            ∃ h : 0 < totalWeight x y P,
              (conditionalLaw x y P h true : ℝ) = 0 ∧ (conditionalLaw x y P h false : ℝ) = 1 := by
  constructor
  · intro x
    obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt x (by simpa using hn)
    exact ⟨i, j, ne, by simp [sameBox, eq]⟩
  · intro i j hij; exact ⟨(collision hm i j hij).1, pairprobs hm i j hij⟩

/-! ## C. Measuring three parities together -/

/-- Two-box label. -/
private abbrev box :=
  Fin 2

/-- Three-qubit configuration in the box basis. -/
private abbrev triple :=
  Fin 3 → box

/-- Pauli Z on one of the sites in a two-box configuration. -/
private def siteZ {n : ℕ} (i : Fin n) : Matrix (Fin n → box) (Fin n → box) ℂ :=
  diagonal fun x ↦ if x i = 0 then 1 else -1

private lemma two (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

/-- **Two-box parity projectors.** Encode the two boxes as the computational basis of
a qubit, and let $Z_i$ have eigenvalue $+1$ at label zero on site $i$ and $-1$ at label one.
The binary same-box projector is $(I+Z_iZ_j)/2$ and the different-box projector is
$(I-Z_iZ_j)/2$.

Source: Y. Aharonov, F. Colombo, S. Popescu, I. Sabadini, D. C. Struppa and J. Tollaksen,
*Quantum violation of the pigeonhole principle and the nature of quantum correlations*,
Proc. Natl. Acad. Sci. USA 113 (2016), no. 3, 532–535,
[DOI](https://doi.org/10.1073/pnas.1522411112), read in
[arXiv:1407.3194v1, (4)–(7), pp. 1–2](https://arxiv.org/pdf/1407.3194v1#page=1).
These Pauli forms of the paper’s box projectors are derived here. -/
lemma pair_parity {n : ℕ} (i j : Fin n) (b : Bool) :
    let Z := fun a : Fin n ↦ diagonal (fun x : Fin n → Fin 2 ↦ if x a = 0 then (1 : ℂ) else -1)
    fiberProjector (sameBox (m := 2) i j) b =
      (1 / 2 : ℂ) • (1 + (if b then (1 : ℂ) else -1) • (Z i * Z j)) := by
  change fiberProjector (sameBox (m := 2) i j) b =
    (1 / 2 : ℂ) • (1 + (if b then (1 : ℂ) else -1) • (siteZ i * siteZ j))
  rw [siteZ, siteZ, Matrix.diagonal_mul_diagonal]; ext x y; by_cases h : x = y
  · subst y
    cases b <;> rcases two (x i) with he | he <;> rcases two (x j) with hf | hf <;>
      norm_num [fiberProjector, sameBox, he, hf, Matrix.one_apply]
  · cases b <;> simp [fiberProjector, h]

/-- **Joint three-pair outcome.** On a three-particle, two-box configuration, record all
pair equalities in the order $01,12,20$. Label zero denotes all equal. Labels one, two and
three denote just the first, second and third pairs equal respectively. Complementing every
box label preserves the pattern.

Source: Y. Aharonov, F. Colombo, S. Popescu, I. Sabadini, D. C. Struppa and J. Tollaksen,
*Quantum violation of the pigeonhole principle and the nature of quantum correlations*,
Proc. Natl. Acad. Sci. USA 113 (2016), no. 3, 532–535,
[DOI](https://doi.org/10.1073/pnas.1522411112), read in
[arXiv:1407.3194v1, (1)–(7), pp. 1–2,
and (13)–(16), p. 3](https://arxiv.org/pdf/1407.3194v1#page=3).
The joint outcome labels are defined here. -/
def parityPattern (x : Fin 3 → Fin 2) : Fin 4 :=
  if x 0 = x 1 then if x 1 = x 2 then 0 else 1 else if x 1 = x 2 then 2 else 3

/-- **Equality reported by a joint outcome.** For the three pairs in cyclic order
$01,12,20$, an all-equal outcome reports equality on every pair. Each of the other three
outcomes reports equality precisely on its corresponding pair.

Source: Y. Aharonov, F. Colombo, S. Popescu, I. Sabadini, D. C. Struppa and J. Tollaksen,
*Quantum violation of the pigeonhole principle and the nature of quantum correlations*,
Proc. Natl. Acad. Sci. USA 113 (2016), no. 3, 532–535,
[DOI](https://doi.org/10.1073/pnas.1522411112), read in
[arXiv:1407.3194v1, (1)–(7), pp. 1–2,
and (13)–(16), p. 3](https://arxiv.org/pdf/1407.3194v1#page=3).
This decoding of the joint test is defined here. -/
def pairEqual (k : Fin 4) (i : Fin 3) : Bool :=
  decide (k = 0 ∨ k.val = i.val + 1)

private lemma bits (x : triple) :
    pairEqual (parityPattern x) 0 = sameBox 0 1 x ∧
      pairEqual (parityPattern x) 1 = sameBox 1 2 x ∧
        pairEqual (parityPattern x) 2 = sameBox 2 0 x := by
  rcases two (x 0) with h | h <;> rcases two (x 1) with h' | h' <;>
      rcases two (x 2) with h'' | h'' <;>
    norm_num [pairEqual, parityPattern, sameBox, h, h', h'']

private lemma sumSucc {n : ℕ} (f : (Fin (n + 1) → box) → ℂ) :
    ∑ x, f x = ∑ b : box, ∑ t : Fin n → box, f (Fin.cons b t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ box)).sum_comp f, Fintype.sum_prod_type]
  rfl

private lemma r2 : root 2 = -I := by
  rw [root]
  convert Complex.exp_neg_pi_div_two_mul_I using 2; push_cast; ring

/-- **Four joint transition amplitudes.** With initial $|+\rangle^{\otimes3}$ and final
$|+i\rangle^{\otimes3}$, the amplitude for the all-equal pattern is $(1+i)/8$. The amplitude
for each of the three patterns with just one equal pair is $-(1+i)/8$. These are amplitudes
of parity fibers, not amplitudes of fully resolved box configurations.

Source: Y. Aharonov, F. Colombo, S. Popescu, I. Sabadini, D. C. Struppa and J. Tollaksen,
*Quantum violation of the pigeonhole principle and the nature of quantum correlations*,
Proc. Natl. Acad. Sci. USA 113 (2016), no. 3, 532–535,
[DOI](https://doi.org/10.1073/pnas.1522411112), read in
[arXiv:1407.3194v1, (1)–(7), pp. 1–2,
and (13)–(16), p. 3](https://arxiv.org/pdf/1407.3194v1#page=3).
The four joint amplitudes are derived here. -/
lemma joint_amplitude (k : Fin 4) :
    transition (productState 3 2 false) (productState 3 2 true) (fiberProjector parityPattern k) =
      (if k = 0 then (1 + I) / 8 else -(1 + I) / 8) := by
  have last (a b c : box) (t : Fin 0 → box) :
    Fin.cons (α := fun _ : Fin 3 ↦ box) a
        (Fin.cons (α := fun _ : Fin 2 ↦ box) b
          (Fin.cons (α := fun _ : Fin 1 ↦ box) c t))
        2 = c := rfl
  rw [fiber]; simp_rw [particle]; rw [sumSucc (n := 2)]
  simp_rw [sumSucc (n := 1), sumSucc (n := 0)]
  fin_cases k <;>
    norm_num [Fin.sum_univ_two, Fin.prod_univ_three, parityPattern, w, r2,
      Fin.cons_zero, Fin.cons_succ, last] <;> ring_nf <;> norm_num <;> ring

/-- **Simultaneous parity measurement.** Each of the four joint projectors for three
particles in two boxes is the product of the three selected binary parity projectors, in pair
order $01,12,20$. Every joint outcome reports at least one collision.

Source: Y. Aharonov, F. Colombo, S. Popescu, I. Sabadini, D. C. Struppa and J. Tollaksen,
*Quantum violation of the pigeonhole principle and the nature of quantum correlations*,
Proc. Natl. Acad. Sci. USA 113 (2016), no. 3, 532–535,
[DOI](https://doi.org/10.1073/pnas.1522411112), read in
[arXiv:1407.3194v1, (1)–(7), pp. 1–2,
and (13)–(16), p. 3](https://arxiv.org/pdf/1407.3194v1#page=3).
The explicit joint refinement is proved here. -/
lemma joint_projectors (k : Fin 4) :
    (∃ i : Fin 3, pairEqual k i = true) ∧
    fiberProjector parityPattern k =
      fiberProjector (sameBox (m := 2) (0 : Fin 3) 1) (pairEqual k 0) *
        fiberProjector (sameBox 1 2) (pairEqual k 1) *
        fiberProjector (sameBox 2 0) (pairEqual k 2) := by
  constructor
  · fin_cases k <;> decide
  simp only [fiberProjector, Matrix.diagonal_mul_diagonal]; congr 1; funext x
  have e :
    (parityPattern x = k) ↔
      (sameBox 0 1 x = pairEqual k 0 ∧ sameBox 1 2 x = pairEqual k 1 ∧
        sameBox 2 0 x = pairEqual k 2) := by
    obtain ⟨e, f, g⟩ := bits x; rw [← e, ← f, ← g]; generalize parityPattern x = a
    fin_cases a <;> fin_cases k <;> decide
  rw [if_congr e rfl rfl]; split_ifs <;> simp_all

private lemma quarters {d : Type*} [Fintype d] (x y : Ket d) (P : Fin 4 → Matrix d d ℂ)
    (m : ∀ k, Complex.normSq (transition x y (P k)) = 1 / 32) :
    totalWeight x y P = 1 / 8 ∧
      ∃ h : 0 < totalWeight x y P,
        (∀ k : Fin 4, (conditionalLaw x y P h k : ℝ) = 1 / 4) ∧
          ∀ i : Fin 3,
            (∑ k : Fin 4, if pairEqual k i then (conditionalLaw x y P h k : ℝ) else 0) = 1 / 2 := by
  have ed : totalWeight x y P = 1 / 8 := by norm_num [totalWeight, m]
  have h : 0 < totalWeight x y P := by rw [ed]; norm_num
  have u (k : Fin 4) : (conditionalLaw x y P h k : ℝ) = 1 / 4 := by
    change Complex.normSq _ / totalWeight _ _ _ = _; rw [m, ed]; norm_num
  refine ⟨ed, h, u, ?_⟩; intro i; simp_rw [u]
  fin_cases i <;> norm_num [pairEqual, Fin.sum_univ_four]

-- Keep the positive-weight hypothesis abstract during elaboration of the conditional law.
attribute [local irreducible] totalWeight in
/-- **Conditional probabilities for joint pair parities.** With three qubits prepared in
$|+\rangle^{\otimes3}$ and postselected in $|+i\rangle^{\otimes3}$, jointly measuring the three
pair parities has total postselection weight $1/8$. Each of the four joint outcomes has
conditional probability $1/4$. Summing those that report equality for any one pair gives
$1/2$, unlike the zero probability when only that pair is tested.

Source: Y. Aharonov, F. Colombo, S. Popescu, I. Sabadini, D. C. Struppa and J. Tollaksen,
*Quantum violation of the pigeonhole principle and the nature of quantum correlations*,
Proc. Natl. Acad. Sci. USA 113 (2016), no. 3, 532–535,
[DOI](https://doi.org/10.1073/pnas.1522411112), read in
[arXiv:1407.3194v1, (1)–(7), pp. 1–2,
and (13)–(16), p. 3](https://arxiv.org/pdf/1407.3194v1#page=3).
The four joint probabilities and the resulting marginal are derived here. -/
theorem joint_probabilities :
    let x : Ket (Fin 3 → Fin 2) := productState 3 2 false
    let y : Ket (Fin 3 → Fin 2) := productState 3 2 true
    let P := fiberProjector parityPattern
    totalWeight x y P = 1 / 8 ∧
      ∃ h : 0 < totalWeight x y P,
        (∀ k : Fin 4, (conditionalLaw x y P h k : ℝ) = 1 / 4) ∧
          ∀ i : Fin 3,
            (∑ k : Fin 4, if pairEqual k i then (conditionalLaw x y P h k : ℝ) else 0) = 1 / 2 := by
  dsimp only; apply quarters; intro k; rw [joint_amplitude]
  split <;> norm_num [Complex.normSq_apply, Complex.div_re, Complex.div_im]

end Pigeonhole
