/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Channels
public import MathlibExt.Combinatorics.SimpleGraph.LovaszThetaPentagon
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The KCBS pentagon: a noncontextual bound and its quantum violation

## i. Overview

Five yes/no tests are arranged cyclically. Neighbors cannot both give yes. A distribution over
noncontextual assignments has expected yes count at most two. The corresponding sum of Born
probabilities can reach $\sqrt{5}$ on a qutrit, and cannot exceed it even for projections of
arbitrary rank in an operator algebra of arbitrary dimension.

## ii. Key results

* `KCBS.noncontextual_maximum` gives the attained classical maximum over all joint distributions
  supported on admissible assignments.
* `KCBS.projector_bound` proves the dimension-free upper bound for a normalized real-linear
  functional positive on $X^*X$ and five self-adjoint projections with orthogonal neighbors.
* `KCBS.quantum_maximum` gives the sharp maximum over all finite-dimensional density states
  and displays a qutrit realization, with each event having probability $1/\sqrt{5}$.

## iii. Table of contents

* A. Noncontextual assignments
* B. The dimension-free projection bound
* C. Qutrit rays and sharpness

## iv. References

A. A. Klyachko, M. A. Can, S. Binicioğlu and A. S. Shumovsky, *Simple Test for Hidden Variables
in Spin-1 Systems*, Physical Review Letters 101 (2008), no. 2, 020403,
[DOI](https://doi.org/10.1103/PhysRevLett.101.020403), read in arXiv:0706.0126v4, Fig. 1 and
(4)–(5), p. 2; (7)–(8) and the regular pentagram, p. 3. The arbitrary-projector upper bound
uses the pentagon certificate already proved in `LovaszThetaPentagon`.
-/

@[expose] public section

noncomputable section

open Matrix HermitianMat Complex Real
open MathlibExt.Combinatorics.SimpleGraph.LovaszTheta
open scoped Matrix RealInnerProductSpace ComplexOrder

namespace KCBS

private abbrev V := Fin 5

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {d : Type*} [Fintype d] [DecidableEq d]

private abbrev H (d : Type*) := HermitianMat d ℂ

/-! ## A. Noncontextual assignments -/

private abbrev Valid (x : V → Bool) := ∀ i, ¬(x i = true ∧ x (i + 1) = true)

private def count (x : V → Bool) : ℕ := ∑ i, if x i then 1 else 0

private lemma indep (x : V → Bool) (h : Valid x) : count x ≤ 2 := by
  let a (i : V) : ℕ := if x i then 1 else 0
  have pair (i : V) : a i + a (i + 1) ≤ 1 := by
    have hi := h i; unfold a
    cases h1 : x i <;> cases h2 : x (i + 1) <;> simp_all
  have hh := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ pair i
  have shift : (∑ i, a (i + 1)) = ∑ i, a i := Equiv.sum_comp (Equiv.addRight (1 : V)) a
  rw [Finset.sum_add_distrib, shift] at hh; norm_num at hh; change (∑ i, a i) ≤ 2; omega

private def witness : V → Bool := fun i ↦ decide (i = 0 ∨ i = 2)

/-- **Classical maximum for the KCBS pentagon.** A noncontextual model assigns joint yes/no
values to the five tests, with adjacent yes values forbidden. Over all distributions supported
on such assignments, the largest expected number of yes values is two. The assignment selecting
vertices zero and two attains the bound.

Source: A. A. Klyachko, M. A. Can, S. Binicioğlu and A. S. Shumovsky, *Simple Test for Hidden
Variables in Spin-1 Systems*, Physical Review Letters 101 (2008), no. 2, 020403,
[DOI](https://doi.org/10.1103/PhysRevLett.101.020403), read in
[arXiv:0706.0126v4, (4)–(5), p. 2](https://arxiv.org/pdf/0706.0126v4#page=2) and
[(8), p. 3](https://arxiv.org/pdf/0706.0126v4#page=3) for the noncontextual inequality in
probability form. The formulation over distributions on exclusive assignments and the attaining
assignment are proved here. -/
theorem noncontextual_maximum :
    IsGreatest {r : ℝ | ∃ p : ProbDistribution (Fin 5 → Bool),
      (∀ x, (0 : ℝ) < p x → ∀ i, ¬(x i = true ∧ x (i + 1) = true)) ∧
      r = ∑ x, (p x : ℝ) * (∑ i, if x i then 1 else 0 : ℕ)} 2 := by
  change IsGreatest {r : ℝ | ∃ p : ProbDistribution (V → Bool),
    (∀ x, (0 : ℝ) < p x → Valid x) ∧ r = ∑ x, (p x : ℝ) * count x} 2
  refine ⟨⟨ProbDistribution.constant witness, ?_, ?_⟩, ?_⟩
  · intro x hx; by_cases h : x = witness
    · subst x; decide
    · simp [ProbDistribution.constant, Ne.symm h] at hx
  · have hw : count witness = 2 := by decide
    rw [Finset.sum_eq_single witness]
    · simp [ProbDistribution.constant, hw]
    · intro b _ h; simp [ProbDistribution.constant, Ne.symm h]
    · simp
  · rintro _ ⟨p, h, rfl⟩
    calc
      _ ≤ ∑ x, (p x : ℝ) * 2 := Finset.sum_le_sum fun x _ ↦ by
        by_cases hpos : (0 : ℝ) < p x
        · exact mul_le_mul_of_nonneg_left (by exact_mod_cast indep x (h x hpos)) hpos.le
        · have he := le_antisymm (not_lt.mp hpos) (Prob.zero_le_coe (p := p x))
          rw [he]; simp
      _ = 2 := by rw [← Finset.sum_mul, p.normalized, one_mul]

/-! ## B. The dimension-free projection bound -/

private lemma dotR {n : ℕ} (u v : E n) : ∑ k, u k * v k = inner ℝ u v := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- **Dimension-free KCBS pentagon bound.** In a real star algebra let $P_0,\ldots,P_4$ be
self-adjoint projections with $P_i P_{i+1}=0$ cyclically. If $\omega$ is real-linear, normalized
at the identity, and nonnegative on every $X^*X$, then $\sum_i\omega(P_i)\le\sqrt{5}$. For
complex quantum observables the functional can be the real part of the state. No dimension,
rank, commutation between non-neighbors, or purity assumption is required.

Source: A. A. Klyachko, M. A. Can, S. Binicioğlu and A. S. Shumovsky, *Simple Test for Hidden
Variables in Spin-1 Systems*, Physical Review Letters 101 (2008), no. 2, 020403,
[DOI](https://doi.org/10.1103/PhysRevLett.101.020403), read in
[arXiv:0706.0126v4, p. 3, (7)–(8) and example](https://arxiv.org/pdf/0706.0126v4#page=3)
for the rank-one spin-one probabilities and the regular pentagram value. The upper bound for
arbitrary projectors is proved here. -/
theorem projector_bound {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    (ω : A →ₗ[ℝ] ℝ) (h1 : ω 1 = 1) (hpos : ∀ X, 0 ≤ ω (star X * X))
    (P : Fin 5 → A) (hP : ∀ i, IsStarProjection (P i))
    (hn : ∀ i, P i * P (i + 1) = 0) : ∑ i, ω (P i) ≤ √5 := by
  have hsa (i) := (hP i).isSelfAdjoint.star_eq
  have hid (i) := (hP i).isIdempotentElem.eq
  obtain ⟨ht, n, u, c, hc, hu, hcost⟩ := sqrt_five_mem_thetaFeasible_cycleGraph_five
  have hune (i : V) : u i ≠ 0 := by intro he; have h := hcost i; simp [he, cost] at h; linarith
  -- Rescale each label to the projection of the normalized handle onto its span.
  let f (i : V) := inner ℝ c (u i) / (‖c‖ * ‖u i‖^2)
  let v (i : V) (k : Fin n) := f i * u i k
  let g (k : Fin n) := c k / ‖c‖
  have gg : ∑ k, g k * g k = 1 := by
    simp only [g, div_mul_div_comm]
    rw [← Finset.sum_div, dotR, real_inner_self_eq_norm_sq, ← sq,
      div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hc))]
  have gv (i : V) : ∑ k, g k * v i k = cost c (u i) := by
    calc
      _ = (f i / ‖c‖) * ∑ k, c k * u i k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by unfold g v; ring
      _ = _ := by rw [dotR]; unfold f cost; ring
  have vv (i j : V) : ∑ k, v i k * v j k = (f i * f j) * inner ℝ (u i) (u j) := by
    rw [← dotR, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by unfold v; ring
  have diag (i : V) : ∑ k, v i k * v i k = cost c (u i) := by
    rw [vv, real_inner_self_eq_norm_sq]; unfold f cost
    field_simp [norm_ne_zero_iff.mpr hc, norm_ne_zero_iff.mpr (hune i)]
  have excl (i j : V) (ha : (SimpleGraph.cycleGraph 5).Adj i j) : P i * P j = 0 := by
    rcases SimpleGraph.cycleGraph_adj.mp ha with h|h
    · have he : i = j + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp h)
      subst i; simpa [hsa] using congrArg star (hn j)
    · have he : j = i + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp h)
      subst j; exact hn i
  -- The diagonal coefficients of the square sum are the costs. In an off-diagonal
  -- term, either the product of projections or the scalar product of labels vanishes.
  let B (k : Fin n) := ∑ i, v i k • P i
  let L (k : Fin n) := g k • (1 : A) - B k
  have self (k : Fin n) : star (L k) = L k := by simp [L, B, star_smul, star_sum, hsa]
  have S (k : Fin n) : ω (star (L k) * L k) =
      (g k * g k) - 2 * ∑ i, (g k * v i k) * ω (P i) +
        ∑ i, ∑ j, (v i k * v j k) * ω (P i * P j) := by
    have alg : star (L k) * L k = (g k * g k) • (1 : A) - (2*g k) • B k + B k * B k := by
      rw [self]
      simp only [L, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul,
        mul_one]; module
    have b2 : ω (B k * B k) = ∑ i, ∑ j, (v i k * v j k) * ω (P i * P j) := by
      dsimp only [B]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_sum, map_smul, smul_eq_mul,
        mul_assoc, mul_left_comm]
    rw [alg, map_add, map_sub, b2]
    simp only [map_smul, smul_eq_mul, h1, mul_one, B, map_sum, Finset.mul_sum, mul_assoc]
  have sqsum : ∑ k, ∑ i, ∑ j, (v i k * v j k) * ω (P i * P j) = ∑ i, cost c (u i) * ω (P i) := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]; rw [Finset.sum_eq_single i, diag, hid]
    · intro j _ hji; by_cases ha : (SimpleGraph.cycleGraph 5).Adj i j
      · rw [excl i j ha, map_zero, mul_zero]
      · rw [vv, hu hji.symm ha, mul_zero, zero_mul]
    · simp
  have cross : ∑ k, ∑ i, (g k * v i k) * ω (P i) = ∑ i, cost c (u i) * ω (P i) := by
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, gv]
  have hsum := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) ↦ hpos (L k))
  simp_rw [S] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, gg, cross, sqsum] at hsum
  have hw : ∑ i, cost c (u i) * ω (P i) ≤ 1 := by linarith
  calc
    _ ≤ ∑ i, (√5 * cost c (u i)) * ω (P i) := Finset.sum_le_sum fun i _ ↦ by
      have h := hpos (P i)
      rw [hsa, hid] at h; simpa only [one_mul] using mul_le_mul_of_nonneg_right (hcost i) h
    _ = √5 * ∑ i, cost c (u i) * ω (P i) := by rw [Finset.mul_sum]; simp [mul_assoc]
    _ ≤ √5 := by simpa using mul_le_mul_of_nonneg_left hw ht

private def evaluate (ρ : MState d) : Matrix d d ℂ →ₗ[ℝ] ℝ where
  toFun X := (ρ.m * X).trace.re
  map_add' X Y := by simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' r X := by simp [Matrix.trace_smul, Complex.real_smul, smul_eq_mul]

private lemma upper (ρ : MState d) (P : V → H d) (hid : ∀ i, (P i).mat * (P i).mat = (P i).mat)
    (hn : ∀ i, (P i).mat * (P (i + 1)).mat = 0) : ∑ i, ρ.exp_val (P i) ≤ √5 := by
  have h1 : evaluate ρ 1 = 1 := by change (ρ.m * 1).trace.re = 1; rw [mul_one, ρ.tr']; rfl
  have hp (X : Matrix d d ℂ) : 0 ≤ evaluate ρ (star X * X) := by
    have h := Matrix.posSemidef_conjTranspose_mul_self X
    let B : H d := ⟨Xᴴ * X, h.1⟩
    have hB : 0 ≤ B := HermitianMat.zero_le_iff.mpr h
    have he := ρ.exp_val_nonneg hB
    unfold MState.exp_val at he; rw [HermitianMat.inner_eq_re_trace] at he; exact he
  have hh := projector_bound (evaluate ρ) h1 hp (fun i ↦ (P i).mat) (fun i ↦ ⟨hid i, (P i).H.eq⟩) hn
  have he (i : V) : ρ.exp_val (P i) = evaluate ρ (P i).mat := HermitianMat.inner_eq_re_trace _ _
  simp_rw [he]; exact hh

/-! ## C. Qutrit rays and sharpness -/

private def ket {n : ℕ} (u : E n) (h : u ≠ 0) : Ket (Fin n) where
  vec k := ((u k / ‖u‖ : ℝ) : ℂ)
  normalized' := by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, ← Finset.sum_div]
    simp_rw [sq (u _)]
    rw [dotR, real_inner_self_eq_norm_sq, div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr h))]

private lemma dotK {n : ℕ} (u v : E n) (hu : u ≠ 0) (hv : v ≠ 0) :
    Braket.dot (ket u hu) (ket v hv) = ((inner ℝ u v / (‖u‖*‖v‖) : ℝ) : ℂ) := by
  unfold Braket.dot
  simp only [Bra.eq_conj, Ket.apply, ket, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum]
  congr 1; simp_rw [div_mul_div_comm]; rw [← Finset.sum_div, dotR]

private lemma orthK {n : ℕ} (u v : E n) (hu : u ≠ 0) (hv : v ≠ 0) (h : inner ℝ u v = 0) :
    (MState.pure (ket u hu)).m * (MState.pure (ket v hv)).m = 0 := by
  let U := ket u hu; let W := ket v hv
  ext i j; rw [Matrix.mul_apply]; simp only [MState.pure_apply, Matrix.zero_apply]
  change ∑ k, (U i * (starRingEnd ℂ) (U k)) * (W k * (starRingEnd ℂ) (W j)) = 0
  have hdot : ∑ k, (starRingEnd ℂ) (U k) * W k = 0 := by
    change Braket.dot U W = 0; rw [dotK, h]; simp
  calc
    _ = U i * (∑ k, (starRingEnd ℂ) (U k) * W k) * (starRingEnd ℂ) (W j) := by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = 0 := by rw [hdot]; ring

private lemma expectation {n : ℕ} (u v : E n) (hu : u ≠ 0) (hv : v ≠ 0) :
    (MState.pure (ket u hu)).exp_val (MState.pure (ket v hv)).M = cost u v := by
  have h := MState.pure_inner (ket u hu) (ket v hv)
  change inner ℝ (MState.pure (ket u hu)).M (MState.pure (ket v hv)).M =
    ‖Braket.dot (ket u hu) (ket v hv)‖^2 at h
  exact h.trans (by rw [dotK]; simp [cost, sq_abs, div_pow, mul_pow])

private def handle : E 3 := EuclideanSpace.single 0 1

private lemma handle_ne : handle ≠ 0 := by
  intro h; have he := congrArg (fun f : E 3 ↦ f 0) h; simp [handle] at he

private lemma unorm (k : V) : ‖umbrella k‖ ^ 2 = (1+√5)/4 + 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_umbrella]; simp

private lemma une (k : V) : umbrella k ≠ 0 := by
  intro h; have he := unorm k; rw [h, norm_zero] at he; have hh := Real.sqrt_nonneg 5; linarith

private lemma handle_cost (i : V) : cost handle (umbrella i) = 1/√5 := by
  have hin : inner ℝ handle (umbrella i) = umbrellaHeight := by
    rw [handle, EuclideanSpace.inner_single_left]; simp [umbrella]
  have hp := unorm i; unfold cost; rw [hin, hp]
  simp only [handle, PiLp.norm_single, NormOneClass.norm_one, _root_.one_pow, one_mul]
  rw [sq, umbrellaHeight_sq]; have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  field_simp; nlinarith [Real.sqrt_nonneg 5]

/-- **Five qutrit rays for the KCBS pentagon.** Normalize the real Lovász umbrella ribs, view
them as complex unit kets, and use rib $2i$ for event $i$ (indices modulo five). Consecutive
events then correspond to orthogonal rays of the regular pentagram.

Source: A. A. Klyachko, M. A. Can, S. Binicioğlu and A. S. Shumovsky, *Simple Test for Hidden
Variables in Spin-1 Systems*, Physical Review Letters 101 (2008), no. 2, 020403,
[DOI](https://doi.org/10.1103/PhysRevLett.101.020403), read in
[arXiv:0706.0126v4, Fig. 1, p. 2](https://arxiv.org/pdf/0706.0126v4#page=2) and
[the example below (8), p. 3](https://arxiv.org/pdf/0706.0126v4#page=3). The reindexing matches
the cyclic order of their regular pentagram to the umbrella coordinates in `LovaszThetaPentagon`.
-/
def qutritRay (i : Fin 5) : Ket (Fin 3) where
  vec k := ((umbrella (2 * i) k / ‖umbrella (2 * i)‖ : ℝ) : ℂ)
  normalized' := by exact (ket (umbrella (2 * i)) (une _)).normalized'

private def pent (i : V) := (MState.pure (qutritRay i)).M

private def axisState := MState.pure (ket handle handle_ne)

private lemma axis_eq : axisState = MState.pure (Ket.basis (0 : Fin 3)) := by
  apply congrArg MState.pure; ext k
  simp [ket, Ket.apply, Ket.basis, handle, eq_comm, apply_ite]

private lemma pent_orth (i : V) : (pent i).mat * (pent (i + 1)).mat = 0 := by
  apply orthK _ _ (une _) (une _)
  rw [inner_umbrella, cos_two_pi_mul_div_five]
  · ring
  · apply cycleGraph_five_nonadj_diff
    · exact (by decide : ∀ i : V, 2 * i ≠ 2 * (i + 1)) i
    · exact (by decide : ∀ i : V, ¬ (SimpleGraph.cycleGraph 5).Adj (2 * i) (2 * (i + 1))) i

private lemma attain (i : V) : axisState.exp_val (pent i) = 1/√5 :=
  (expectation handle _ handle_ne (une _)).trans (handle_cost _)

/-- **Sharp quantum maximum for the KCBS pentagon.** The sum of yes probabilities has maximum
$\sqrt{5}$ over all finite complex dimensions, density states and five cyclically orthogonal
Hermitian projections. The five displayed qutrit rays have orthogonal neighbors; in the first
basis state each ray has Born probability $1/\sqrt{5}$. This realizes the maximum using only
rank-one projections and a pure state.

Source: A. A. Klyachko, M. A. Can, S. Binicioğlu and A. S. Shumovsky, *Simple Test for Hidden
Variables in Spin-1 Systems*, Physical Review Letters 101 (2008), no. 2, 020403,
[DOI](https://doi.org/10.1103/PhysRevLett.101.020403), read in
[arXiv:0706.0126v4, p. 3, (7)–(8) and example](https://arxiv.org/pdf/0706.0126v4#page=3).
The authors compute $1/\sqrt{5}$ for each direction and $\sqrt{5}$ for their sum in the regular
spin-one configuration. The matching upper bound over all dimensions and projection ranks is
proved here. -/
theorem quantum_maximum :
    IsGreatest {r : ℝ | ∃ n : ℕ, ∃ ρ : MState (Fin n), ∃ P : Fin 5 → HermitianMat (Fin n) ℂ,
      (∀ i, (P i).mat * (P i).mat = (P i).mat) ∧
      (∀ i, (P i).mat * (P (i + 1)).mat = 0) ∧ r = ∑ i, ρ.exp_val (P i)} (√5) ∧
    (∀ i, (MState.pure (qutritRay i)).m * (MState.pure (qutritRay (i + 1))).m = 0) ∧
    (∀ i, (MState.pure (Ket.basis (0 : Fin 3))).exp_val (MState.pure (qutritRay i)).M = 1/√5) := by
  refine ⟨⟨⟨3, axisState, pent, fun i ↦ MState.pure_mul_self _, pent_orth, ?_⟩, ?_⟩,
    pent_orth, fun i ↦ axis_eq ▸ attain i⟩
  · simp only [attain, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  · rintro _ ⟨n, ρ, P, hp, hn, rfl⟩; exact upper ρ P hp hn

end KCBS
