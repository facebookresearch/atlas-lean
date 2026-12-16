/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingChainTransferMatrix

import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Topology.Order.MonotoneConvergence
import PhyslibExt.CondensedMatter.IsingModel.GKS

/-!
# Exact decimation renormalization group of the Ising chain

Summing out every other spin of the periodic zero-field Ising chain halves the chain and
renormalizes its coupling.

## i. Overview

Summing out every other spin of the periodic zero-field Ising chain on `2 N` sites gives the
Ising chain on `N` sites at the renormalized coupling `K' = R(K) = ½ log cosh 2K`, up to the
factor `√(4 cosh 2K)` per remaining bond. In matrix form, the square of the zero-field transfer
matrix at coupling `K` is `√(4 cosh 2K)` times the transfer matrix at `K'`, so the trace formula
for the partition function gives the identity on rings. The renormalization map has no fixed
point at a positive finite coupling, and every nonnegative coupling flows to `0`.

## ii. Key results

- `StatMech.Ising.ising_chain_decimation_rg` : the decimation identity, the ring identity, the
  renormalization equation of the free energy, and the fixed points and flow of `R`

## iii. Table of contents

- A. The renormalized coupling
- B. Decimation and the ring identity
- C. The free energy
- D. The flow of the renormalization map
- E. The decimation renormalization group

## iv. References

- M. Kardar, *Statistical Mechanics II: Statistical Physics of Fields*, MIT OpenCourseWare 8.334,
  Spring 2014, Lecture 13, "Position space renormalization group", §V.B "Exact treatment in
  d = 1", pp. 78–80
- D. R. Nelson and M. E. Fisher, "Soluble renormalization groups and scaling fields for
  low-dimensional Ising systems", *Annals of Physics* 91 (1975), 226–274 (not read; unverified)
- J. Cardy, *Scaling and Renormalization in Statistical Physics*, Cambridge University Press, 1996,
  §3.1 (not read; unverified)
-/

@[expose] public section

open Filter Topology
open WantedExt.Analysis.IsingChainTransferMatrixWanted

namespace StatMech.Ising

/-! ## A. The renormalized coupling -/

-- `exp (R K)` is `√(cosh 2K)` for the renormalized coupling `R K = ½ log cosh 2K`.
private lemma exp_renormalized (K : ℝ) :
    Real.exp (Real.log (Real.cosh (2 * K)) / 2) = Real.sqrt (Real.cosh (2 * K)) := by
  rw [Real.exp_half, Real.exp_log (Real.cosh_pos _)]

-- `tanh (R K) = tanh² K`, for every real `K`.
private lemma tanh_renormalized (K : ℝ) :
    Real.tanh (Real.log (Real.cosh (2 * K)) / 2) = Real.tanh K ^ 2 := by
  have hc := Real.cosh_pos (2 * K)
  set e := Real.exp (Real.log (Real.cosh (2 * K)) / 2) with he_def
  have he : 0 < e := Real.exp_pos _
  have he2 : e ^ 2 = Real.cosh K ^ 2 + Real.sinh K ^ 2 := by
    rw [he_def, exp_renormalized, Real.sq_sqrt hc.le, Real.cosh_two_mul]
  have hK := Real.cosh_sq_sub_sinh_sq K
  have hcK := Real.cosh_pos K
  have hfe : e⁻¹ * e = 1 := inv_mul_cancel₀ he.ne'
  rw [Real.tanh_eq, ← he_def, Real.exp_neg, ← he_def, Real.tanh_eq_sinh_div_cosh, div_pow,
    div_eq_div_iff (add_pos he (inv_pos.mpr he)).ne' (pow_pos hcK 2).ne']
  linear_combination e * hK - e * hfe + e⁻¹ * he2

-- `R K = ½ log cosh 2K` is positive and smaller than `K` for `K > 0`.
private lemma renormalized_pos_lt {K : ℝ} (hK : 0 < K) :
    0 < Real.log (Real.cosh (2 * K)) / 2 ∧ Real.log (Real.cosh (2 * K)) / 2 < K := by
  have hc : 1 < Real.cosh (2 * K) := Real.one_lt_cosh.mpr (by positivity)
  refine ⟨div_pos (Real.log_pos hc) two_pos, ?_⟩
  have hlt : Real.cosh (2 * K) < Real.exp (2 * K) := by
    have : Real.exp (-(2 * K)) < Real.exp (2 * K) := Real.exp_lt_exp.mpr (by linarith)
    rw [Real.cosh_eq]
    linarith
  have := (Real.log_lt_iff_lt_exp (Real.cosh_pos _)).mpr hlt
  linarith

/-! ## B. Decimation and the ring identity -/

-- Summing one decimated spin: `2 cosh (K (τ + τ')) = √(4 cosh 2K) e^{R K τ τ'}` for spins `±1`.
private lemma decimation {K τ τ' : ℝ} (hτ : τ = 1 ∨ τ = -1) (hτ' : τ' = 1 ∨ τ' = -1) :
    2 * Real.cosh (K * (τ + τ')) = Real.sqrt (4 * Real.cosh (2 * K)) *
      Real.exp (Real.log (Real.cosh (2 * K)) / 2 * τ * τ') := by
  have hc := Real.cosh_pos (2 * K)
  have hs : 0 < Real.sqrt (Real.cosh (2 * K)) := Real.sqrt_pos.mpr hc
  have h4 : Real.sqrt (4 * Real.cosh (2 * K)) = 2 * Real.sqrt (Real.cosh (2 * K)) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hE := exp_renormalized K
  have hE' : Real.exp (-(Real.log (Real.cosh (2 * K)) / 2)) =
      (Real.sqrt (Real.cosh (2 * K)))⁻¹ := by
    rw [Real.exp_neg, hE]
  rcases hτ with rfl | rfl <;> rcases hτ' with rfl | rfl
  · rw [show K * (1 + 1) = 2 * K by ring, show Real.log (Real.cosh (2 * K)) / 2 * 1 * 1 =
      Real.log (Real.cosh (2 * K)) / 2 by ring, hE, h4, mul_assoc, Real.mul_self_sqrt hc.le]
  · rw [show K * (1 + -1) = 0 by ring, show Real.log (Real.cosh (2 * K)) / 2 * 1 * -1 =
      -(Real.log (Real.cosh (2 * K)) / 2) by ring, hE', h4, Real.cosh_zero]
    field_simp
  · rw [show K * (-1 + 1) = 0 by ring, show Real.log (Real.cosh (2 * K)) / 2 * -1 * 1 =
      -(Real.log (Real.cosh (2 * K)) / 2) by ring, hE', h4, Real.cosh_zero]
    field_simp
  · rw [show K * (-1 + -1) = -(2 * K) by ring, Real.cosh_neg,
      show Real.log (Real.cosh (2 * K)) / 2 * -1 * -1 = Real.log (Real.cosh (2 * K)) / 2 by ring,
      hE, h4, mul_assoc, Real.mul_self_sqrt hc.le]

-- Decimation in matrix form: the square of the zero-field transfer matrix at coupling `K` is
-- `√(4 cosh 2K)` times the transfer matrix at the renormalized coupling.
private lemma transferMatrix_sq (K : ℝ) :
    transferMatrix 1 K 0 ^ 2 = Real.sqrt (4 * Real.cosh (2 * K)) •
      transferMatrix 1 (Real.log (Real.cosh (2 * K)) / 2) 0 := by
  have hT : ∀ (J : ℝ) (b b' : Bool), transferMatrix 1 J 0 b b' =
      Real.exp (J * StatMech.Ising.spin id b * StatMech.Ising.spin id b') := by
    intro J b b'
    simp only [transferMatrix]
    ring_nf
  ext b b'
  rw [sq, Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul]
  simp only [hT]
  rw [← decimation (StatMech.Ising.spin_eq_pm id b) (StatMech.Ising.spin_eq_pm id b'), Real.cosh_eq,
    ← Real.exp_add, ← Real.exp_add]
  cases b <;> cases b' <;> norm_num [StatMech.Ising.spin] <;> ring_nf

-- The ring identity, from the trace formula of the transfer-matrix solution.
private lemma chainZ_two_mul (N : ℕ) [NeZero N] (K : ℝ) :
    chainZ (2 * N) K 1 0 = Real.sqrt (4 * Real.cosh (2 * K)) ^ N *
      chainZ N (Real.log (Real.cosh (2 * K)) / 2) 1 0 := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  rw [(ising_chain_transfer_matrix_solution.1 (2 * N) (by omega) K 0 1 one_pos).1,
    (ising_chain_transfer_matrix_solution.1 N hN _ 0 1 one_pos).1, pow_mul, transferMatrix_sq,
    smul_pow, Matrix.trace_smul, smul_eq_mul]

/-! ## C. The free energy -/

-- At zero field and unit inverse temperature, `λ₊ = 2 cosh K`, so `f(K) = -log (2 cosh K)`.
private lemma freeEnergy_zero_field (K : ℝ) :
    freeEnergy K (1, 0) = -Real.log (2 * Real.cosh K) := by
  have h : lambdaPlus 1 K 0 = 2 * Real.cosh K := by
    have hsq : Real.sqrt (Real.exp (-2 * K)) = Real.exp (-K) := by
      rw [← Real.exp_half]
      ring_nf
    simp only [lambdaPlus, one_mul, mul_one, mul_zero, Real.cosh_zero, Real.sinh_zero]
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero, zero_add, hsq, Real.cosh_eq]
    ring
  simp [freeEnergy, h]

-- The renormalization equation of the free energy, from its explicit form.
private lemma freeEnergy_renormalized (K : ℝ) :
    freeEnergy K (1, 0) = -Real.log (2 * Real.sqrt (Real.cosh (2 * K))) / 2 +
      freeEnergy (Real.log (Real.cosh (2 * K)) / 2) (1, 0) / 2 := by
  rw [freeEnergy_zero_field, freeEnergy_zero_field]
  have hc := Real.cosh_pos (2 * K)
  have hs : 0 < Real.sqrt (Real.cosh (2 * K)) := Real.sqrt_pos.mpr hc
  have hcoshR : 2 * Real.cosh (Real.log (Real.cosh (2 * K)) / 2) =
      Real.sqrt (Real.cosh (2 * K)) + (Real.sqrt (Real.cosh (2 * K)))⁻¹ := by
    rw [Real.cosh_eq, Real.exp_neg, exp_renormalized]
    ring
  have hprod : 2 * Real.sqrt (Real.cosh (2 * K)) *
      (Real.sqrt (Real.cosh (2 * K)) + (Real.sqrt (Real.cosh (2 * K)))⁻¹) =
        (2 * Real.cosh K) ^ 2 := by
    have h1 := Real.cosh_two_mul K
    have h2 := Real.cosh_sq K
    field_simp
    rw [Real.sq_sqrt hc.le]
    nlinarith [h1, h2]
  have hsum : Real.log (2 * Real.sqrt (Real.cosh (2 * K))) +
      Real.log (2 * Real.cosh (Real.log (Real.cosh (2 * K)) / 2)) =
        2 * Real.log (2 * Real.cosh K) := by
    rw [← Real.log_mul (by positivity) (by positivity), hcoshR, hprod, Real.log_pow]
    push_cast
    ring
  linarith

/-! ## D. The flow of the renormalization map -/

-- `R K → ∞` as `K → ∞`, since `R K ≥ K - ½ log 2`.
private lemma tendsto_renormalized_atTop :
    Tendsto (fun K : ℝ => Real.log (Real.cosh (2 * K)) / 2) atTop atTop := by
  refine tendsto_atTop_mono (fun K => ?_)
    (tendsto_atTop_add_const_right atTop (-(Real.log 2 / 2)) tendsto_id)
  have h1 : Real.exp (2 * K) / 2 ≤ Real.cosh (2 * K) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(2 * K))]
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at h2
  simp only [id]
  linarith

-- Every nonnegative coupling flows to `0`: the iterates decrease to a fixed point of `R`.
private lemma tendsto_iterate_renormalized {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun n : ℕ => (fun x : ℝ => Real.log (Real.cosh (2 * x)) / 2)^[n] K) atTop
      (𝓝 0) := by
  set R : ℝ → ℝ := fun x => Real.log (Real.cosh (2 * x)) / 2 with hR
  have hle : ∀ x, 0 ≤ x → 0 ≤ R x ∧ R x ≤ x := by
    intro x hx
    rcases hx.lt_or_eq with hx | rfl
    · exact ⟨(renormalized_pos_lt hx).1.le, (renormalized_pos_lt hx).2.le⟩
    · simp [hR]
  have hnonneg : ∀ n : ℕ, 0 ≤ R^[n] K := by
    intro n
    induction n with
    | zero => simpa using hK
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hle _ ih).1
  have hanti : Antitone fun n => R^[n] K := antitone_nat_of_succ_le fun n => by
    rw [Function.iterate_succ_apply']
    exact (hle _ (hnonneg n)).2
  have hbdd : BddBelow (Set.range fun n => R^[n] K) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact hnonneg n⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  have hL : 0 ≤ ⨅ n, R^[n] K := le_ciInf hnonneg
  have hcont : Continuous R :=
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).log
      fun x => (Real.cosh_pos _).ne').div_const 2
  have hfix : Function.IsFixedPt R (⨅ n, R^[n] K) :=
    isFixedPt_of_tendsto_iterate hlim hcont.continuousAt
  have h0 : ⨅ n, R^[n] K = 0 := by
    rcases hL.lt_or_eq with hpos | heq
    · exact absurd hfix.eq (renormalized_pos_lt hpos).2.ne
    · exact heq.symm
  rw [h0] at hlim
  exact hlim

/-! ## E. The decimation renormalization group -/

/-- **Exact decimation renormalization group of the 1D Ising chain.** For a coupling $K$, let
$Z_N(K) = \sum_{\sigma \in \{-1, +1\}^N} \exp\big(K \sum_j \sigma_j \sigma_{j+1}\big)$ be the
partition function of the periodic Ising chain on $N \ge 1$ sites at coupling $K$, inverse
temperature $1$ and zero field, where $j$ runs over the $N$ sites and $\sigma_{N+1} = \sigma_1$:
for $N = 1$ the single bond joins the spin to itself, and for $N = 2$ the two spins are joined by
two bonds. Let $f(K)$ be the free energy per spin of that chain at inverse temperature $1$ and
zero field, the limit of $-M^{-1} \log Z_M(K)$ (item 2), and let
$R(K) = \tfrac12 \log \cosh 2K$.

1. For every $K > 0$:
    * the renormalized coupling $K' = R(K)$ is positive and satisfies $\tanh K' = \tanh^2 K$,
      and it is the only real number that does;
    * (the exact $b = 2$ decimation identity) for spins $\tau, \tau' \in \{-1, +1\}$,
      $2 \cosh\big(K(\tau + \tau')\big) = (4 \cosh 2K)^{1/2} \exp(K' \tau \tau')$: this is the
      sum over a decimated spin between the spins $\tau$ and $\tau'$;
    * $Z_{2N}(K) = (4 \cosh 2K)^{N/2} Z_N(K')$ for every $N \ge 1$;
    * $f(K) = -\tfrac12 \log\big(2 \sqrt{\cosh 2K}\big) + \tfrac12 f(K')$.
2. For every real $K$, $-(M + 1)^{-1} \log Z_{M+1}(K)$ tends to $f(K)$ as $M \to \infty$.
3. (Fixed points and flow.) On $[0, \infty)$ the only fixed point of $R$ is $0$;
   $R(K) \to \infty$ as $K \to \infty$; for every $K > 0$, $0 < R(K) < K$; and for every $K \ge 0$
   the iterates $R^{(n)}(K)$ tend to $0$.

Source: M. Kardar, *Statistical Mechanics II: Statistical Physics of Fields*, MIT OpenCourseWare
8.334, Spring 2014, Lecture 13, §V.B "Exact treatment in d = 1": the decimation of every other
spin of the nearest-neighbour chain, with $b = 2$, eqs. (V.8)–(V.10) (p. 78); the renormalized
bond, eqs. (V.13)–(V.17), whose additive constant at zero field, $e^{g'} = (4 \cosh 2K)^{1/2}$,
follows from (V.16), and the recursion $K' = \tfrac12 \ln \cosh 2K$, eq. (V.18) (p. 79); and the
fixed points $K^* = 0$, stable, and $K^* \to \infty$, unstable, with every finite coupling driven
to $0$, and the form $\tanh K' = (\tanh K)^2$ of the recursion (p. 80). The
identity on periodic rings, the recursion of the free energy and the bounds $0 < R(K) < K$ are
derived here. The page also cites D. R. Nelson and M. E. Fisher, "Soluble renormalization groups
and scaling fields for low-dimensional Ising systems", *Annals of Physics* 91 (1975), 226–274
(not read; unverified), and J. Cardy, *Scaling and Renormalization in Statistical Physics* (1996),
§3.1 (not read; unverified). -/
theorem ising_chain_decimation_rg :
    let R : ℝ → ℝ := fun K => Real.log (Real.cosh (2 * K)) / 2
    (∀ K : ℝ, 0 < K →
      (0 < R K ∧ Real.tanh (R K) = Real.tanh K ^ 2 ∧
        ∀ K' : ℝ, Real.tanh K' = Real.tanh K ^ 2 → K' = R K) ∧
      (∀ τ τ' : ℝ, (τ = 1 ∨ τ = -1) → (τ' = 1 ∨ τ' = -1) →
        2 * Real.cosh (K * (τ + τ')) =
          Real.sqrt (4 * Real.cosh (2 * K)) * Real.exp (R K * τ * τ')) ∧
      (∀ (N : ℕ) [NeZero N], chainZ (2 * N) K 1 0 =
        Real.sqrt (4 * Real.cosh (2 * K)) ^ N * chainZ N (R K) 1 0) ∧
      freeEnergy K (1, 0) =
        -Real.log (2 * Real.sqrt (Real.cosh (2 * K))) / 2 + freeEnergy (R K) (1, 0) / 2) ∧
    (∀ K : ℝ, Tendsto (fun M : ℕ => -(((M : ℝ) + 1)⁻¹ * Real.log (chainZ (M + 1) K 1 0)))
      atTop (𝓝 (freeEnergy K (1, 0)))) ∧
    (∀ K : ℝ, 0 ≤ K → (R K = K ↔ K = 0)) ∧
    Tendsto R atTop atTop ∧
    (∀ K : ℝ, 0 < K → 0 < R K ∧ R K < K) ∧
    (∀ K : ℝ, 0 ≤ K → Tendsto (fun n : ℕ => R^[n] K) atTop (𝓝 0)) := by
  intro R
  refine ⟨fun K hK => ⟨⟨(renormalized_pos_lt hK).1, tanh_renormalized K,
      fun K' h => Real.tanh_injective (h.trans (tanh_renormalized K).symm)⟩,
    fun τ τ' hτ hτ' => decimation hτ hτ', fun N _ => chainZ_two_mul N K,
    freeEnergy_renormalized K⟩, fun K => ?_, fun K hK => ?_, tendsto_renormalized_atTop,
    fun K hK => renormalized_pos_lt hK, fun K hK => tendsto_iterate_renormalized hK⟩
  · simpa only [one_mul] using (ising_chain_transfer_matrix_solution.2.2 K 0 1 one_pos).1
  · constructor
    · intro h
      rcases hK.lt_or_eq with hpos | rfl
      · exact absurd h (renormalized_pos_lt hpos).2.ne
      · rfl
    · rintro rfl
      simp [R]

end StatMech.Ising
