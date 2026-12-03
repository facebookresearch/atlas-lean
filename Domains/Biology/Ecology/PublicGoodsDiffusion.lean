/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Public-goods diffusion on a weighted graph

Allen, Gore and Nowak model a diffusible public good in a colony of cells placed at the vertices of
a weighted graph, with weights `e_ij = e i j` giving the frequencies of diffusion from `i` to `j`.
A cooperator (`s_i = 1`) produces the good at unit rate and a defector (`s_i = 0`) does not, every
cell uses the good at unit rate, and the good diffuses at rate `λ` (`lam` here, as `λ` is a
keyword). The concentrations `ψ` then follow `ψ̇_i = s_i - ψ_i - λ ψ_i + λ ∑_j e_ji ψ_j`.

## Main definitions

* `stationaryState`: the stationary state of the concentrations, the zero of the rate of change
  `stationaryState.rate` when it has exactly one.
* `retentionSelf` and `retentionNeighbour`: the retention fractions `φ₀ = ψ_i` and
  `φ₁ = ∑_j e_ij ψ_j` of the state in which `i` is the only cooperator.

## Main results

`stationaryState_spec` states the results below together, for `λ > 0`, in the source's setting
with the vertex-transitivity that bi-transitivity implies in its place. Separately, for nonnegative
weights with `∑_j e_ij = 1` at every vertex and `λ ≥ 0`:

* `existsUnique_rate_eq_zero` and `rate_eq_zero_iff_eq_stationaryState`: the stationary equations
  `(1 + λ) ψ_i = s_i + λ ∑_j e_ji ψ_j` have exactly one solution for every state `s`.
* `stationaryState_eq_inv_mulVec` and `hasSum_stationaryState`: the solution is
  `((1 + λ) I - λ eᵀ)⁻¹ s`, the sum of the Neumann series `∑_n λⁿ (1 + λ)⁻ⁿ⁻¹ (eᵀ)ⁿ s`.
* `stationaryState_nonneg`, `sum_stationaryState` and `stationaryState_le_one`: the solution is
  nonnegative for a nonnegative state, carries the total production `∑_i s_i`, and is at most `1`
  for symmetric weights and a state at most `1`.
* `one_add_mul_retentionSelf`: for symmetric weights, `(1 + λ) φ₀ = 1 + λ φ₁`.
* `retention_eq_of_transitive`: when a weight-preserving permutation takes any vertex to any other,
  `φ₀` and `φ₁` do not depend on the vertex.
* `tendsto_retention_nhdsGT_zero` and `tendsto_retention_atTop`: as `λ → 0`, `φ₀ → 1` and
  `φ₁ → e_ii`; on a connected graph with symmetric weights and `N` vertices, as `λ → ∞`,
  `φ₀, φ₁ → 1/N`, and the stationary state tends to the uniform distribution of the total
  production (`tendsto_stationaryState_atTop`).
* `decay_rate_eq_zero_iff`: with decay at rate `d ≥ 0`, the stationary state is
  `(1 + d)⁻¹` times the stationary state without decay at `λ / (1 + d)`.

## References

* B. Allen, J. Gore and M. A. Nowak, *Spatial dilemmas of diffusible public goods*, eLife 2
  (2013), e01169, Eqs. (1) and (3) and "Decay of the public good",
  <https://doi.org/10.7554/elife.01169>.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix

namespace Domains.Biology.Ecology.PublicGoodsDiffusion

variable {V : Type*} [Fintype V]

/-- **Public-goods diffusion equilibrium on a weighted graph.**
In the model of Allen, Gore and Nowak (2013, Eqs. (1) and (3)), cells sit at the vertices of a
finite type `V`, and `e : Matrix V V ℝ` holds the weights `e_ij = e i j`, the frequency of
diffusion from `i` to `j`. A state `s : V → ℝ` gives the production rate of each cell, `s_i = 1`
for a cooperator and `s_i = 0` for a defector in the source, and `lam` is the source's diffusion
parameter `λ`. The concentrations `ψ : V → ℝ` of the public good change at the rate
`ψ̇_i = s_i - ψ_i - λ ψ_i + λ ∑_j e_ji ψ_j` (`rate`).

`stationaryState e lam s` is the state at which this rate vanishes at every vertex, that is, at
which the stationary equations `(1 + λ) ψ_i = s_i + λ ∑_j e_ji ψ_j` hold for all `i`, when exactly
one state does, and `0` otherwise. The definition applies to every real matrix, number and state.

The retention fractions of a vertex `i` are read off the stationary state
`ψ = stationaryState e lam (Pi.single i 1)` of the state in which `i` is the only cooperator:
`φ₀ = ψ_i` (`retentionSelf`), the share of the good kept by its producer, and `φ₁ = ∑_j e_ij ψ_j`
(`retentionNeighbour`), the edge-weighted average share reaching a neighbour of the producer.

Source: B. Allen, J. Gore and M. A. Nowak, "Spatial dilemmas of diffusible public goods", eLife 2
(2013), e01169, Eqs. (1) and (3) and the definitions of `φ₀` and `φ₁`. -/
noncomputable def stationaryState (e : Matrix V V ℝ) (lam : ℝ) (s : V → ℝ) : V → ℝ :=
  open Classical in
  if h : ∃! ψ, rate e lam s ψ = 0 then h.exists.choose else 0
where
  /-- **Public-goods diffusion equation on a weighted graph.**
  `rate e lam s ψ i = s_i - ψ_i - λ ψ_i + λ ∑_j e_ji ψ_j` is the rate of change `ψ̇_i` of the
  concentration of the public good at the vertex `i`, for the weights `e`, the diffusion parameter
  `lam` (the source's `λ`), the state `s` and the concentrations `ψ` (Allen, Gore and Nowak 2013,
  Eq. (1)). -/
  rate (e : Matrix V V ℝ) (lam : ℝ) (s ψ : V → ℝ) : V → ℝ :=
    fun i => s i - ψ i - lam * ψ i + lam * ∑ j, e j i * ψ j

open stationaryState

-- The retention fraction `φ₀ = ψ_i` of the producer `i`: its concentration in the stationary state
-- in which `i` is the only cooperator.
noncomputable def retentionSelf [DecidableEq V] (e : Matrix V V ℝ) (lam : ℝ) (i : V) : ℝ :=
  stationaryState e lam (Pi.single i 1) i

-- The retention fraction `φ₁ = ∑_j e_ij ψ_j` of the producer `i`: the edge-weighted average
-- concentration at its neighbours in the stationary state in which `i` is the only cooperator.
noncomputable def retentionNeighbour [DecidableEq V] (e : Matrix V V ℝ) (lam : ℝ) (i : V) : ℝ :=
  ∑ j, e i j * stationaryState e lam (Pi.single i 1) j

variable {e : Matrix V V ℝ} {lam : ℝ}

-- The rate vanishes exactly when the stationary equations `(1 + λ) ψ_i = s_i + λ ∑_j e_ji ψ_j`
-- hold.
theorem rate_eq_zero_iff {s ψ : V → ℝ} :
    rate e lam s ψ = 0 ↔ ∀ i, (1 + lam) * ψ i = s i + lam * ∑ j, e j i * ψ j := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  simp only [rate, Pi.zero_apply]
  constructor <;> intro h <;> linarith

private theorem rate_eq_sub_mulVec [DecidableEq V] (s ψ : V → ℝ) :
    rate e lam s ψ = s - ((1 + lam) • (1 : Matrix V V ℝ) - lam • eᵀ) *ᵥ ψ := by
  ext i
  simp only [rate, Pi.sub_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  ring

private theorem entry_le_one (hnonneg : ∀ i j, 0 ≤ e i j) (hrow : ∀ i, ∑ j, e i j = 1)
    (i j : V) : e i j ≤ 1 := by
  rw [← hrow i]
  exact Finset.single_le_sum (fun k _ => hnonneg i k) (Finset.mem_univ j)

private theorem det_ne_zero [DecidableEq V] (hnonneg : ∀ i j, 0 ≤ e i j)
    (hrow : ∀ i, ∑ j, e i j = 1) (hlam : 0 ≤ lam) :
    ((1 + lam) • (1 : Matrix V V ℝ) - lam • eᵀ).det ≠ 0 := by
  apply det_ne_zero_of_sum_col_lt_diag
  intro k
  have hoff : ∀ i ∈ Finset.univ.erase k,
      ‖((1 + lam) • (1 : Matrix V V ℝ) - lam • eᵀ) i k‖ = lam * e k i := by
    intro i hi
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_ne hik,
      Matrix.transpose_apply, smul_eq_mul, smul_eq_mul, mul_zero, zero_sub, norm_neg,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlam (hnonneg k i))]
  rw [Finset.sum_congr rfl hoff, ← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ k),
    hrow k]
  have hkk : ((1 + lam) • (1 : Matrix V V ℝ) - lam • eᵀ) k k = 1 + lam - lam * e k k := by
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.transpose_apply, smul_eq_mul, smul_eq_mul, mul_one]
  have hek := entry_le_one hnonneg hrow k k
  rw [hkk, Real.norm_eq_abs, abs_of_pos (by nlinarith)]
  linarith

-- For nonnegative weights with row sums `1` and `λ ≥ 0`, the stationary equations have exactly one
-- solution for every state.
theorem existsUnique_rate_eq_zero (hnonneg : ∀ i j, 0 ≤ e i j) (hrow : ∀ i, ∑ j, e i j = 1)
    (hlam : 0 ≤ lam) (s : V → ℝ) : ∃! ψ, rate e lam s ψ = 0 := by
  classical
  have hdet := isUnit_iff_ne_zero.mpr (det_ne_zero hnonneg hrow hlam)
  refine ⟨((1 + lam) • (1 : Matrix V V ℝ) - lam • eᵀ)⁻¹ *ᵥ s, ?_, ?_⟩
  · dsimp only
    rw [rate_eq_sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec, sub_self]
  · intro ψ hψ
    rw [rate_eq_sub_mulVec, sub_eq_zero] at hψ
    rw [hψ, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

-- Under the same hypotheses, the rate vanishes exactly at the stationary state.
theorem rate_eq_zero_iff_eq_stationaryState (hnonneg : ∀ i j, 0 ≤ e i j)
    (hrow : ∀ i, ∑ j, e i j = 1)
    (hlam : 0 ≤ lam) {s ψ : V → ℝ} : rate e lam s ψ = 0 ↔ ψ = stationaryState e lam s := by
  have h := existsUnique_rate_eq_zero hnonneg hrow hlam s
  have hs : rate e lam s (stationaryState e lam s) = 0 := by
    rw [stationaryState, dite_eq_left h]
    exact h.exists.choose_spec
  exact ⟨fun hψ => h.unique hψ hs, fun hψ => hψ ▸ hs⟩

-- The stationary state is `((1 + λ) I - λ eᵀ)⁻¹ s`.
theorem stationaryState_eq_inv_mulVec [DecidableEq V] (hnonneg : ∀ i j, 0 ≤ e i j)
    (hrow : ∀ i, ∑ j, e i j = 1) (hlam : 0 ≤ lam) (s : V → ℝ) :
    stationaryState e lam s = ((1 + lam) • (1 : Matrix V V ℝ) - lam • eᵀ)⁻¹ *ᵥ s := by
  symm
  rw [← rate_eq_zero_iff_eq_stationaryState hnonneg hrow hlam, rate_eq_sub_mulVec,
    Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_ne_zero hnonneg hrow hlam)),
    Matrix.one_mulVec, sub_self]

-- The stationary state solves the stationary equations.
theorem stationaryState_recurrence (hnonneg : ∀ i j, 0 ≤ e i j) (hrow : ∀ i, ∑ j, e i j = 1)
    (hlam : 0 ≤ lam) (s : V → ℝ) (i : V) :
    (1 + lam) * stationaryState e lam s i = s i + lam * ∑ j, e j i * stationaryState e lam s j :=
  rate_eq_zero_iff.mp ((rate_eq_zero_iff_eq_stationaryState hnonneg hrow hlam).mpr rfl) i

-- Summing `∑_j e_ji x_j` over `i` gives `∑_j x_j`, as the weights out of each vertex sum to `1`.
private theorem sum_sum_mul (hrow : ∀ i, ∑ j, e i j = 1) (x : V → ℝ) :
    ∑ i, ∑ j, e j i * x j = ∑ j, x j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hrow j, one_mul]

-- The stationary state carries the total production `∑_i s_i`.
theorem sum_stationaryState (hnonneg : ∀ i j, 0 ≤ e i j) (hrow : ∀ i, ∑ j, e i j = 1)
    (hlam : 0 ≤ lam) (s : V → ℝ) : ∑ i, stationaryState e lam s i = ∑ i, s i := by
  have h : (1 + lam) * ∑ i, stationaryState e lam s i =
      ∑ i, s i + lam * ∑ i, stationaryState e lam s i := by
    rw [Finset.mul_sum,
      Finset.sum_congr rfl fun i _ => stationaryState_recurrence hnonneg hrow hlam s i,
      Finset.sum_add_distrib, ← Finset.mul_sum, sum_sum_mul hrow]
  linarith

-- The sum of the absolute values of the stationary state is at most that of the state.
theorem sum_abs_stationaryState_le (hnonneg : ∀ i j, 0 ≤ e i j) (hrow : ∀ i, ∑ j, e i j = 1)
    (hlam : 0 ≤ lam) (s : V → ℝ) : ∑ i, |stationaryState e lam s i| ≤ ∑ i, |s i| := by
  set ψ := stationaryState e lam s
  have h (i : V) : (1 + lam) * |ψ i| ≤ |s i| + lam * ∑ j, e j i * |ψ j| := by
    calc (1 + lam) * |ψ i| = |(1 + lam) * ψ i| := by
          rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + lam)]
      _ = |s i + lam * ∑ j, e j i * ψ j| := by
          rw [stationaryState_recurrence hnonneg hrow hlam s i]
      _ ≤ |s i| + |lam * ∑ j, e j i * ψ j| := abs_add_le _ _
      _ ≤ |s i| + lam * ∑ j, e j i * |ψ j| := by
        rw [abs_mul, abs_of_nonneg hlam]
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hnonneg j i)]
  have hsum : (1 + lam) * ∑ i, |ψ i| ≤ ∑ i, |s i| + lam * ∑ i, |ψ i| := by
    calc (1 + lam) * ∑ i, |ψ i| = ∑ i, (1 + lam) * |ψ i| := Finset.mul_sum _ _ _
      _ ≤ ∑ i, (|s i| + lam * ∑ j, e j i * |ψ j|) := Finset.sum_le_sum fun i _ => h i
      _ = ∑ i, |s i| + lam * ∑ i, |ψ i| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_sum_mul hrow]
  linarith

-- For symmetric weights, the stationary state of a state at most `1` is at most `1`.
theorem stationaryState_le_one (hnonneg : ∀ i j, 0 ≤ e i j) (hsymm : e.IsSymm)
    (hrow : ∀ i, ∑ j, e i j = 1) (hlam : 0 ≤ lam) {s : V → ℝ} (hs : ∀ i, s i ≤ 1) (i : V) :
    stationaryState e lam s i ≤ 1 := by
  set ψ := stationaryState e lam s
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ ψ ⟨i, Finset.mem_univ i⟩
  have hmax (a : V) : ψ a ≤ ψ p := hp a (Finset.mem_univ a)
  have hle : ∑ j, e j p * ψ j ≤ ψ p :=
    calc ∑ j, e j p * ψ j ≤ ∑ j, e j p * ψ p :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmax j) (hnonneg j p)
      _ = ψ p := by
          rw [← Finset.sum_mul, Finset.sum_congr rfl fun j _ => hsymm.apply p j, hrow p, one_mul]
  have hrec := stationaryState_recurrence hnonneg hrow hlam s p
  have : ψ p ≤ 1 := by nlinarith [hs p]
  exact (hmax i).trans this

-- `eᵀ` maps nonnegative vectors to nonnegative vectors.
private theorem pow_mulVec_nonneg [DecidableEq V] (hnonneg : ∀ i j, 0 ≤ e i j) {v : V → ℝ}
    (hv : ∀ i, 0 ≤ v i) (n : ℕ) (i : V) : 0 ≤ (eᵀ ^ n *ᵥ v) i := by
  induction n generalizing i with
  | zero => simpa using hv i
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hnonneg j i) (ih j)

-- `eᵀ` does not increase the sum of absolute values.
private theorem sum_abs_pow_mulVec_le [DecidableEq V] (hnonneg : ∀ i j, 0 ≤ e i j)
    (hrow : ∀ i, ∑ j, e i j = 1) (v : V → ℝ) (n : ℕ) : ∑ i, |(eᵀ ^ n *ᵥ v) i| ≤ ∑ i, |v i| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    refine le_trans ?_ ih
    calc ∑ i, |(eᵀ *ᵥ (eᵀ ^ n *ᵥ v)) i| ≤ ∑ i, ∑ j, e j i * |(eᵀ ^ n *ᵥ v) j| :=
          Finset.sum_le_sum fun i _ => by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hnonneg j i)]
      _ = ∑ j, |(eᵀ ^ n *ᵥ v) j| := sum_sum_mul hrow _

-- The Neumann series: the stationary state is `∑_n λⁿ (1 + λ)⁻ⁿ⁻¹ (eᵀ)ⁿ s`.
theorem hasSum_stationaryState [DecidableEq V] (hnonneg : ∀ i j, 0 ≤ e i j)
    (hrow : ∀ i, ∑ j, e i j = 1) (hlam : 0 ≤ lam) (s : V → ℝ) :
    HasSum (fun n : ℕ => (lam ^ n / (1 + lam) ^ (n + 1)) • (eᵀ ^ n *ᵥ s))
      (stationaryState e lam s) := by
  have h1 : 0 < 1 + lam := by linarith
  set z := lam / (1 + lam) with hz
  have hz0 : 0 ≤ z := div_nonneg hlam h1.le
  have hz1 : z < 1 := (div_lt_one h1).mpr (by linarith)
  set C := ∑ i, |s i|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hbound (n : ℕ) (i : V) : |(eᵀ ^ n *ᵥ s) i| ≤ C :=
    (Finset.single_le_sum (f := fun i => |(eᵀ ^ n *ᵥ s) i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (sum_abs_pow_mulVec_le hnonneg hrow s n)
  have hcoef (n : ℕ) : lam ^ n / (1 + lam) ^ (n + 1) = z ^ n / (1 + lam) := by
    rw [hz, div_pow, pow_succ]
    field_simp
  set f := fun n : ℕ => (lam ^ n / (1 + lam) ^ (n + 1)) • (eᵀ ^ n *ᵥ s) with hf
  have hnorm : Summable fun n => ‖f n‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one hz0 hz1).mul_left (C / (1 + lam)))
    rw [hf, norm_smul, hcoef, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (pow_nonneg hz0 n) h1.le)]
    have : ‖eᵀ ^ n *ᵥ s‖ ≤ C :=
      (pi_norm_le_iff_of_nonneg hC).mpr fun i => by rw [Real.norm_eq_abs]; exact hbound n i
    calc z ^ n / (1 + lam) * ‖eᵀ ^ n *ᵥ s‖ ≤ z ^ n / (1 + lam) * C := by gcongr
      _ = C / (1 + lam) * z ^ n := by ring
  have hS : Summable f := hnorm.of_norm
  have hSi (i : V) : Summable fun n => f n i := Pi.summable.mp hS i
  -- The sum solves the stationary equations, so it is the stationary state.
  suffices hrate : rate e lam s (∑' n, f n) = 0 by
    rw [← (rate_eq_zero_iff_eq_stationaryState hnonneg hrow hlam).mp hrate]
    exact hS.hasSum
  rw [rate_eq_zero_iff]
  intro i
  have hsucc (n : ℕ) : f (n + 1) i = z * ∑ j, e j i * f n j := by
    have hpow : (eᵀ ^ (n + 1) *ᵥ s) i = ∑ j, e j i * (eᵀ ^ n *ᵥ s) j := by
      rw [pow_succ' eᵀ n, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    simp only [hf, Pi.smul_apply, smul_eq_mul, hcoef, hpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h0 : f 0 i = s i / (1 + lam) := by
    simp only [hf, Pi.smul_apply, smul_eq_mul, pow_zero, zero_add, pow_one, Matrix.one_mulVec]
    ring
  rw [Pi.tsum_apply hS, (hSi i).tsum_eq_zero_add, h0]
  simp_rw [hsucc]
  rw [tsum_mul_left, Summable.tsum_finsetSum fun j _ => (hSi j).mul_left (e j i)]
  simp_rw [tsum_mul_left]
  simp_rw [← Pi.tsum_apply hS]
  rw [hz]
  field_simp

-- The stationary state of a nonnegative state is nonnegative.
theorem stationaryState_nonneg (hnonneg : ∀ i j, 0 ≤ e i j) (hrow : ∀ i, ∑ j, e i j = 1)
    (hlam : 0 ≤ lam) {s : V → ℝ} (hs : ∀ i, 0 ≤ s i) (i : V) : 0 ≤ stationaryState e lam s i := by
  classical
  exact (Pi.hasSum.mp (hasSum_stationaryState hnonneg hrow hlam s) i).nonneg fun n =>
    mul_nonneg (div_nonneg (pow_nonneg hlam n) (pow_nonneg (by linarith) _))
      (pow_mulVec_nonneg hnonneg hs n i)

-- For symmetric weights, the stationary equation at the producer gives `(1 + λ) φ₀ = 1 + λ φ₁`.
theorem one_add_mul_retentionSelf [DecidableEq V] (hnonneg : ∀ i j, 0 ≤ e i j)
    (hsymm : e.IsSymm) (hrow : ∀ i, ∑ j, e i j = 1) (hlam : 0 ≤ lam) (i : V) :
    (1 + lam) * retentionSelf e lam i = 1 + lam * retentionNeighbour e lam i := by
  rw [retentionSelf, retentionNeighbour, stationaryState_recurrence hnonneg hrow hlam,
    Pi.single_eq_same]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by rw [hsymm.apply i j]

-- A permutation of the vertices that preserves the weights carries stationary states to
-- stationary states.
theorem stationaryState_comp_equiv (hnonneg : ∀ i j, 0 ≤ e i j) (hrow : ∀ i, ∑ j, e i j = 1)
    (hlam : 0 ≤ lam) (σ : V ≃ V) (hσ : ∀ a b, e (σ a) (σ b) = e a b) (s : V → ℝ) :
    stationaryState e lam (s ∘ σ) = stationaryState e lam s ∘ σ := by
  symm
  rw [← rate_eq_zero_iff_eq_stationaryState hnonneg hrow hlam, rate_eq_zero_iff]
  intro i
  simp only [Function.comp_apply]
  rw [stationaryState_recurrence hnonneg hrow hlam s (σ i),
    ← Equiv.sum_comp σ (fun j => e j (σ i) * stationaryState e lam s j)]
  simp only [hσ]

-- A permutation of the vertices that preserves the weights preserves `φ₀` and `φ₁`.
theorem retention_apply_equiv [DecidableEq V] (hnonneg : ∀ i j, 0 ≤ e i j)
    (hrow : ∀ i, ∑ j, e i j = 1) (hlam : 0 ≤ lam) (σ : V ≃ V)
    (hσ : ∀ a b, e (σ a) (σ b) = e a b) (i : V) :
    retentionSelf e lam (σ i) = retentionSelf e lam i ∧
      retentionNeighbour e lam (σ i) = retentionNeighbour e lam i := by
  have hsingle : (Pi.single (σ i) (1 : ℝ) : V → ℝ) ∘ σ = Pi.single i 1 := by
    funext a
    simp [Pi.single_apply, σ.injective.eq_iff]
  have h := stationaryState_comp_equiv hnonneg hrow hlam σ hσ (Pi.single (σ i) 1)
  rw [hsingle] at h
  constructor
  · rw [retentionSelf, retentionSelf, h, Function.comp_apply]
  · rw [retentionNeighbour, retentionNeighbour, h,
      ← Equiv.sum_comp σ (fun j => e (σ i) j * stationaryState e lam (Pi.single (σ i) 1) j)]
    simp only [hσ, Function.comp_apply]

-- When, for any two vertices, a permutation that preserves the weights takes the first to the
-- second (as on the source's bi-transitive graphs), `φ₀` and `φ₁` do not depend on the producer.
theorem retention_eq_of_transitive [DecidableEq V] (hnonneg : ∀ i j, 0 ≤ e i j)
    (hrow : ∀ i, ∑ j, e i j = 1) (hlam : 0 ≤ lam)
    (htrans : ∀ i j, ∃ σ : V ≃ V, (∀ a b, e (σ a) (σ b) = e a b) ∧ σ i = j) (i j : V) :
    retentionSelf e lam i = retentionSelf e lam j ∧
      retentionNeighbour e lam i = retentionNeighbour e lam j := by
  obtain ⟨σ, hσ, rfl⟩ := htrans i j
  obtain ⟨h1, h2⟩ := retention_apply_equiv hnonneg hrow hlam σ hσ i
  exact ⟨h1.symm, h2.symm⟩

-- As `λ → 0`, the stationary state tends to the state itself: the good stays with its producers.
theorem tendsto_stationaryState_nhdsGT_zero (hnonneg : ∀ i j, 0 ≤ e i j)
    (hrow : ∀ i, ∑ j, e i j = 1) (s : V → ℝ) :
    Tendsto (fun lam => stationaryState e lam s) (𝓝[>] 0) (𝓝 s) := by
  rw [tendsto_pi_nhds]
  intro i
  set C := ∑ j, |s j|
  have hb (lam : ℝ) (hlam : 0 < lam) : |stationaryState e lam s i - s i| ≤ 2 * C * lam := by
    set ψ := stationaryState e lam s
    have hrec := stationaryState_recurrence hnonneg hrow hlam.le s i
    have hl1 := sum_abs_stationaryState_le hnonneg hrow hlam.le s
    have hψi : |ψ i| ≤ ∑ j, |ψ j| :=
      Finset.single_le_sum (f := fun j => |ψ j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have hsum : |∑ j, e j i * ψ j| ≤ ∑ j, |ψ j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_of_nonneg (hnonneg j i)]
      exact mul_le_of_le_one_left (abs_nonneg _) (entry_le_one hnonneg hrow j i)
    have heq : ψ i - s i = lam * (∑ j, e j i * ψ j - ψ i) := by linarith
    rw [heq, abs_mul, abs_of_pos hlam]
    calc lam * |∑ j, e j i * ψ j - ψ i| ≤ lam * (|∑ j, e j i * ψ j| + |ψ i|) := by
          gcongr
          exact abs_sub _ _
      _ ≤ lam * (C + C) := by gcongr <;> linarith
      _ = 2 * C * lam := by ring
  have h0 : Tendsto (fun lam : ℝ => 2 * C * lam) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun lam : ℝ => 2 * C * lam) (𝓝 0) (𝓝 (2 * C * 0)) :=
      tendsto_id.const_mul _
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  rw [Real.norm_eq_abs]
  exact hb lam hlam

-- As `λ → 0`, `φ₀ → 1` and `φ₁ → e_ii`, which is `0` on a graph without loops.
theorem tendsto_retention_nhdsGT_zero [DecidableEq V] (hnonneg : ∀ i j, 0 ≤ e i j)
    (hrow : ∀ i, ∑ j, e i j = 1) (i : V) :
    Tendsto (fun lam => retentionSelf e lam i) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun lam => retentionNeighbour e lam i) (𝓝[>] 0) (𝓝 (e i i)) := by
  have h := tendsto_stationaryState_nhdsGT_zero hnonneg hrow (Pi.single i 1)
  constructor
  · simpa [retentionSelf] using tendsto_pi_nhds.mp h i
  · have : Tendsto (fun lam => ∑ j, e i j * stationaryState e lam (Pi.single i 1) j) (𝓝[>] 0)
        (𝓝 (∑ j, e i j * (Pi.single i (1 : ℝ) : V → ℝ) j)) :=
      tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.mp h j).const_mul _
    change Tendsto (fun lam => ∑ j, e i j * stationaryState e lam (Pi.single i 1) j) _ _
    simpa [Pi.single_apply] using this

-- On a connected graph with symmetric nonnegative weights and row sums `1`, a function equal to
-- its weighted average over the neighbours of each vertex is constant.
private theorem eq_of_harmonic (hnonneg : ∀ i j, 0 ≤ e i j) (hsymm : e.IsSymm)
    (hrow : ∀ i, ∑ j, e i j = 1) (hconn : (SimpleGraph.fromRel fun i j => 0 < e i j).Connected)
    {u : V → ℝ} (hu : ∀ i, u i = ∑ j, e i j * u j) (i j : V) : u i = u j := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  have hmax (a : V) : u a ≤ u p := hp a (Finset.mem_univ a)
  have hstep (a b : V) (ha : u a = u p) (hab : 0 < e a b) : u b = u p := by
    have hsum : ∑ k, e a k * (u p - u k) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hrow a, one_mul, ← hu a, ha, sub_self]
    have hb := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (hnonneg a k) (sub_nonneg.mpr (hmax k))).mp hsum b (Finset.mem_univ b)
    have := (mul_eq_zero.mp hb).resolve_left hab.ne'
    linarith
  have hreach (v : V) : u v = u p := by
    have hr := (SimpleGraph.reachable_iff_reflTransGen p v).mp (hconn.preconnected p v)
    induction hr with
    | refl => rfl
    | tail _ hbc ih =>
      rw [SimpleGraph.fromRel_adj] at hbc
      obtain ⟨-, h | h⟩ := hbc
      · exact hstep _ _ ih h
      · exact hstep _ _ ih (by rwa [hsymm.apply])
  rw [hreach i, hreach j]

-- On a connected graph with symmetric weights, as `λ → ∞`, the stationary state tends to the
-- total production `∑_j s_j` spread evenly over the `N` vertices.
theorem tendsto_stationaryState_atTop (hnonneg : ∀ i j, 0 ≤ e i j) (hsymm : e.IsSymm)
    (hrow : ∀ i, ∑ j, e i j = 1) (hconn : (SimpleGraph.fromRel fun i j => 0 < e i j).Connected)
    (s : V → ℝ) :
    Tendsto (fun lam => stationaryState e lam s) atTop
      (𝓝 fun _ => (∑ j, s j) / Fintype.card V) := by
  have hne : Nonempty V := hconn.nonempty
  have hN : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  set m := (∑ j, s j) / (Fintype.card V : ℝ) with hm
  let Φ : (V → ℝ) →ₗ[ℝ] (V → ℝ) × ℝ :=
    (LinearMap.id - Matrix.mulVecLin e).prod (∑ i, LinearMap.proj i)
  have hΦ (u : V → ℝ) : Φ u = (u - e *ᵥ u, ∑ i, u i) := by
    simp [Φ]
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [hΦ, Prod.mk_eq_zero, sub_eq_zero] at hu
    obtain ⟨h1, h2⟩ := hu
    have hharm (i : V) : u i = ∑ j, e i j * u j := by
      have := congr_fun h1 i
      simpa [Matrix.mulVec, dotProduct] using this
    obtain ⟨p⟩ := hne
    have hconst (i : V) : u i = u p := eq_of_harmonic hnonneg hsymm hrow hconn hharm i p
    have hsum : (Fintype.card V : ℝ) * u p = 0 := by
      rw [← h2, Finset.sum_congr rfl fun i _ => hconst i, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    funext i
    rw [hconst i, Pi.zero_apply]
    exact (mul_eq_zero.mp hsum).resolve_left hN.ne'
  obtain ⟨K, -, hK⟩ := Φ.injective_iff_antilipschitz.mp hinj
  set C := ∑ j, |s j|
  have hbound (lam : ℝ) (hlam : 0 < lam) :
      ‖stationaryState e lam s - fun _ => m‖ ≤ K * ((‖s‖ + C) / lam) := by
    set ψ := stationaryState e lam s
    have hΦu : Φ (ψ - fun _ => m) = (lam⁻¹ • (s - ψ), 0) := by
      rw [hΦ]
      congr 1
      · funext i
        have hrec := stationaryState_recurrence hnonneg hrow hlam.le s i
        have hcol : (e *ᵥ (ψ - fun _ => m)) i = ∑ j, e j i * ψ j - m := by
          simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
            ← Finset.sum_mul, hrow i, one_mul]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by rw [hsymm.apply i j]
        rw [Pi.sub_apply, hcol, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.sub_apply]
        field_simp
        linarith
      · simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        rw [sum_stationaryState hnonneg hrow hlam.le s, hm]
        field_simp
        ring
    have hψ : ‖ψ‖ ≤ C := (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr
      fun i => by
        rw [Real.norm_eq_abs]
        exact (Finset.single_le_sum (f := fun j => |ψ j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)).trans (sum_abs_stationaryState_le hnonneg hrow hlam.le s)
    have hle := hK.le_mul_norm (map_zero Φ) (ψ - fun _ => m)
    rw [hΦu] at hle
    refine hle.trans ?_
    gcongr
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hlam, div_eq_inv_mul]
    gcongr
    exact (norm_sub_le _ _).trans (by gcongr)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun lam : ℝ => (K : ℝ) * ((‖s‖ + C) / lam)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).const_mul (K : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [eventually_gt_atTop 0] with lam hlam
  exact hbound lam hlam

-- On a connected graph with symmetric weights and `N` vertices, as `λ → ∞`, `φ₀ → 1/N` and
-- `φ₁ → 1/N`.
theorem tendsto_retention_atTop [DecidableEq V] (hnonneg : ∀ i j, 0 ≤ e i j) (hsymm : e.IsSymm)
    (hrow : ∀ i, ∑ j, e i j = 1) (hconn : (SimpleGraph.fromRel fun i j => 0 < e i j).Connected)
    (i : V) :
    Tendsto (fun lam => retentionSelf e lam i) atTop (𝓝 (1 / Fintype.card V)) ∧
      Tendsto (fun lam => retentionNeighbour e lam i) atTop (𝓝 (1 / Fintype.card V)) := by
  have h := tendsto_stationaryState_atTop hnonneg hsymm hrow hconn (Pi.single i 1)
  have hsum : ∑ j, (Pi.single i (1 : ℝ) : V → ℝ) j = 1 := by simp
  rw [hsum] at h
  constructor
  · exact tendsto_pi_nhds.mp h i
  · have : Tendsto (fun lam => ∑ j, e i j * stationaryState e lam (Pi.single i 1) j) atTop
        (𝓝 (∑ j, e i j * (1 / Fintype.card V))) :=
      tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.mp h j).const_mul _
    rwa [← Finset.sum_mul, hrow i, one_mul] at this

-- With decay at rate `d ≥ 0`, `ψ` is stationary for
-- `ψ̇_i = s_i - ψ_i - d ψ_i - λ ψ_i + λ ∑_j e_ji ψ_j` exactly when `(1 + d) ψ` is the stationary
-- state without decay at `λ / (1 + d)`.
theorem decay_rate_eq_zero_iff (hnonneg : ∀ i j, 0 ≤ e i j) (hrow : ∀ i, ∑ j, e i j = 1)
    (hlam : 0 ≤ lam) {d : ℝ} (hd : 0 ≤ d) (s ψ : V → ℝ) :
    (∀ i, s i - ψ i - d * ψ i - lam * ψ i + lam * ∑ j, e j i * ψ j = 0) ↔
      ψ = (1 + d)⁻¹ • stationaryState e (lam / (1 + d)) s := by
  have h1 : 0 < 1 + d := by linarith
  rw [eq_inv_smul_iff₀ h1.ne',
    ← rate_eq_zero_iff_eq_stationaryState hnonneg hrow (div_nonneg hlam h1.le),
    rate_eq_zero_iff]
  refine forall_congr' fun i => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ j, e j i * ((1 + d) * ψ j) = (1 + d) * ∑ j, e j i * ψ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  have key : (1 + lam / (1 + d)) * ((1 + d) * ψ i) = (1 + d + lam) * ψ i := by
    field_simp
  have key2 : lam / (1 + d) * ((1 + d) * ∑ j, e j i * ψ j) = lam * ∑ j, e j i * ψ j := by
    field_simp
  rw [key, key2]
  constructor <;> intro h <;> linarith

/-- **Public-goods diffusion on a weighted graph: stationary state and retention fractions.**
Let `V` be a finite set of vertices, let the weights `e : Matrix V V ℝ` be nonnegative and
symmetric, `e_ij = e_ji`, with `e_ii = 0` and `∑_j e_ij = 1` at every vertex, let the graph that
joins `i` and `j` when `e_ij > 0` be connected, and let `N` be the number of vertices. Suppose
that for any two vertices `i` and `j` some permutation `σ` of the vertices with
`e (σ a) (σ b) = e a b` for all `a` and `b` takes `i` to `j`. The source assumes bi-transitive
symmetry, which makes the weights symmetric and the graph vertex-transitive in this sense; the
theorem assumes these two consequences of it.

For every `λ > 0` (`lam`) and every state `s : V → ℝ`, with `ψ = stationaryState e λ s`:

* the rate of change of a state `x` vanishes at every vertex exactly when
  `(1 + λ) x_i = s_i + λ ∑_j e_ji x_j` for all `i`, and these equations hold exactly when `x = ψ`,
  so that they have exactly one solution, `ψ`;
* `ψ = ((1 + λ) I - λ eᵀ)⁻¹ s`, and `ψ` is the sum of the series `∑_n λⁿ (1 + λ)⁻ⁿ⁻¹ (eᵀ)ⁿ s`;
* `∑_i ψ_i = ∑_i s_i`, and if `0 ≤ s_i ≤ 1` for all `i`, as for the source's states with
  `s_i ∈ {0, 1}`, then `0 ≤ ψ_i ≤ 1` for all `i`;
* with decay at rate `d ≥ 0`, a state `x` satisfies `s_i - x_i - d x_i - λ x_i + λ ∑_j e_ji x_j = 0`
  for all `i` exactly when `x = (1 + d)⁻¹ stationaryState e (λ / (1 + d)) s`.

For `λ > 0` and a vertex `i`, let `ψ = stationaryState e λ (Pi.single i 1)` be the stationary
state of the state in which only `i` cooperates; the retention fractions of `i` are
`φ₀ = ψ_i` (`retentionSelf e λ i`) and `φ₁ = ∑_k e_ik ψ_k` (`retentionNeighbour e λ i`). For
every `λ > 0` and all vertices `i` and `j`, `(1 + λ) φ₀ = 1 + λ φ₁`, and `φ₀` and `φ₁` take the
same values at `j` as at `i`.

For every vertex `i`, as `λ → 0` from above, `φ₀ → 1`, `φ₁ → 0` and `stationaryState e λ s → s`
for every state `s`; as `λ → ∞`, `φ₀ → 1/N`, `φ₁ → 1/N`, and `stationaryState e λ s` tends to the
constant state `(∑_j s_j) / N` for every state `s`.

Source: B. Allen, J. Gore and M. A. Nowak, "Spatial dilemmas of diffusible public goods", eLife 2
(2013), e01169: Eq. (1), Eq. (3) with the identity `(1 + λ) φ₀ = 1 + λ φ₁`, the definitions of `φ₀`
and `φ₁`, the generating-function formula for `ψ`, and "Decay of the public good". -/
theorem stationaryState_spec [DecidableEq V] (hnonneg : ∀ i j, 0 ≤ e i j) (hsymm : e.IsSymm)
    (hdiag : ∀ i, e i i = 0) (hrow : ∀ i, ∑ j, e i j = 1)
    (hconn : (SimpleGraph.fromRel fun i j => 0 < e i j).Connected)
    (htrans : ∀ i j, ∃ σ : V ≃ V, (∀ a b, e (σ a) (σ b) = e a b) ∧ σ i = j) :
    (∀ lam : ℝ, 0 < lam → ∀ s : V → ℝ,
      (∀ x : V → ℝ, rate e lam s x = 0 ↔ ∀ i, (1 + lam) * x i = s i + lam * ∑ j, e j i * x j) ∧
      (∀ x : V → ℝ, (∀ i, (1 + lam) * x i = s i + lam * ∑ j, e j i * x j) ↔
        x = stationaryState e lam s) ∧
      stationaryState e lam s = ((1 + lam) • (1 : Matrix V V ℝ) - lam • eᵀ)⁻¹ *ᵥ s ∧
      HasSum (fun n : ℕ => (lam ^ n / (1 + lam) ^ (n + 1)) • (eᵀ ^ n *ᵥ s))
        (stationaryState e lam s) ∧
      ∑ i, stationaryState e lam s i = ∑ i, s i ∧
      ((∀ i, 0 ≤ s i ∧ s i ≤ 1) →
        ∀ i, 0 ≤ stationaryState e lam s i ∧ stationaryState e lam s i ≤ 1) ∧
      ∀ d : ℝ, 0 ≤ d → ∀ x : V → ℝ,
        (∀ i, s i - x i - d * x i - lam * x i + lam * ∑ j, e j i * x j = 0) ↔
          x = (1 + d)⁻¹ • stationaryState e (lam / (1 + d)) s) ∧
    (∀ lam : ℝ, 0 < lam → ∀ i j : V,
      (1 + lam) * retentionSelf e lam i = 1 + lam * retentionNeighbour e lam i ∧
      retentionSelf e lam j = retentionSelf e lam i ∧
      retentionNeighbour e lam j = retentionNeighbour e lam i) ∧
    ∀ i : V,
      Tendsto (fun lam => retentionSelf e lam i) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun lam => retentionNeighbour e lam i) (𝓝[>] 0) (𝓝 0) ∧
      (∀ s : V → ℝ, Tendsto (fun lam => stationaryState e lam s) (𝓝[>] 0) (𝓝 s)) ∧
      Tendsto (fun lam => retentionSelf e lam i) atTop (𝓝 (1 / Fintype.card V)) ∧
      Tendsto (fun lam => retentionNeighbour e lam i) atTop (𝓝 (1 / Fintype.card V)) ∧
      ∀ s : V → ℝ, Tendsto (fun lam => stationaryState e lam s) atTop
        (𝓝 fun _ => (∑ j, s j) / Fintype.card V) := by
  refine ⟨fun lam hlam s => ⟨fun x => rate_eq_zero_iff, fun x => ?_,
      stationaryState_eq_inv_mulVec hnonneg hrow hlam.le s,
      hasSum_stationaryState hnonneg hrow hlam.le s,
      sum_stationaryState hnonneg hrow hlam.le s,
      fun hs i => ⟨stationaryState_nonneg hnonneg hrow hlam.le (fun j => (hs j).1) i,
        stationaryState_le_one hnonneg hsymm hrow hlam.le (fun j => (hs j).2) i⟩,
      fun d hd x => decay_rate_eq_zero_iff hnonneg hrow hlam.le hd s x⟩,
    fun lam hlam i j => ?_, fun i => ?_⟩
  · exact rate_eq_zero_iff.symm.trans (rate_eq_zero_iff_eq_stationaryState hnonneg hrow hlam.le)
  · obtain ⟨h1, h2⟩ := retention_eq_of_transitive hnonneg hrow hlam.le htrans j i
    exact ⟨one_add_mul_retentionSelf hnonneg hsymm hrow hlam.le i, h1, h2⟩
  · obtain ⟨hzero, hzero'⟩ := tendsto_retention_nhdsGT_zero hnonneg hrow i
    obtain ⟨hinf, hinf'⟩ := tendsto_retention_atTop hnonneg hsymm hrow hconn i
    rw [hdiag i] at hzero'
    exact ⟨hzero, hzero', tendsto_stationaryState_nhdsGT_zero hnonneg hrow, hinf, hinf',
      tendsto_stationaryState_atTop hnonneg hsymm hrow hconn⟩

end Domains.Biology.Ecology.PublicGoodsDiffusion
