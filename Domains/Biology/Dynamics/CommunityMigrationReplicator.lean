/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.BoundaryESSStabilityIsESSIffIsLocallySuperior
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.ThresholdBarrier
import MathlibExt.LinearAlgebra.Matrix.Irreducible
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field

/-!
# Replicator dynamics with migration on a community network

A population plays actions `i : A` and is divided into communities `h : H`; `x i h ≥ 0` is the
fraction of the population that is in community `h` and plays `i`, the entries sum to `1`,
`η_h = Σ_i x_{ih}` is the density of community `h` and `y = (Σ_h x_{ih})_i` is the population
state. Communities interact with strengths `W_{hk}`, individuals earn rewards `r_i(y)`, and they
move from `h` to `k` at rates `μ_{hk}`. The state evolves by `x' = field W r μ x`: a closed
migration process, which carries the members of a community without changing their actions, plus
the replicator equation on the community network. `IsSolution W r μ x` says that `x` is such a
solution for `t ≥ 0`, with migration rates `μ t` at time `t`.

## Main definitions

* `field W r μ x`: the right-hand side `(Σ_k μ_{kh} x_{ik} - x_{ih} Σ_k μ_{hk}) +
  η_h Σ_k x_{ik} W_{hk} r_i(y) - x_{ih} Σ_j Σ_k x_{jk} W_{hk} r_j(y)`.
* `IsSolution W r μ x`: `x` is a nonnegative solution with entries summing to `1`, for `t ≥ 0`.

## Main results

* `isLocallySuperior_stable`: for an irreducible, symmetric, nonnegative interaction matrix
  with positive diagonal, two actions with rewards `r(y) = M y`, any migration rates, and a state
  `p` that is locally superior for `M` (the evolutionarily stable state of the source's
  Definition 2):
  1. `p` is Lyapunov stable for the population state;
  2. among the solutions whose community densities all stay at least some `c > 0`, `p` attracts
     the population state from a neighbourhood of `p`;
  3. if `p` is interior, it attracts the population state of every such solution that starts
     with both actions present.

  The neighbourhoods depend neither on the migration rates nor on `c`.

## Corrections to the source

Govaert, Zino and Tegling (Theorem 2) state clauses 2 and 3 without the lower bound on the
community densities. Without it they fail, and so do their Theorem 1 and Corollary 1.1. Take three
communities `0`, `1`, `2` in a path (`W_{02} = W_{20} = 0`, all other entries positive), no
migration, community `1` empty, community `0` playing only action `0` and community `2` only
action `1`. The state is an equilibrium whose population state is mixed and can lie arbitrarily
close to an interior evolutionarily stable state without converging to it; it need not be a
restricted Nash equilibrium; and the compositions of communities `0` and `2` differ from the
population state although their densities stay positive. In the proof of Theorem 2 the source
states `sgn(x_{i'} W x_{j'}ᵀ) = sgn(y_i y_j)`, where `x_{i'}` is the row of action `i`; at this
state the left-hand side is `0` and the right-hand side `1`. The tests check this equilibrium.
Theorem 1 and Corollary 1.1 are not stated here.

## Implementation notes

Govaert, Zino and Tegling take the migration rates to be `μ_{hk} = λ_{hk} φ_{hk}(x)`, with a
constant `λ ≥ 0` and an environmental response `φ ≥ 0`; along a solution these are the functions
of time `t ↦ λ_{hk} φ_{hk}(x(t))`, and functions of time also cover their dynamic environmental
responses. In `isLocallySuperior_stable` the neighbourhoods are chosen before the migration rates,
so the theorem applies to rates that depend on the solution.

`IsSolution` assumes that the entries stay nonnegative. In the source, the positivity of the
rewards (Assumption 2) is what makes the dynamics keep them nonnegative; with rewards of other
signs, a state of the simplex need not start such a solution. `isLocallySuperior_stable` needs no
sign condition on the rewards.

For two actions and symmetric `W`, migration leaves the population state unchanged and
`y_0' = ((M y)_0 - (M y)_1) Σ_{a,b} x_{0a} W_{ab} x_{1b}`. Local superiority makes
`(p_0 - y_0) ((M y)_0 - (M y)_1) > 0` near `p_0`, so `(y_0 - p_0)²` does not increase there,
whatever the community structure. When every density is at least `c`, irreducibility gives an
interacting pair of communities across every cut, so `Σ_{a,b} x_{0a} W_{ab} x_{1b} ≥ κ y_0 y_1`
for some `κ > 0` depending on `W` and `c`, and `(y_0 - p_0)²` decreases at a rate bounded below
away from `p_0`. At an interior `p`, `(M y)_0 - (M y)_1 = s (y_0 - p_0)` with `s < 0`, so the
share of action `0` never crosses `p_0`.

## References

* A. Govaert, L. Zino and E. Tegling, *Population games on dynamic community networks*,
  IEEE Control Syst. Lett. 6 (2022) 2695–2700; numbering of arXiv:2203.00371v1 (the version
  read): Section II (equations (1)–(3) and (6), Assumptions 1 and 2), Theorem 1, Corollary 1.1,
  Definition 2 and Theorem 2.
-/

@[expose] public section

open Set Finset Filter Topology Matrix
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted (IsLocallySuperior simplex)

namespace Domains.Biology.Dynamics.CommunityMigrationReplicator

variable {A H : Type*} [Fintype A] [Fintype H]

/-- **Replicator dynamics with migration on a community network.** For an interaction matrix
`W` between communities, rewards `r : ℝ^A → ℝ^A` and migration rates `μ h k` from community `h`
to community `k`, the vector field on states `x : A → H → ℝ` (`x i h` is the fraction of the
population that is in community `h` and plays action `i`) given by
`(Σ_k μ_{kh} x_{ik} - x_{ih} Σ_k μ_{hk}) + η_h Σ_k x_{ik} W_{hk} r_i(y) -
x_{ih} Σ_j Σ_k x_{jk} W_{hk} r_j(y)`, where `η_h = Σ_j x_{jh}` is the density of community `h`
and `y = (Σ_l x_{il})_i` is the population state.

Source: A. Govaert, L. Zino and E. Tegling, IEEE Control Syst. Lett. 6 (2022) 2695–2700,
numbering of arXiv:2203.00371v1 (the version read): Section II, equations (2), (3) and (6). -/
def field (W : Matrix H H ℝ) (r : (A → ℝ) → A → ℝ) (μ : H → H → ℝ) (x : A → H → ℝ) :
    A → H → ℝ := fun i h =>
  (∑ k, μ k h * x i k - x i h * ∑ k, μ h k) +
    ((∑ j, x j h) * ∑ k, x i k * W h k * r (fun j => ∑ l, x j l) i -
      x i h * ∑ j, ∑ k, x j k * W h k * r (fun j => ∑ l, x j l) j)

/-- **Solution of replicator dynamics with migration.** For an interaction matrix `W`, rewards
`r` and migration rates `μ t h k` from community `h` to community `k` at time `t`, a curve
`x : ℝ → A → H → ℝ` is a solution when, at every `t ≥ 0`, each entry `x t i h` is nonnegative,
the entries sum to `1`, and `s ↦ x s i h` has derivative `field W r (μ t) (x t) i h` at `t`.

Source: A. Govaert, L. Zino and E. Tegling, IEEE Control Syst. Lett. 6 (2022) 2695–2700,
numbering of arXiv:2203.00371v1 (the version read): Section II, equations (1), (3) and (6). -/
structure IsSolution (W : Matrix H H ℝ) (r : (A → ℝ) → A → ℝ) (μ : ℝ → H → H → ℝ)
    (x : ℝ → A → H → ℝ) : Prop where
  /-- Each entry has the derivative the field gives. -/
  hasDerivAt : ∀ t, 0 ≤ t → ∀ i h, HasDerivAt (fun s => x s i h) (field W r (μ t) (x t) i h) t
  /-- The entries are nonnegative. -/
  nonneg : ∀ t, 0 ≤ t → ∀ i h, 0 ≤ x t i h
  /-- The entries sum to `1`. -/
  sum_eq_one : ∀ t, 0 ≤ t → ∑ i, ∑ h, x t i h = 1

-- Migration moves the members of a community without changing their actions, so it leaves the
-- population state unchanged: its contributions sum to `0` over the communities.
private theorem sum_migration (μ : H → H → ℝ) (x : H → ℝ) :
    ∑ h, (∑ k, μ k h * x k - x h * ∑ k, μ h k) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero, Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => by ring

-- For two actions and a symmetric interaction matrix, the population share of action `0` moves
-- at rate `(r_0(y) - r_1(y)) Σ_{a,b} x_{0a} W_{ab} x_{1b}`.
private theorem sum_field_zero {W : Matrix H H ℝ} (hWs : Wᵀ = W) (r : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (μ : H → H → ℝ) (x : Fin 2 → H → ℝ) :
    ∑ h, field W r μ x 0 h = (r (fun j => ∑ l, x j l) 0 - r (fun j => ∑ l, x j l) 1) *
      ∑ a, ∑ b, x 0 a * W a b * x 1 b := by
  set y : Fin 2 → ℝ := fun j => ∑ l, x j l
  have hsym : ∀ a b, W b a = W a b := fun a b => by
    have := congrFun (congrFun hWs a) b
    simpa [Matrix.transpose_apply] using this
  have hsel : ∀ h, (∑ j, x j h) * ∑ k, x 0 k * W h k * r y 0 -
      x 0 h * ∑ j, ∑ k, x j k * W h k * r y j =
      r y 0 * (x 1 h * ∑ k, x 0 k * W h k) - r y 1 * (x 0 h * ∑ k, x 1 k * W h k) := fun h => by
    simp only [Fin.sum_univ_two, ← Finset.sum_mul]
    ring
  simp only [field]
  rw [Finset.sum_add_distrib, sum_migration, zero_add, Finset.sum_congr rfl fun h _ => hsel h,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : ∑ h, x 1 h * ∑ k, x 0 k * W h k = ∑ a, ∑ b, x 0 a * W a b * x 1 b := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [hsym]; ring
  have h2 : ∑ h, x 0 h * ∑ k, x 1 k * W h k = ∑ a, ∑ b, x 0 a * W a b * x 1 b := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h1, h2]
  ring

-- Along a solution for two actions and a symmetric interaction matrix, the population share
-- of action `0` has derivative `(r_0(y) - r_1(y)) Σ_{a,b} x_{0a} W_{ab} x_{1b}` at `t ≥ 0`.
private theorem IsSolution.hasDerivAt_share {W : Matrix H H ℝ} (hWs : Wᵀ = W)
    {r : (Fin 2 → ℝ) → Fin 2 → ℝ} {μ : ℝ → H → H → ℝ} {x : ℝ → Fin 2 → H → ℝ}
    (hx : IsSolution W r μ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => ∑ h, x s 0 h)
      ((r (fun j => ∑ l, x t j l) 0 - r (fun j => ∑ l, x t j l) 1) *
        ∑ a, ∑ b, x t 0 a * W a b * x t 1 b) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun h _ => hx.hasDerivAt t ht 0 h
  rwa [sum_field_zero hWs] at h

-- For `W ≥ 0` and `x ≥ 0`, the interaction between the two actions is nonnegative.
private theorem interaction_nonneg {W : Matrix H H ℝ} (hW : ∀ a b, 0 ≤ W a b)
    {x : Fin 2 → H → ℝ} (hx : ∀ i h, 0 ≤ x i h) : 0 ≤ ∑ a, ∑ b, x 0 a * W a b * x 1 b :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hx 0 a) (hW a b)) (hx 1 b)

-- For an irreducible (so nonnegative) symmetric `W` with positive diagonal and `c > 0`, at every
-- state with nonnegative entries summing to `1` and all community densities at least `c`, the
-- interaction between the two actions is at least `κ y_0 y_1` for a constant `κ > 0` depending
-- on `W` and `c` only (irreducibility gives an interacting pair of communities across every cut).
private theorem exists_interaction_lower_bound {W : Matrix H H ℝ} (hW : W.IsIrreducible)
    (hWd : ∀ h, 0 < W h h) (hWs : Wᵀ = W) {c : ℝ} (hc : 0 < c) :
    ∃ κ > 0, ∀ x : Fin 2 → H → ℝ, (∀ i h, 0 ≤ x i h) → ∑ i, ∑ h, x i h = 1 →
      (∀ h, c ≤ x 0 h + x 1 h) →
        κ * (∑ h, x 0 h) * (∑ h, x 1 h) ≤ ∑ a, ∑ b, x 0 a * W a b * x 1 b := by
  classical
  rcases isEmpty_or_nonempty H with hH | hH
  · exact ⟨1, one_pos, fun x _ h1 _ => by simp at h1⟩
  -- the smallest positive entry of `W`
  obtain ⟨w, hw, hwle⟩ : ∃ w > 0, ∀ a b, 0 < W a b → w ≤ W a b := by
    set P := (Finset.univ : Finset (H × H)).filter fun ab => 0 < W ab.1 ab.2
    obtain ⟨h₀⟩ := hH
    have hP : P.Nonempty := ⟨(h₀, h₀), by simp [P, hWd h₀]⟩
    obtain ⟨ab, hab, hmin⟩ := P.exists_min_image (fun ab => W ab.1 ab.2) hP
    exact ⟨W ab.1 ab.2, (Finset.mem_filter.1 hab).2, fun a b hab' =>
      hmin (a, b) (by simp [P, hab'])⟩
  have hsym : ∀ a b, W b a = W a b := fun a b => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hWs a) b
  refine ⟨w * (c / 2) * (c / 2), by positivity, fun x hx h1 hd => ?_⟩
  have hsum : (∑ h, x 0 h) + ∑ h, x 1 h = 1 := by simpa [Fin.sum_univ_two] using h1
  have hy0 : 0 ≤ ∑ h, x 0 h := Finset.sum_nonneg fun h _ => hx 0 h
  have hy1 : 0 ≤ ∑ h, x 1 h := Finset.sum_nonneg fun h _ => hx 1 h
  have hterm : ∀ a b, 0 ≤ x 0 a * W a b * x 1 b := fun a b =>
    mul_nonneg (mul_nonneg (hx 0 a) (hW.nonneg a b)) (hx 1 b)
  have hc1 : c ≤ 1 := by
    obtain ⟨h₀⟩ := hH
    have : x 0 h₀ + x 1 h₀ ≤ 1 := by
      rw [← hsum]
      exact add_le_add (Finset.single_le_sum (fun h _ => hx 0 h) (Finset.mem_univ h₀))
        (Finset.single_le_sum (fun h _ => hx 1 h) (Finset.mem_univ h₀))
    linarith [hd h₀]
  -- the diagonal terms bound the interaction from below
  have hdiag : ∑ a, x 0 a * W a a * x 1 a ≤ ∑ a, ∑ b, x 0 a * W a b * x 1 b :=
    Finset.sum_le_sum fun a _ => Finset.single_le_sum (fun b _ => hterm a b) (Finset.mem_univ a)
  have hprod : (∑ h, x 0 h) * (∑ h, x 1 h) ≤ 1 := by nlinarith
  set S : Set H := {h | c / 2 ≤ x 0 h}
  by_cases hS : S.Nonempty
  · by_cases hSc : Sᶜ.Nonempty
    · obtain ⟨i, hi, j, hj, hij⟩ :=
        (MetaMathlibExt.Matrix.isSupportIrreducible_iff_cut W).1 hW.isSupportIrreducible S hS hSc
      have hWij : 0 < W j i := by rw [hsym]; exact lt_of_le_of_ne (hW.nonneg i j) (Ne.symm hij)
      have hxj : c / 2 ≤ x 0 j := hj
      have hxi : c / 2 ≤ x 1 i := by
        have : ¬ c / 2 ≤ x 0 i := hi
        linarith [hd i]
      have hone : x 0 j * W j i * x 1 i ≤ ∑ a, ∑ b, x 0 a * W a b * x 1 b :=
        (Finset.single_le_sum (fun b _ => hterm j b) (Finset.mem_univ i)).trans
          (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hterm a b)
            (Finset.mem_univ j))
      have h1 : c / 2 * w ≤ x 0 j * W j i := mul_le_mul hxj (hwle j i hWij) hw.le (hx 0 j)
      have hlow : c / 2 * w * (c / 2) ≤ x 0 j * W j i * x 1 i :=
        mul_le_mul h1 hxi (half_pos hc).le (mul_nonneg (hx 0 j) (hW.nonneg j i))
      have hpos : 0 ≤ w * (c / 2) * (c / 2) := by positivity
      calc w * (c / 2) * (c / 2) * (∑ h, x 0 h) * (∑ h, x 1 h)
          = w * (c / 2) * (c / 2) * ((∑ h, x 0 h) * (∑ h, x 1 h)) := by ring
        _ ≤ w * (c / 2) * (c / 2) * 1 := mul_le_mul_of_nonneg_left hprod hpos
        _ = c / 2 * w * (c / 2) := by ring
        _ ≤ x 0 j * W j i * x 1 i := hlow
        _ ≤ _ := hone
    · -- every community has `x 0 h ≥ c / 2`
      have hall : ∀ h, c / 2 ≤ x 0 h := fun h => by
        by_contra hh
        exact hSc ⟨h, hh⟩
      have hd' : w * (c / 2) * ∑ h, x 1 h ≤ ∑ a, x 0 a * W a a * x 1 a := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ => by
          have h1 : w * (c / 2) ≤ W a a * x 0 a :=
            mul_le_mul (hwle a a (hWd a)) (hall a) (half_pos hc).le (hWd a).le
          calc w * (c / 2) * x 1 a ≤ W a a * x 0 a * x 1 a :=
                mul_le_mul_of_nonneg_right h1 (hx 1 a)
            _ = x 0 a * W a a * x 1 a := by ring
      have hc0 : c / 2 * ∑ h, x 0 h ≤ 1 := by nlinarith
      have hpos : 0 ≤ w * (c / 2) * ∑ h, x 1 h := by positivity
      calc w * (c / 2) * (c / 2) * (∑ h, x 0 h) * (∑ h, x 1 h)
          = w * (c / 2) * (∑ h, x 1 h) * (c / 2 * ∑ h, x 0 h) := by ring
        _ ≤ w * (c / 2) * (∑ h, x 1 h) * 1 := mul_le_mul_of_nonneg_left hc0 hpos
        _ ≤ _ := by rw [mul_one]; exact hd'.trans hdiag
  · -- every community has `x 1 h ≥ c / 2`
    have hall : ∀ h, c / 2 ≤ x 1 h := fun h => by
      have : ¬ c / 2 ≤ x 0 h := fun hh => hS ⟨h, hh⟩
      linarith [hd h]
    have hd' : w * (c / 2) * ∑ h, x 0 h ≤ ∑ a, x 0 a * W a a * x 1 a := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => by
        have h1 : w * (c / 2) ≤ W a a * x 1 a :=
          mul_le_mul (hwle a a (hWd a)) (hall a) (half_pos hc).le (hWd a).le
        calc w * (c / 2) * x 0 a ≤ W a a * x 1 a * x 0 a :=
              mul_le_mul_of_nonneg_right h1 (hx 0 a)
          _ = x 0 a * W a a * x 1 a := by ring
    have hc1' : c / 2 * ∑ h, x 1 h ≤ 1 := by nlinarith
    have hpos : 0 ≤ w * (c / 2) * ∑ h, x 0 h := by positivity
    calc w * (c / 2) * (c / 2) * (∑ h, x 0 h) * (∑ h, x 1 h)
        = w * (c / 2) * (∑ h, x 0 h) * (c / 2 * ∑ h, x 1 h) := by ring
      _ ≤ w * (c / 2) * (∑ h, x 0 h) * 1 := mul_le_mul_of_nonneg_left hc1' hpos
      _ ≤ _ := by rw [mul_one]; exact hd'.trans hdiag

-- For two states with coordinate sums `1`, the sup-norm distance is the distance of the first
-- coordinates.
private theorem norm_sub_eq_abs {v w : Fin 2 → ℝ} (hv : v 0 + v 1 = 1) (hw : w 0 + w 1 = 1) :
    ‖v - w‖ = |v 0 - w 0| := by
  have h1 : v 1 - w 1 = -(v 0 - w 0) := by linarith
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_) ?_
  · fin_cases i
    · simp [Real.norm_eq_abs]
    · simp [Real.norm_eq_abs, h1, abs_sub_comm]
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm (v - w) 0

-- The reward advantage of action `0` at the state `(u, 1 - u)` of the matrix game `M`.
private theorem mulVec_sub_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) {v : Fin 2 → ℝ}
    (hv : v 0 + v 1 = 1) :
    (M *ᵥ v) 0 - (M *ᵥ v) 1 = (M 0 0 - M 1 0) * v 0 + (M 0 1 - M 1 1) * (1 - v 0) := by
  have h1 : v 1 = 1 - v 0 := by linarith
  simp only [mulVec, dotProduct, Fin.sum_univ_two, h1]
  ring

-- Local superiority of `p` for the matrix game `M` in the coordinate `u = y_0`: near `p_0`,
-- `(p_0 - u) ((M y)_0 - (M y)_1) > 0` for the states `y = (u, 1 - u) ≠ p`.
private theorem exists_superior_radius {M : Matrix (Fin 2) (Fin 2) ℝ} {p : Fin 2 → ℝ}
    (hp : IsLocallySuperior M p) :
    ∃ δ > 0, ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ≠ p 0 → |u - p 0| < δ →
      0 < (p 0 - u) * ((M 0 0 - M 1 0) * u + (M 0 1 - M 1 1) * (1 - u)) := by
  have hp1 : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.1.2
  obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.1 hp.2
  refine ⟨δ, hδ, fun u hu0 hu1 hne hd => ?_⟩
  set v : Fin 2 → ℝ := ![u, 1 - u]
  have hv : v 0 + v 1 = 1 := by simp [v]
  have hvS : v ∈ simplex (Fin 2) := ⟨fun i => by fin_cases i <;> simp [v, hu0, hu1],
    by simp [v, Fin.sum_univ_two]⟩
  have hvp : v ≠ p := fun h => hne (by simpa [v] using congrFun h 0)
  have hdist : dist v p < δ := by
    rw [dist_eq_norm, norm_sub_eq_abs hv hp1]
    simpa [v] using hd
  have hlt := hδp hdist hvS hvp
  have hkey : p ⬝ᵥ M *ᵥ v - v ⬝ᵥ M *ᵥ v =
      (p 0 - u) * ((M 0 0 - M 1 0) * u + (M 0 1 - M 1 1) * (1 - u)) := by
    have hp1' : p 1 = 1 - p 0 := by linarith
    simp only [dotProduct, mulVec, Fin.sum_univ_two, v, hp1']
    simp
    ring
  linarith

-- If `q 0 < R` and `q' ≤ 0` wherever `q < R` (for `t ≥ 0`), then `q t ≤ q 0` for `t ≥ 0`:
-- `MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub_Ici` for
-- `2 (q - q 0) / (R - q 0)` with threshold `0`.
private theorem le_apply_zero_of_lt {q q' : ℝ → ℝ} {R : ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt q (q' t) t) (h0 : q 0 < R)
    (hneg : ∀ t, 0 ≤ t → q t < R → q' t ≤ 0) {t : ℝ} (ht : 0 ≤ t) : q t ≤ q 0 := by
  have hR : 0 < R - q 0 := sub_pos.2 h0
  have h := MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub_Ici
    (f := fun s => 2 * (q s - q 0) / (R - q 0)) (f' := fun s => 2 * q' s / (R - q 0))
    (c := 0) (L := 0)
    (fun s hs => (((hd s hs).sub_const (q 0)).const_mul 2).div_const (R - q 0))
    (by simp) (fun s hs _ h1 => by
      have hq : q s < R := by
        have : 2 * (q s - q 0) ≤ R - q 0 := by
          have := (div_le_iff₀ hR).1 (by simpa using h1)
          linarith
        linarith
      simpa using div_nonpos_of_nonpos_of_nonneg (by linarith [hneg s hs hq]) hR.le) t ht
  have : 2 * (q t - q 0) ≤ 0 := by
    have := (div_le_iff₀ hR).1 h
    simpa using this
  linarith

-- Along a solution for two actions, a symmetric interaction matrix and the matrix game `M`,
-- write `u = y_0` for the population share of action `0`, `g(u) = (M y)_0 - (M y)_1` and
-- `k = Σ_{a,b} x_{0a} W_{ab} x_{1b}`; then `(u - p_0)²` has derivative `2 (u - p_0) g(u) k`.
private theorem IsSolution.hasDerivAt_sq {W : Matrix H H ℝ} (hWs : Wᵀ = W)
    {M : Matrix (Fin 2) (Fin 2) ℝ} {μ : ℝ → H → H → ℝ} {x : ℝ → Fin 2 → H → ℝ}
    (hx : IsSolution W (fun v => M *ᵥ v) μ x) (p₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => (∑ h, x s 0 h - p₀) ^ 2)
      (2 * (∑ h, x t 0 h - p₀) * (((M 0 0 - M 1 0) * ∑ h, x t 0 h +
        (M 0 1 - M 1 1) * (1 - ∑ h, x t 0 h)) * ∑ a, ∑ b, x t 0 a * W a b * x t 1 b)) t := by
  have hsum : (∑ h, x t 0 h) + ∑ h, x t 1 h = 1 := by
    simpa [Fin.sum_univ_two] using hx.sum_eq_one t ht
  have h := hx.hasDerivAt_share hWs ht
  rw [mulVec_sub_mulVec M (v := fun j => ∑ l, x t j l) hsum] at h
  have h2 := (h.sub_const p₀).pow 2
  convert h2 using 1
  push_cast
  ring

-- For a nonnegative symmetric `W`, along a solution for the two-action matrix game `M` that starts
-- inside a window of local superiority around `p_0`, `(y_0 - p_0)²` does not increase.
private theorem IsSolution.sq_antitone {W : Matrix H H ℝ} (hW : ∀ a b, 0 ≤ W a b)
    (hWs : Wᵀ = W) {M : Matrix (Fin 2) (Fin 2) ℝ} {μ : ℝ → H → H → ℝ}
    {x : ℝ → Fin 2 → H → ℝ} (hx : IsSolution W (fun v => M *ᵥ v) μ x) {p₀ δ : ℝ}
    (hsup : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ≠ p₀ → |u - p₀| < δ →
      0 < (p₀ - u) * ((M 0 0 - M 1 0) * u + (M 0 1 - M 1 1) * (1 - u)))
    (h0 : |∑ h, x 0 0 h - p₀| < δ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∑ h, x t 0 h - p₀) ^ 2 ≤ (∑ h, x s 0 h - p₀) ^ 2 := by
  set q : ℝ → ℝ := fun s => (∑ h, x s 0 h - p₀) ^ 2
  have hu : ∀ t, 0 ≤ t → 0 ≤ ∑ h, x t 0 h ∧ ∑ h, x t 0 h ≤ 1 := fun t ht => by
    have hsum : (∑ h, x t 0 h) + ∑ h, x t 1 h = 1 := by
      simpa [Fin.sum_univ_two] using hx.sum_eq_one t ht
    have h1 : 0 ≤ ∑ h, x t 1 h := Finset.sum_nonneg fun h _ => hx.nonneg t ht 1 h
    exact ⟨Finset.sum_nonneg fun h _ => hx.nonneg t ht 0 h, by linarith⟩
  -- where `q < δ²`, the derivative of `q` is nonpositive
  have hneg : ∀ t, 0 ≤ t → q t < δ ^ 2 → 2 * (∑ h, x t 0 h - p₀) *
      (((M 0 0 - M 1 0) * ∑ h, x t 0 h + (M 0 1 - M 1 1) * (1 - ∑ h, x t 0 h)) *
        ∑ a, ∑ b, x t 0 a * W a b * x t 1 b) ≤ 0 := fun t ht hq => by
    have hk := interaction_nonneg hW (hx.nonneg t ht)
    by_cases hp : ∑ h, x t 0 h = p₀
    · simp [hp]
    · have hd : |∑ h, x t 0 h - p₀| < δ := by
        have hδ : 0 < δ := (abs_nonneg _).trans_lt h0
        exact abs_lt_of_sq_lt_sq hq hδ.le
      have := hsup _ (hu t ht).1 (hu t ht).2 hp hd
      nlinarith
  have hδ : 0 < δ := (abs_nonneg _).trans_lt h0
  have hq0 : q 0 < δ ^ 2 := by
    simp only [q]
    rw [← sq_abs]
    exact pow_lt_pow_left₀ h0 (abs_nonneg _) two_ne_zero
  have from_zero : ∀ t, 0 ≤ t → q t ≤ q 0 := fun t ht =>
    le_apply_zero_of_lt (fun t ht => hx.hasDerivAt_sq hWs p₀ ht) hq0 hneg ht
  have hqs : q s < δ ^ 2 := (from_zero s hs).trans_lt hq0
  have := le_apply_zero_of_lt (q := fun τ => q (s + τ))
    (fun τ hτ => HasDerivAt.comp_const_add s τ (hx.hasDerivAt_sq hWs p₀ (add_nonneg hs hτ)))
    (by simpa using hqs) (fun τ hτ hqτ => hneg (s + τ) (add_nonneg hs hτ) hqτ)
    (sub_nonneg.2 hst)
  simpa using this

-- From `(u t - a)² → 0`, `u t → a`.
private theorem tendsto_of_sq_tendsto_zero {u : ℝ → ℝ} {a : ℝ}
    (h : Tendsto (fun t => (u t - a) ^ 2) atTop (𝓝 0)) : Tendsto u atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε ^ 2) (by positivity)
  refine ⟨N, fun t ht => ?_⟩
  have := hN t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at this
  rw [Real.dist_eq]
  exact abs_lt_of_sq_lt_sq this hε.le

-- At an interior locally superior state of a two-action matrix game the advantage of action `0`
-- is `s (u - p_0)` with `s < 0`, so `(p_0 - u) g(u) > 0` for every `u ≠ p_0`.
private theorem superior_global {M : Matrix (Fin 2) (Fin 2) ℝ} {p₀ δ : ℝ} (hδ : 0 < δ)
    (hsup : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ≠ p₀ → |u - p₀| < δ →
      0 < (p₀ - u) * ((M 0 0 - M 1 0) * u + (M 0 1 - M 1 1) * (1 - u)))
    (hp0 : 0 < p₀) (hp1 : p₀ < 1) (u : ℝ) (hu : u ≠ p₀) :
    0 < (p₀ - u) * ((M 0 0 - M 1 0) * u + (M 0 1 - M 1 1) * (1 - u)) := by
  set a := M 0 0 - M 1 0
  set b := M 0 1 - M 1 1
  set g₀ := a * p₀ + b * (1 - p₀)
  have hg : ∀ v, a * v + b * (1 - v) = g₀ + (a - b) * (v - p₀) := fun v => by ring
  set η := min (δ / 2) (min (p₀ / 2) ((1 - p₀) / 2))
  have hη : 0 < η := lt_min (half_pos hδ) (lt_min (half_pos hp0) (by linarith))
  -- on both sides of `p₀`, at distance `η' ∈ (0, η]`
  have hside : ∀ η', 0 < η' → η' ≤ η → (a - b) * η' < g₀ ∧ g₀ < -((a - b) * η') := by
    intro η' h0 hle
    have hηδ : η' < δ := hle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
    have hηp : η' ≤ p₀ / 2 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hηq : η' ≤ (1 - p₀) / 2 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h1 := hsup (p₀ + η') (by linarith) (by linarith) (by linarith)
      (by rw [show p₀ + η' - p₀ = η' by ring, abs_of_pos h0]; exact hηδ)
    have h2 := hsup (p₀ - η') (by linarith) (by linarith) (by linarith)
      (by rw [show p₀ - η' - p₀ = -η' by ring, abs_neg, abs_of_pos h0]; exact hηδ)
    rw [hg] at h1 h2
    constructor <;> nlinarith
  have hs : a - b < 0 := by
    obtain ⟨h1, h2⟩ := hside η hη le_rfl
    nlinarith
  have hg0 : g₀ = 0 := by
    by_contra hne
    set η' := min η (|g₀| / (2 * (b - a)))
    have hpos : 0 < |g₀| / (2 * (b - a)) := div_pos (abs_pos.2 hne) (by linarith)
    obtain ⟨h1, h2⟩ := hside η' (lt_min hη hpos) (min_le_left _ _)
    have hba : 0 < b - a := by linarith
    have hle : (b - a) * η' ≤ |g₀| / 2 :=
      calc (b - a) * η' ≤ (b - a) * (|g₀| / (2 * (b - a))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hba.le
        _ = |g₀| / 2 := by field_simp
    have habs : |g₀| < (b - a) * η' := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith [abs_nonneg g₀]
  rw [hg, hg0, zero_add]
  have : 0 < (u - p₀) ^ 2 := by
    have : u - p₀ ≠ 0 := sub_ne_zero.2 hu
    positivity
  nlinarith

-- For an irreducible symmetric `W` with positive diagonal, along a solution for the two-action
-- matrix game `M` whose communities all have density at least `c > 0`: if
-- `(p_0 - y_0) g(y_0) y_0 y_1` is bounded below by a positive constant wherever
-- `(y_0 - p_0)² ≥ L > 0`, then `y_0 → p_0`.
private theorem IsSolution.tendsto_share {W : Matrix H H ℝ} (hW : W.IsIrreducible)
    (hWd : ∀ h, 0 < W h h) (hWs : Wᵀ = W) {M : Matrix (Fin 2) (Fin 2) ℝ}
    {μ : ℝ → H → H → ℝ} {x : ℝ → Fin 2 → H → ℝ} (hx : IsSolution W (fun v => M *ᵥ v) μ x)
    (p₀ : ℝ) {c : ℝ} (hc : 0 < c) (hdens : ∀ t, 0 ≤ t → ∀ h, c ≤ ∑ i, x t i h)
    (hF : ∀ L > 0, ∃ m > 0, ∀ t, 0 ≤ t → L ≤ (∑ h, x t 0 h - p₀) ^ 2 →
      m ≤ (p₀ - ∑ h, x t 0 h) * ((M 0 0 - M 1 0) * ∑ h, x t 0 h +
        (M 0 1 - M 1 1) * (1 - ∑ h, x t 0 h)) * ((∑ h, x t 0 h) * (1 - ∑ h, x t 0 h))) :
    Tendsto (fun t => ∑ h, x t 0 h) atTop (𝓝 p₀) := by
  obtain ⟨κ, hκ, hbound⟩ := exists_interaction_lower_bound hW hWd hWs hc
  -- `(y_0 - p_0)²` decreases at rate at least `2 κ m(L)` wherever it is at least `L`
  have hrate : ∀ L > 0, ∃ m > 0, ∀ t, 0 ≤ t → L ≤ (∑ h, x t 0 h - p₀) ^ 2 →
      2 * (∑ h, x t 0 h - p₀) * (((M 0 0 - M 1 0) * ∑ h, x t 0 h +
        (M 0 1 - M 1 1) * (1 - ∑ h, x t 0 h)) * ∑ a, ∑ b, x t 0 a * W a b * x t 1 b) ≤ -m := by
    intro L hL
    obtain ⟨m, hm, hmF⟩ := hF L hL
    refine ⟨2 * κ * m, by positivity, fun t ht hLq => ?_⟩
    have hsum : (∑ h, x t 0 h) + ∑ h, x t 1 h = 1 := by
      simpa [Fin.sum_univ_two] using hx.sum_eq_one t ht
    have hu0 : 0 ≤ ∑ h, x t 0 h := Finset.sum_nonneg fun h _ => hx.nonneg t ht 0 h
    have hu1 : 0 ≤ ∑ h, x t 1 h := Finset.sum_nonneg fun h _ => hx.nonneg t ht 1 h
    have hk := hbound (x t) (hx.nonneg t ht) (hx.sum_eq_one t ht) fun h => by
      simpa [Fin.sum_univ_two] using hdens t ht h
    have hmt := hmF t ht hLq
    set u := ∑ h, x t 0 h
    set g := (M 0 0 - M 1 0) * u + (M 0 1 - M 1 1) * (1 - u)
    set k := ∑ a, ∑ b, x t 0 a * W a b * x t 1 b
    have h1 : ∑ h, x t 1 h = 1 - u := by linarith
    rw [h1] at hk
    have huu : 0 ≤ u * (1 - u) := mul_nonneg hu0 (by linarith)
    have hpg : 0 < (p₀ - u) * g := by
      by_contra hneg
      push Not at hneg
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg huu]
    change 2 * (u - p₀) * (g * k) ≤ -(2 * κ * m)
    nlinarith [mul_le_mul_of_nonneg_left hk hpg.le]
  refine tendsto_of_sq_tendsto_zero (Metric.tendsto_atTop.2 fun ε hε => ?_)
  obtain ⟨m, hm0, hmq⟩ := hrate (ε / 2) (by positivity)
  have hev := MathlibExt.Analysis.ODE.BarrierDissipation.eventually_le_of_deriv_le (t₀ := 0)
    hm0 (fun t ht => hx.hasDerivAt_sq hWs p₀ ht.le) (fun t ht hL => hmq t ht.le hL)
  obtain ⟨N, hN⟩ := (hev.and (eventually_ge_atTop 0)).exists_forall_of_atTop
  refine ⟨N, fun t ht => ?_⟩
  obtain ⟨h1, -⟩ := hN t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
  linarith

-- For `p_0 + p_1 = 1` and states whose entries sum to `1`, convergence of the population share of
-- action `0` to `p_0` gives convergence of the population state to `p`.
private theorem tendsto_state {x : ℝ → Fin 2 → H → ℝ} {p : Fin 2 → ℝ} (hp1 : p 0 + p 1 = 1)
    (hsum : ∀ t, 0 ≤ t → ∑ i, ∑ h, x t i h = 1)
    (h0 : Tendsto (fun t => ∑ h, x t 0 h) atTop (𝓝 (p 0))) :
    Tendsto (fun t => fun i => ∑ h, x t i h) atTop (𝓝 p) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  fin_cases i
  · exact h0
  · have h1 : Tendsto (fun t => 1 - ∑ h, x t 0 h) atTop (𝓝 (p 1)) := by
      rw [show p 1 = 1 - p 0 by linarith]
      exact tendsto_const_nhds.sub h0
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := hsum t ht
    simp only [Fin.sum_univ_two] at this
    simp only [Fin.mk_one, Fin.isValue]
    linarith

/-- **ESS stability under replicator dynamics with migration.** Let `W` be a symmetric,
irreducible nonnegative interaction matrix with positive diagonal, let the game have two actions
with rewards `r(y) = M y` for a real `2 × 2` matrix `M`, and let `p` be locally superior for `M`:
`p` lies in the simplex and `y · M y < p · M y` for every state `y ≠ p` of the simplex near `p`.
Write `y(t) = (Σ_h x_{ih}(t))_i` for the population state of a solution `x`, with any migration
rates, `η_h(t) = Σ_i x_{ih}(t)` for its community densities, and use the sup norm.
1. For every `ε > 0` there is `δ > 0` such that, for all migration rates, every solution with
   `‖y(0) - p‖ < δ` has `‖y(t) - p‖ < ε` for all `t ≥ 0`.
2. There is `δ > 0` such that, for every `c > 0` and all migration rates, every solution with
   `η_h(t) ≥ c` for all `h` and all `t ≥ 0` and with `‖y(0) - p‖ < δ` has `y(t) → p`.
3. If `p_0, p_1 > 0`, then for every `c > 0` and all migration rates, every solution with
   `η_h(t) ≥ c` for all `h` and all `t ≥ 0` and with `y_0(0), y_1(0) > 0` has `y(t) → p`.

The numbers `δ` depend neither on the migration rates nor on `c`.

Govaert, Zino and Tegling's version (Theorem 2, for `M` with positive entries): an evolutionarily
stable state is locally asymptotically stable, and an interior one attracts every interior
trajectory. The lower bound on the densities in clauses 2 and 3 is a correction.

Source: A. Govaert, L. Zino and E. Tegling, IEEE Control Syst. Lett. 6 (2022) 2695–2700,
numbering of arXiv:2203.00371v1 (the version read): Definition 2 and Theorem 2. -/
theorem isLocallySuperior_stable {W : Matrix H H ℝ} (hW : W.IsIrreducible)
    (hWd : ∀ h, 0 < W h h) (hWs : Wᵀ = W) {M : Matrix (Fin 2) (Fin 2) ℝ} {p : Fin 2 → ℝ}
    (hp : IsLocallySuperior M p) :
    (∀ ε > 0, ∃ δ > 0, ∀ μ : ℝ → H → H → ℝ, ∀ x : ℝ → Fin 2 → H → ℝ,
      IsSolution W (fun v => M *ᵥ v) μ x →
      ‖(fun i => ∑ h, x 0 i h) - p‖ < δ → ∀ t, 0 ≤ t → ‖(fun i => ∑ h, x t i h) - p‖ < ε) ∧
    (∃ δ > 0, ∀ c > 0, ∀ μ : ℝ → H → H → ℝ, ∀ x : ℝ → Fin 2 → H → ℝ,
      IsSolution W (fun v => M *ᵥ v) μ x →
      (∀ t, 0 ≤ t → ∀ h, c ≤ ∑ i, x t i h) → ‖(fun i => ∑ h, x 0 i h) - p‖ < δ →
        Tendsto (fun t => fun i => ∑ h, x t i h) atTop (𝓝 p)) ∧
    ((∀ i, 0 < p i) → ∀ c > 0, ∀ μ : ℝ → H → H → ℝ, ∀ x : ℝ → Fin 2 → H → ℝ,
      IsSolution W (fun v => M *ᵥ v) μ x →
      (∀ t, 0 ≤ t → ∀ h, c ≤ ∑ i, x t i h) → (∀ i, 0 < ∑ h, x 0 i h) →
        Tendsto (fun t => fun i => ∑ h, x t i h) atTop (𝓝 p)) := by
  have hp1 : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.1.2
  have hpn : ∀ i, 0 ≤ p i := hp.1.1
  obtain ⟨δ₁, hδ₁, hsup⟩ := exists_superior_radius hp
  have hdist : ∀ {μ : ℝ → H → H → ℝ} (x : ℝ → Fin 2 → H → ℝ),
      IsSolution W (fun v => M *ᵥ v) μ x → ∀ t, 0 ≤ t →
      ‖(fun i => ∑ h, x t i h) - p‖ = |∑ h, x t 0 h - p 0| := fun x hx t ht =>
    norm_sub_eq_abs (by simpa [Fin.sum_univ_two] using hx.sum_eq_one t ht) hp1
  have hu01 : ∀ {μ : ℝ → H → H → ℝ} (x : ℝ → Fin 2 → H → ℝ),
      IsSolution W (fun v => M *ᵥ v) μ x → ∀ t, 0 ≤ t →
      0 ≤ ∑ h, x t 0 h ∧ ∑ h, x t 0 h ≤ 1 := fun x hx t ht => by
    have hsum : (∑ h, x t 0 h) + ∑ h, x t 1 h = 1 := by
      simpa [Fin.sum_univ_two] using hx.sum_eq_one t ht
    have h1 : 0 ≤ ∑ h, x t 1 h := Finset.sum_nonneg fun h _ => hx.nonneg t ht 1 h
    exact ⟨Finset.sum_nonneg fun h _ => hx.nonneg t ht 0 h, by linarith⟩
  have hFc : ContinuousOn (fun v : ℝ => (p 0 - v) * ((M 0 0 - M 1 0) * v +
      (M 0 1 - M 1 1) * (1 - v)) * (v * (1 - v))) univ := by
    exact Continuous.continuousOn (by fun_prop)
  refine ⟨fun ε hε => ⟨min ε δ₁, lt_min hε hδ₁, fun μ x hx h0 t ht => ?_⟩, ?_, ?_⟩
  · -- Lyapunov stability: `|y_0 - p_0|` does not increase inside the window
    rw [hdist x hx 0 le_rfl] at h0
    rw [hdist x hx t ht]
    have hq := hx.sq_antitone hW.nonneg hWs (δ := min ε δ₁)
      (fun u h0 h1 hne hd => hsup u h0 h1 hne (hd.trans_le (min_le_right _ _))) h0 le_rfl ht
    exact (sq_le_sq.1 hq).trans_lt (h0.trans_le (min_le_left _ _))
  · -- local attraction when every density stays at least `c`
    set p₀' := if 0 < p 0 then p 0 else 1
    set p₁' := if 0 < p 1 then p 1 else 1
    have hp₀' : 0 < p₀' := by simp only [p₀']; split_ifs with h <;> linarith
    have hp₁' : 0 < p₁' := by simp only [p₁']; split_ifs with h <;> linarith
    refine ⟨min δ₁ (min p₀' p₁'), lt_min hδ₁ (lt_min hp₀' hp₁'),
      fun c hc μ x hx hdens h0 => ?_⟩
    set δ := min δ₁ (min p₀' p₁')
    rw [hdist x hx 0 le_rfl] at h0
    set d := |∑ h, x 0 0 h - p 0|
    have hwin : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ≠ p 0 → |u - p 0| < δ → 0 < (p 0 - u) *
        ((M 0 0 - M 1 0) * u + (M 0 1 - M 1 1) * (1 - u)) := fun u h0 h1 hne hd =>
      hsup u h0 h1 hne (hd.trans_le (min_le_left _ _))
    have hanti := fun s t (hs : 0 ≤ s) (hst : s ≤ t) =>
      hx.sq_antitone hW.nonneg hWs hwin h0 hs hst
    refine tendsto_state hp1 hx.sum_eq_one (hx.tendsto_share hW hWd hWs (p 0) hc hdens
      fun L hL => ?_)
    set K : Set ℝ := Icc 0 1 ∩ {v | L ≤ (v - p 0) ^ 2 ∧ (v - p 0) ^ 2 ≤ d ^ 2}
    have hcsq : Continuous fun v : ℝ => (v - p 0) ^ 2 := (continuous_id.sub continuous_const).pow 2
    have hK : IsCompact K := isCompact_Icc.inter_right
      ((isClosed_le continuous_const hcsq).inter (isClosed_le hcsq continuous_const))
    have hFK : ∀ v ∈ K, 0 < (p 0 - v) * ((M 0 0 - M 1 0) * v + (M 0 1 - M 1 1) * (1 - v)) *
        (v * (1 - v)) := by
      rintro v ⟨⟨hv0, hv1⟩, hL', hd'⟩
      have hne : v ≠ p 0 := fun h => by rw [h, sub_self] at hL'; linarith [sq_nonneg (0 : ℝ)]
      have hdv : |v - p 0| < δ := by
        have : |v - p 0| ≤ d := by
          have h2 : |v - p 0| ≤ |d| := sq_le_sq.1 hd'
          rwa [abs_of_nonneg (abs_nonneg _)] at h2
        exact this.trans_lt h0
      have hv0' : v ≠ 0 := by
        rintro rfl
        have hp0d : p 0 < δ := by
          have := hdv
          rw [zero_sub, abs_neg, abs_of_nonneg (hpn 0)] at this
          exact this
        by_cases hp0 : 0 < p 0
        · have : δ ≤ p 0 :=
            (min_le_right _ _).trans ((min_le_left _ _).trans (by simp [p₀', hp0]))
          linarith
        · have : p 0 = 0 := le_antisymm (not_lt.1 hp0) (hpn 0)
          rw [this] at hL'
          simp at hL'
          linarith
      have hv1' : v ≠ 1 := by
        rintro rfl
        have hp1d : p 1 < δ := by
          have := hdv
          rw [show (1 : ℝ) - p 0 = p 1 by linarith, abs_of_nonneg (hpn 1)] at this
          exact this
        by_cases hp1' : 0 < p 1
        · have : δ ≤ p 1 :=
            (min_le_right _ _).trans ((min_le_right _ _).trans (by simp [p₁', hp1']))
          linarith
        · have : p 1 = 0 := le_antisymm (not_lt.1 hp1') (hpn 1)
          rw [show (1 : ℝ) - p 0 = p 1 by linarith, this] at hL'
          simp at hL'
          linarith
      have hvv : 0 < v * (1 - v) :=
        mul_pos (lt_of_le_of_ne hv0 (Ne.symm hv0')) (by
          have := lt_of_le_of_ne hv1 hv1'
          linarith)
      exact mul_pos (hwin v hv0 hv1 hne hdv) hvv
    obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le' (a := 0) (hFc.mono (subset_univ _)) hFK
    refine ⟨m, hm, fun t ht hLq => hmK _ ⟨hu01 x hx t ht, hLq, ?_⟩⟩
    have := hanti 0 t le_rfl ht
    simpa [d, sq_abs] using this
  · -- global attraction from interior states when `p` is interior
    intro hpint c hc μ x hx hdens hint
    have hglob := superior_global (M := M) hδ₁ hsup (hpint 0) (by linarith [hpint 1])
    set u₀ := ∑ h, x 0 0 h
    have hu₀ : 0 < u₀ := hint 0
    have hu₀' : u₀ < 1 := by
      have hsum : u₀ + ∑ h, x 0 1 h = 1 := by
        simpa [Fin.sum_univ_two, u₀] using hx.sum_eq_one 0 le_rfl
      linarith [hint 1]
    have hwin : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ≠ p 0 → |u - p 0| < |u₀ - p 0| + 1 →
        0 < (p 0 - u) * ((M 0 0 - M 1 0) * u + (M 0 1 - M 1 1) * (1 - u)) :=
      fun u _ _ hne _ => hglob u hne
    have hanti := fun s t (hs : 0 ≤ s) (hst : s ≤ t) =>
      hx.sq_antitone hW.nonneg hWs hwin (lt_add_one _) hs hst
    have hcont : ∀ t, ContinuousOn (fun s => ∑ h, x s 0 h) (Icc 0 t) := fun t s hs =>
      (hx.hasDerivAt_share hWs hs.1).continuousAt.continuousWithinAt
    -- the share of action `0` stays between `u₀` and `p_0`
    have hin : ∀ t, 0 ≤ t → min u₀ (p 0) ≤ ∑ h, x t 0 h ∧ ∑ h, x t 0 h ≤ max u₀ (p 0) := by
      intro t ht
      have hq := hanti 0 t le_rfl ht
      rcases le_total (p 0) u₀ with hle | hle
      · have hge : p 0 ≤ ∑ h, x t 0 h := by
          by_contra hlt
          push Not at hlt
          obtain ⟨T, hT, hTp⟩ := intermediate_value_Icc' ht (hcont t) ⟨hlt.le, hle⟩
          have h2 := hanti T t hT.1 hT.2
          simp only [hTp, sub_self] at h2
          have : (∑ h, x t 0 h - p 0) ^ 2 = 0 := le_antisymm (by simpa using h2) (sq_nonneg _)
          have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
          linarith
        have hle' : ∑ h, x t 0 h - p 0 ≤ u₀ - p 0 :=
          (pow_le_pow_iff_left₀ (by linarith) (by linarith) two_ne_zero).1 hq
        exact ⟨(min_le_right _ _).trans hge, by linarith [le_max_left u₀ (p 0)]⟩
      · have hge : ∑ h, x t 0 h ≤ p 0 := by
          by_contra hlt
          push Not at hlt
          obtain ⟨T, hT, hTp⟩ := intermediate_value_Icc ht (hcont t) ⟨hle, hlt.le⟩
          have h2 := hanti T t hT.1 hT.2
          simp only [hTp, sub_self] at h2
          have : (∑ h, x t 0 h - p 0) ^ 2 = 0 := le_antisymm (by simpa using h2) (sq_nonneg _)
          have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
          linarith
        have hle' : p 0 - ∑ h, x t 0 h ≤ p 0 - u₀ := by
          have hq' : (p 0 - ∑ h, x t 0 h) ^ 2 ≤ (p 0 - u₀) ^ 2 := by nlinarith
          exact (pow_le_pow_iff_left₀ (by linarith) (by linarith) two_ne_zero).1 hq'
        exact ⟨by linarith [min_le_left u₀ (p 0)], hge.trans (le_max_right _ _)⟩
    have hlo : 0 < min u₀ (p 0) := lt_min hu₀ (hpint 0)
    have hhi : max u₀ (p 0) < 1 := max_lt hu₀' (by linarith [hpint 1])
    refine tendsto_state hp1 hx.sum_eq_one (hx.tendsto_share hW hWd hWs (p 0) hc hdens
      fun L hL => ?_)
    set K : Set ℝ := Icc (min u₀ (p 0)) (max u₀ (p 0)) ∩ {v | L ≤ (v - p 0) ^ 2}
    have hK : IsCompact K := isCompact_Icc.inter_right
      (isClosed_le continuous_const ((continuous_id.sub continuous_const).pow 2))
    have hFK : ∀ v ∈ K, 0 < (p 0 - v) * ((M 0 0 - M 1 0) * v + (M 0 1 - M 1 1) * (1 - v)) *
        (v * (1 - v)) := by
      rintro v ⟨⟨hv0, hv1⟩, hL'⟩
      have hL2 : L ≤ (v - p 0) ^ 2 := hL'
      have hne : v ≠ p 0 := fun h => by rw [h, sub_self] at hL2; linarith [sq_nonneg (0 : ℝ)]
      exact mul_pos (hglob v hne) (mul_pos (by linarith) (by linarith))
    obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le' (a := 0) (hFc.mono (subset_univ _)) hFK
    exact ⟨m, hm, fun t ht hLq => hmK _ ⟨hin t ht, hLq⟩⟩

end Domains.Biology.Dynamics.CommunityMigrationReplicator
