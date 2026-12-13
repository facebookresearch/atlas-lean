/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Domains.Biology.Ecology.MultiResourceChemostat

import Domains.Biology.Epidemiology.SEIRGlobalStability
import MathlibExt.Analysis.Calculus.IntervalMinimizer
import MathlibExt.Analysis.Control.Barbalat
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.ScalarLinearPositivity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Global convergence of the multi-resource chemostat

`WantedExt.Biology.MultiResourceChemostatWanted.exists_equilibrium_globalConvergence` concerns
the chemostat system `vectorField` of `Domains.Biology.Ecology.MultiResourceChemostat`: `n`
consumers with distinct traits `x_i` and densities `u_i`, and `r` resources with concentrations
`R_k`. Under assumption (3.2) of the source, it proves that there is a nonnegative equilibrium
`(ū, R̄)` which

* is saturated: every absent consumer has nonpositive growth at `R̄`;
* is the only nonnegative saturated equilibrium;
* attracts every forward solution with positive initial consumer densities and nonnegative
  initial resources;

and that at every nonnegative equilibrium the resources are `equilibriumResources`.

## Proof

The proof follows Section 3.2 of Champagnat, Jabin and Méléard (2014). Write
`s_k(u) = ∑_j η_k(x_j) u_j` and `R_k(u) = g_k / (1 + s_k(u))`.

1. **Existence** (Step 1 of the source). The function
   `Φ(u) = ∑_i d(x_i) u_i - ∑_k g_k log (1 + s_k(u))` of (3.11) has a minimiser `ū` on a box
   `[0, T]ⁿ`, and its first-order conditions say that `ū` is saturated:
   `∑_k η_k(x_i) R_k(ū) ≤ d(x_i)`, with equality where `ū_i > 0`.
2. **Uniqueness.** For two saturated points `u, u'`, the sum
   `∑_i (u_i - u'_i) (∑_k η_k(x_i) (R_k(u) - R_k(u')))` is both `≥ 0` (saturation) and
   `-∑_k g_k (s_k(u) - s_k(u'))² / ((1 + s_k(u)) (1 + s_k(u'))) ≤ 0`, so the resources agree.
   Assumption (3.2) for the traits in the union of the two supports then gives `u = u'`.
3. **Lyapunov function** (Step 2 of the source). The function
   `G = ∑_i (u_i - ū_i log u_i) + ∑_k (R_k - R̄_k log R_k)` of (3.13), up to a constant, is a sum
   of the Volterra functions `volterra` of `MathlibExt.Biology.Epidemiology.SEIRVital`. Along a
   solution with `u, R > 0`, its derivative is
   `-∑_i c_i u_i - ∑_k (1 + s_k(ū)) (R_k - R̄_k)² / R_k ≤ 0`, where
   `c_i = d(x_i) - ∑_k η_k(x_i) R̄_k ≥ 0`, as in (3.14)–(3.15). A bound on `G` keeps the solution
   in a compact box on which every `R_k` is bounded away from `0`.
4. **Convergence** (derived here, in place of the second Lyapunov function of Step 3).
   Barbălat's lemma, applied to `G` and then to each `R_k`, gives `c_i u_i → 0`, `R → R̄` and
   `s(u) → s(ū)`. Every cluster point of the solution is therefore a saturated equilibrium, so it
   is `(ū, R̄)` by step 2, and compactness gives the convergence.

The source takes `R(0) > 0`, so that `G` is defined at time `0`. Here `R(0) ≥ 0` is allowed:
the resources are positive at every positive time, and steps 3–4 start at time `1` (derived
here).
-/

@[expose] public section

namespace WantedExt.Biology.MultiResourceChemostatWanted

open Filter Finset Set Topology
open Domains.Biology.Ecology.MultiResourceChemostat

/-! ### Saturated points -/

section Saturated

variable {E : Type*} {n r : ℕ}

/-- The function `Φ(u) = ∑ a_i u_i - ∑_k g_k log(1 + ∑_j η k j u_j)` of the source's (3.11). -/
private noncomputable def potential (a : Fin n → ℝ) (η : Fin r → Fin n → ℝ) (g : Fin r → ℝ)
    (u : Fin n → ℝ) : ℝ :=
  ∑ i, a i * u i - ∑ k, g k * Real.log (1 + ∑ j, η k j * u j)

/-- A minimiser of `Φ` over a large box: `u ≥ 0` with `∑_k η k i R_k(u) ≤ a i`, with equality
where `u i > 0`, for `R_k(u) = g k / (1 + ∑_j η k j u j)`. -/
private theorem exists_saturated_aux (a : Fin n → ℝ) (η : Fin r → Fin n → ℝ) (g : Fin r → ℝ)
    (ha : ∀ i, 0 < a i) (hη : ∀ k i, 0 ≤ η k i) (hg : ∀ k, 0 < g k) :
    ∃ u : Fin n → ℝ, 0 ≤ u ∧ ∀ i,
      ∑ k, η k i * (g k / (1 + ∑ j, η k j * u j)) ≤ a i ∧
      (0 < u i → ∑ k, η k i * (g k / (1 + ∑ j, η k j * u j)) = a i) := by
  classical
  -- a box `[0, T]ⁿ` large enough that the minimiser is not on its upper faces
  set G := ∑ k, g k with hGdef
  have hG : 0 ≤ G := Finset.sum_nonneg fun k _ => (hg k).le
  set T : ℝ := G * ∑ i, (a i)⁻¹ + 1 with hTdef
  have hsuminv : 0 ≤ ∑ i, (a i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (ha i)).le
  have hT : 0 < T := by positivity
  have hTa : ∀ i, G < a i * T := by
    intro i
    have h1 : (a i)⁻¹ ≤ ∑ j, (a j)⁻¹ :=
      Finset.single_le_sum (f := fun j => (a j)⁻¹) (fun j _ => (inv_pos.2 (ha j)).le)
        (Finset.mem_univ i)
    have h2 : G ≤ a i * (G * ∑ j, (a j)⁻¹) := by
      have : G = a i * (G * (a i)⁻¹) := by field_simp [(ha i).ne']
      calc G = a i * (G * (a i)⁻¹) := this
        _ ≤ a i * (G * ∑ j, (a j)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hG) (ha i).le
    rw [hTdef, mul_add, mul_one]
    linarith [ha i]
  set B : Set (Fin n → ℝ) := Icc 0 (fun _ => T) with hBdef
  have hBc : IsCompact B := isCompact_Icc
  have hBne : B.Nonempty := ⟨0, le_rfl, fun _ => hT.le⟩
  have hpos : ∀ u ∈ B, ∀ k, 0 < 1 + ∑ j, η k j * u j := fun u hu k => by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => mul_nonneg (hη k j) (hu.1 j)
    linarith
  have hcont : ContinuousOn (potential a η g) B := by
    have h1 : Continuous fun u : Fin n → ℝ => ∑ i, a i * u i := by
      fun_prop
    have hin : ∀ k, Continuous fun u : Fin n → ℝ => 1 + ∑ j, η k j * u j := fun k => by
      fun_prop
    have h2 : ContinuousOn (fun u : Fin n → ℝ => ∑ k, g k * Real.log (1 + ∑ j, η k j * u j)) B :=
      continuousOn_finsetSum _ fun k _ => continuousOn_const.mul
        ((hin k).continuousOn.log fun u hu => (hpos u hu k).ne')
    exact h1.continuousOn.sub h2
  obtain ⟨u, hu, hmin⟩ := hBc.exists_isMinOn hBne hcont
  refine ⟨u, hu.1, fun i => ?_⟩
  -- the line through `u` in the direction of the `i`-th coordinate
  set S : Fin r → ℝ := fun k => ∑ j, η k j * u j with hSdef
  let L : ℝ → Fin n → ℝ := fun t => u + (t - u i) • Pi.single i 1
  have hLj : ∀ t j, L t j = if j = i then t else u j := by
    intro t j
    by_cases hj : j = i
    · subst hj
      simp [L]
    · simp [L, hj]
  have hsum : ∀ (c : Fin n → ℝ) t, ∑ j, c j * L t j = ∑ j, c j * u j + (t - u i) * c i := by
    intro c t
    simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_add,
      Finset.sum_add_distrib]
    congr 1
    simp [mul_comm]
  have hLmem : ∀ t ∈ Icc 0 T, L t ∈ B := by
    intro t ht
    refine ⟨fun j => ?_, fun j => ?_⟩
    · rw [Pi.zero_apply, hLj]
      split_ifs
      · exact ht.1
      · exact hu.1 j
    · rw [hLj]
      split_ifs
      · exact ht.2
      · exact hu.2 j
  let ψ : ℝ → ℝ := fun t => ∑ j, a j * u j + (t - u i) * a i -
    ∑ k, g k * Real.log (1 + S k + (t - u i) * η k i)
  have hψ : ∀ t, potential a η g (L t) = ψ t := by
    intro t
    simp only [potential, hsum, ψ, S, add_assoc]
  have hSpos : ∀ k, 0 < 1 + S k := fun k => hpos u hu k
  set D : ℝ := a i - ∑ k, η k i * (g k / (1 + S k)) with hDdef
  have hderiv : HasDerivAt ψ D (u i) := by
    have hlin : HasDerivAt (fun t : ℝ => ∑ j, a j * u j + (t - u i) * a i) (a i) (u i) := by
      have := ((hasDerivAt_id (u i)).sub_const (u i)).mul_const (a i)
      simpa using this.const_add (∑ j, a j * u j)
    have hlog : ∀ k, HasDerivAt (fun t : ℝ => g k * Real.log (1 + S k + (t - u i) * η k i))
        (η k i * (g k / (1 + S k))) (u i) := by
      intro k
      have hin : HasDerivAt (fun t : ℝ => 1 + S k + (t - u i) * η k i) (η k i) (u i) := by
        have := ((hasDerivAt_id (u i)).sub_const (u i)).mul_const (η k i)
        simpa using this.const_add (1 + S k)
      have hne : 1 + S k + (u i - u i) * η k i ≠ 0 := by
        rw [sub_self, zero_mul, add_zero]
        exact (hSpos k).ne'
      have := (hin.log hne).const_mul (g k)
      convert this using 1
      rw [sub_self, zero_mul, add_zero]
      field_simp
    exact hlin.sub (HasDerivAt.fun_sum fun k _ => hlog k)
  have hminψ : IsMinOn ψ (Icc 0 T) (u i) := by
    intro t ht
    have h := hmin (hLmem t ht)
    have hLu : L (u i) = u := by simp [L]
    simp only [Set.mem_ofPred_eq] at h ⊢
    rw [← hψ, ← hψ, hLu]
    exact h
  have hui : u i ∈ Icc 0 T := ⟨hu.1 i, hu.2 i⟩
  -- the first-order condition on `[0, T]`
  have hfoc : ∀ w ∈ Icc 0 T, 0 ≤ D * (w - u i) := fun w hw =>
    MathlibExt.Analysis.Calculus.IntervalMinimizer.mul_sub_nonneg_of_isMinOn_Icc hui hminψ
      hderiv hw
  -- the minimiser is not on the upper face, where the derivative is positive
  have hlt : u i < T := by
    rcases hui.2.lt_or_eq with h | h
    · exact h
    exfalso
    have h0 := hfoc 0 ⟨le_rfl, hT.le⟩
    rw [h, zero_sub] at h0
    have hbound : ∑ k, η k i * (g k / (1 + S k)) ≤ G / T := by
      rw [hGdef, Finset.sum_div]
      refine Finset.sum_le_sum fun k _ => ?_
      have hSk : η k i * T ≤ S k := by
        have := Finset.single_le_sum (f := fun j => η k j * u j)
          (fun j _ => mul_nonneg (hη k j) (hu.1 j)) (Finset.mem_univ i)
        simpa [S, h] using this
      rw [mul_div_assoc', div_le_div_iff₀ (hSpos k) hT]
      nlinarith [hη k i, hg k]
    have hDpos : 0 < D := by
      rw [hDdef]
      have : G / T < a i := by rw [div_lt_iff₀ hT]; linarith [hTa i]
      linarith
    nlinarith
  have hDnn : 0 ≤ D := by
    have h0 := hfoc T ⟨hT.le, le_rfl⟩
    have hTu : 0 < T - u i := by linarith
    nlinarith
  refine ⟨by linarith, fun hpos' => ?_⟩
  have h0 := hfoc 0 ⟨le_rfl, hT.le⟩
  have hDle : D ≤ 0 := by nlinarith
  linarith

/-- `u` is **saturated** for the traits `x`: it is nonnegative, and at the resources
`equilibriumResources η g x u` every consumer has nonpositive growth, zero where it is present. -/
private def IsSaturated (d : E → ℝ) (η : Fin r → E → ℝ) (g : Fin r → ℝ) (x : Fin n → E)
    (u : Fin n → ℝ) : Prop :=
  0 ≤ u ∧ ∀ i, ∑ k, η k (x i) * equilibriumResources η g x u k ≤ d (x i) ∧
    (0 < u i → ∑ k, η k (x i) * equilibriumResources η g x u k = d (x i))

private theorem exists_isSaturated (X : Set E) (d : E → ℝ) (η : Fin r → E → ℝ) (g : Fin r → ℝ)
    (hd_pos : ∀ y ∈ X, 0 < d y) (hη_pos : ∀ k y, y ∈ X → 0 < η k y) (hg_pos : ∀ k, 0 < g k)
    (x : Fin n → E) (hx : ∀ i, x i ∈ X) : ∃ u, IsSaturated d η g x u := by
  obtain ⟨u, hu, hsat⟩ := exists_saturated_aux (fun i => d (x i)) (fun k i => η k (x i)) g
    (fun i => hd_pos _ (hx i)) (fun k i => (hη_pos k _ (hx i)).le) hg_pos
  exact ⟨u, hu, hsat⟩

/-- The total consumption `s_k(u) = ∑_j η_k(x_j) u_j` of resource `k`. -/
private noncomputable def consumption (η : Fin r → E → ℝ) (x : Fin n → E) (u : Fin n → ℝ)
    (k : Fin r) : ℝ :=
  ∑ j, η k (x j) * u j

/-- **Saturated points are unique**, by the monotonicity of the resources and assumption (3.2)
for the traits in the union of the two supports. -/
private theorem isSaturated_unique (X : Set E) (d : E → ℝ) (η : Fin r → E → ℝ) (g : Fin r → ℝ)
    (hη_pos : ∀ k y, y ∈ X → 0 < η k y) (hg_pos : ∀ k, 0 < g k)
    (hA4 : ∀ (m : ℕ) (y : Fin m → E), (∀ i, y i ∈ X) → Function.Injective y →
      Set.Subsingleton {u : Fin m → ℝ | 0 ≤ u ∧
        ∀ i, d (y i) = ∑ k, η k (y i) * equilibriumResources η g y u k})
    (x : Fin n → E) (hx : ∀ i, x i ∈ X) (hinj : Function.Injective x)
    {u u' : Fin n → ℝ} (hsatu : IsSaturated d η g x u) (hsatu' : IsSaturated d η g x u') :
    u = u' := by
  obtain ⟨hu, hsat⟩ := hsatu
  obtain ⟨hu', hsat'⟩ := hsatu'
  classical
  have hu0 : ∀ i, 0 ≤ u i := fun i => hu i
  have hu'0 : ∀ i, 0 ≤ u' i := fun i => hu' i
  set s := consumption η x u with hs
  set s' := consumption η x u' with hs'
  have hsnn : ∀ k, 0 ≤ s k := fun k =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hη_pos k _ (hx j)).le (hu0 j)
  have hs'nn : ∀ k, 0 ≤ s' k := fun k =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hη_pos k _ (hx j)).le (hu'0 j)
  have hR : ∀ k, equilibriumResources η g x u k = g k / (1 + s k) := fun k => rfl
  have hR' : ∀ k, equilibriumResources η g x u' k = g k / (1 + s' k) := fun k => rfl
  -- the slack `c_i(u) = d(x_i) - ∑_k η_k(x_i) R_k(u) ≥ 0`, which vanishes where `u_i > 0`
  set c : Fin n → ℝ := fun i => d (x i) - ∑ k, η k (x i) * (g k / (1 + s k)) with hc
  set c' : Fin n → ℝ := fun i => d (x i) - ∑ k, η k (x i) * (g k / (1 + s' k)) with hc'
  have hcnn : ∀ i, 0 ≤ c i := fun i => by
    have := (hsat i).1
    simp only [hR] at this
    simp only [hc]
    linarith
  have hc'nn : ∀ i, 0 ≤ c' i := fun i => by
    have := (hsat' i).1
    simp only [hR'] at this
    simp only [hc']
    linarith
  have hcu : ∀ i, u i * c i = 0 := fun i => by
    rcases (hu0 i).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · have := (hsat i).2 h
      simp only [hR] at this
      simp only [hc, this, sub_self, mul_zero]
  have hcu' : ∀ i, u' i * c' i = 0 := fun i => by
    rcases (hu'0 i).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · have := (hsat' i).2 h
      simp only [hR'] at this
      simp only [hc', this, sub_self, mul_zero]
  -- monotonicity: `∑_i (u_i - u'_i)(c_i - c'_i) ≤ 0`
  have hle : ∑ i, (u i - u' i) * (c i - c' i) ≤ 0 := by
    have : ∀ i, (u i - u' i) * (c i - c' i) = -(u' i * c i) - u i * c' i := fun i => by
      have h1 := hcu i
      have h2 := hcu' i
      linear_combination h1 + h2
    rw [Finset.sum_congr rfl fun i _ => this i]
    have h3 : ∀ i, 0 ≤ u' i * c i + u i * c' i := fun i =>
      add_nonneg (mul_nonneg (hu'0 i) (hcnn i)) (mul_nonneg (hu0 i) (hc'nn i))
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h3 i
    have hrw : ∀ i, -(u' i * c i) - u i * c' i = -(u' i * c i + u i * c' i) := fun i => by ring
    simp only [hrw, Finset.sum_neg_distrib]
    linarith [this]
  -- and it equals `∑_k g_k (s_k - s'_k)² / ((1 + s_k)(1 + s'_k)) ≥ 0`
  have heq : ∑ i, (u i - u' i) * (c i - c' i) =
      ∑ k, g k * (s k - s' k) ^ 2 / ((1 + s k) * (1 + s' k)) := by
    have hci : ∀ i, c i - c' i = -∑ k, η k (x i) * (g k / (1 + s k) - g k / (1 + s' k)) :=
      fun i => by
        simp only [hc, hc', mul_sub, Finset.sum_sub_distrib]
        ring
    simp only [hci, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsk : ∑ i, (u i - u' i) * (η k (x i) * (g k / (1 + s k) - g k / (1 + s' k))) =
        (s k - s' k) * (g k / (1 + s k) - g k / (1 + s' k)) := by
      simp only [hs, hs', consumption, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsk]
    have h1 : (1 + s k) ≠ 0 := by linarith [hsnn k]
    have h2 : (1 + s' k) ≠ 0 := by linarith [hs'nn k]
    field_simp
    ring
  have hterm : ∀ k, 0 ≤ g k * (s k - s' k) ^ 2 / ((1 + s k) * (1 + s' k)) := fun k => by
    have h1 : 0 < 1 + s k := by linarith [hsnn k]
    have h2 : 0 < 1 + s' k := by linarith [hs'nn k]
    have := hg_pos k
    positivity
  have hzero : ∀ k, s k = s' k := by
    intro k
    have hsum0 : ∑ k, g k * (s k - s' k) ^ 2 / ((1 + s k) * (1 + s' k)) = 0 :=
      le_antisymm (heq ▸ hle) (Finset.sum_nonneg fun k _ => hterm k)
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hterm k).1 hsum0 k (Finset.mem_univ k)
    have h1 : 0 < 1 + s k := by linarith [hsnn k]
    have h2 : 0 < 1 + s' k := by linarith [hs'nn k]
    have hg := hg_pos k
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · linarith
      · nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 h]
    · nlinarith
  -- the union of the supports, enumerated
  set S : Finset (Fin n) := Finset.univ.filter fun i => 0 < u i ∨ 0 < u' i with hS
  have hoff : ∀ i, i ∉ S → u i = 0 ∧ u' i = 0 := fun i hi => by
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hi
    exact ⟨le_antisymm hi.1 (hu0 i), le_antisymm hi.2 (hu'0 i)⟩
  let e : Fin S.card ≃ S := S.equivFin.symm
  let y : Fin S.card → E := fun j => x (e j)
  have hyX : ∀ j, y j ∈ X := fun j => hx _
  have hyinj : Function.Injective y := fun j₁ j₂ h =>
    e.injective (Subtype.ext (hinj h))
  have hres : ∀ (w : Fin n → ℝ), (∀ i, i ∉ S → w i = 0) → ∀ k,
      equilibriumResources η g y (fun j => w (e j)) k = equilibriumResources η g x w k := by
    intro w hw k
    simp only [equilibriumResources]
    congr 2
    rw [Equiv.sum_comp e (fun i : S => η k (x i) * w i), Finset.sum_coe_sort S
      (fun i => η k (x i) * w i)]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    rw [hw i hi, mul_zero]
  have hmem : ∀ (w : Fin n → ℝ), 0 ≤ w → (∀ i, i ∉ S → w i = 0) →
      (∀ i, i ∈ S → ∑ k, η k (x i) * (g k / (1 + s k)) = d (x i)) →
      (∀ k, equilibriumResources η g x w k = g k / (1 + s k)) →
      (fun j => w (e j)) ∈ {v : Fin S.card → ℝ | 0 ≤ v ∧
        ∀ i, d (y i) = ∑ k, η k (y i) * equilibriumResources η g y v k} := by
    intro w hw0 hw hdS hwR
    refine ⟨fun j => hw0 _, fun j => ?_⟩
    simp only [y, hres w hw, hwR]
    exact (hdS _ (e j).2).symm
  have hdS : ∀ i, i ∈ S → ∑ k, η k (x i) * (g k / (1 + s k)) = d (x i) := by
    intro i hi
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with h | h
    · have := (hsat i).2 h
      simpa only [hR] using this
    · have := (hsat' i).2 h
      simp only [hR', ← hzero] at this
      exact this
  have h1 := hmem u hu (fun i hi => (hoff i hi).1) hdS (fun k => hR k)
  have h2 := hmem u' hu' (fun i hi => (hoff i hi).2) hdS (fun k => by rw [hR', hzero])
  have hv := hA4 S.card y hyX hyinj h1 h2
  funext i
  by_cases hi : i ∈ S
  · have := congrFun hv (e.symm ⟨i, hi⟩)
    simpa using this
  · rw [(hoff i hi).1, (hoff i hi).2]

end Saturated

/-! ### The saturated equilibrium -/

section Equilibrium

variable {E : Type*} {n r : ℕ} {X : Set E} {d : E → ℝ} {η : Fin r → E → ℝ} {g : Fin r → ℝ}
  {x : Fin n → E}

private theorem consumption_nonneg (hη_pos : ∀ k y, y ∈ X → 0 < η k y) (hx : ∀ i, x i ∈ X)
    {u : Fin n → ℝ} (hu : 0 ≤ u) (k : Fin r) : 0 ≤ consumption η x u k :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hη_pos k _ (hx j)).le (hu j)

private theorem equilibriumResources_eq (u : Fin n → ℝ) (k : Fin r) :
    equilibriumResources η g x u k = g k / (1 + consumption η x u k) := rfl

private theorem equilibriumResources_pos (hη_pos : ∀ k y, y ∈ X → 0 < η k y)
    (hg_pos : ∀ k, 0 < g k) (hx : ∀ i, x i ∈ X) {u : Fin n → ℝ} (hu : 0 ≤ u) (k : Fin r) :
    0 < equilibriumResources η g x u k := by
  rw [equilibriumResources_eq]
  have := consumption_nonneg hη_pos hx hu k
  have := hg_pos k
  positivity

/-- At a nonnegative equilibrium the resources are `equilibriumResources`. -/
private theorem resources_of_vectorField_eq_zero (hη_pos : ∀ k y, y ∈ X → 0 < η k y)
    (hx : ∀ i, x i ∈ X) {e : (Fin n → ℝ) × (Fin r → ℝ)} (he : 0 ≤ e)
    (hF : vectorField d η g x e = 0) (k : Fin r) :
    e.2 k = equilibriumResources η g x e.1 k := by
  have h := congrFun (congrArg Prod.snd hF) k
  simp only [vectorField, Prod.snd_zero, Pi.zero_apply] at h
  have hpos : 0 < 1 + consumption η x e.1 k := by
    have := consumption_nonneg hη_pos hx he.1 k
    linarith
  rw [equilibriumResources_eq, eq_div_iff hpos.ne']
  simp only [consumption] at hpos ⊢
  linarith

/-- A saturated point and its resources form an equilibrium. -/
private theorem vectorField_eq_zero_of_isSaturated (hη_pos : ∀ k y, y ∈ X → 0 < η k y)
    (hx : ∀ i, x i ∈ X) {u : Fin n → ℝ} (hsat : IsSaturated d η g x u) :
    vectorField d η g x (u, equilibriumResources η g x u) = 0 := by
  refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
  · simp only [vectorField, Prod.fst_zero, Pi.zero_apply]
    rcases (show (0 : ℝ) ≤ u i from hsat.1 i).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · rw [(hsat.2 i).2 h, neg_add_cancel, mul_zero]
  · simp only [vectorField, Prod.snd_zero, Pi.zero_apply]
    have hpos : 0 < 1 + consumption η x u k := by
      have := consumption_nonneg hη_pos hx hsat.1 k
      linarith
    rw [equilibriumResources_eq]
    simp only [consumption] at hpos ⊢
    field_simp
    ring

/-- A nonnegative equilibrium whose absent consumers have nonpositive growth comes from a
saturated point. -/
private theorem isSaturated_of_vectorField_eq_zero (hη_pos : ∀ k y, y ∈ X → 0 < η k y)
    (hx : ∀ i, x i ∈ X) {e : (Fin n → ℝ) × (Fin r → ℝ)} (he : 0 ≤ e)
    (hF : vectorField d η g x e = 0)
    (hstab : ∀ i, e.1 i = 0 → -d (x i) + ∑ k, η k (x i) * e.2 k ≤ 0) :
    IsSaturated d η g x e.1 := by
  have hR := resources_of_vectorField_eq_zero hη_pos hx he hF
  refine ⟨he.1, fun i => ?_⟩
  have h := congrFun (congrArg Prod.fst hF) i
  simp only [vectorField, Prod.fst_zero, Pi.zero_apply] at h
  simp only [← hR]
  rcases (show (0 : ℝ) ≤ e.1 i from he.1 i).eq_or_lt with h0 | h0
  · refine ⟨by linarith [hstab i h0.symm], fun h' => absurd h' (by rw [← h0]; exact lt_irrefl 0)⟩
  · have h1 : -d (x i) + ∑ k, η k (x i) * e.2 k = 0 :=
      (mul_eq_zero.1 h).resolve_left h0.ne'
    exact ⟨by linarith, fun _ => by linarith⟩

end Equilibrium

/-! ### Dynamics -/

section Dynamics

open MathlibExt.Biology.Epidemiology.SEIRVital (volterra volterra_nonneg hasDerivAt_volterra
  le_of_volterra_le le_two_mul_of_volterra_le)

variable {E : Type*} {n r : ℕ}

private theorem hasDerivWithinAt_fst_apply {z : ℝ → (Fin n → ℝ) × (Fin r → ℝ)}
    {z' : (Fin n → ℝ) × (Fin r → ℝ)} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt z z' s t)
    (i : Fin n) : HasDerivWithinAt (fun t => (z t).1 i) (z'.1 i) s t :=
  hasDerivWithinAt_pi.1
    ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin r → ℝ)).hasFDerivAt.comp_hasDerivWithinAt t h) i

private theorem hasDerivWithinAt_snd_apply {z : ℝ → (Fin n → ℝ) × (Fin r → ℝ)}
    {z' : (Fin n → ℝ) × (Fin r → ℝ)} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt z z' s t)
    (k : Fin r) : HasDerivWithinAt (fun t => (z t).2 k) (z'.2 k) s t :=
  hasDerivWithinAt_pi.1
    ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin r → ℝ)).hasFDerivAt.comp_hasDerivWithinAt t h) k

private theorem hasDerivAt_fst_apply {z : ℝ → (Fin n → ℝ) × (Fin r → ℝ)}
    {z' : (Fin n → ℝ) × (Fin r → ℝ)} {t : ℝ} (h : HasDerivAt z z' t) (i : Fin n) :
    HasDerivAt (fun t => (z t).1 i) (z'.1 i) t :=
  hasDerivAt_pi.1
    ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin r → ℝ)).hasFDerivAt.comp_hasDerivAt t h) i

private theorem hasDerivAt_snd_apply {z : ℝ → (Fin n → ℝ) × (Fin r → ℝ)}
    {z' : (Fin n → ℝ) × (Fin r → ℝ)} {t : ℝ} (h : HasDerivAt z z' t) (k : Fin r) :
    HasDerivAt (fun t => (z t).2 k) (z'.2 k) t :=
  hasDerivAt_pi.1
    ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin r → ℝ)).hasFDerivAt.comp_hasDerivAt t h) k

private theorem continuous_vectorField (d : E → ℝ) (η : Fin r → E → ℝ) (g : Fin r → ℝ)
    (x : Fin n → E) : Continuous (vectorField d η g x) := by
  unfold vectorField
  fun_prop

variable {X : Set E} {d : E → ℝ} {η : Fin r → E → ℝ} {g : Fin r → ℝ} {x : Fin n → E}
  {z : ℝ → (Fin n → ℝ) × (Fin r → ℝ)}

/-- The consumer densities stay positive. -/
private theorem fst_pos (hz : IsIntegralCurveOn z (fun _ => vectorField d η g x) (Ici 0))
    (hz0 : ∀ i, 0 < (z 0).1 i) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) : 0 < (z t).1 i := by
  have hc := hz.continuousOn
  refine MathlibExt.Analysis.ODE.BarrierDissipation.pos_of_hasDerivWithinAt_eq_mul
    (d := fun t => (z t).1 i) (g := fun t => -d (x i) + ∑ k, η k (x i) * (z t).2 k) ?_
    (fun t ht => ?_) (hz0 i) ht
  · refine continuousOn_const.add (continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ?_)
    exact (continuous_apply k).comp_continuousOn (continuous_snd.comp_continuousOn hc)
  · have h := hasDerivWithinAt_fst_apply (hz t ht) i
    simp only [vectorField] at h
    convert h using 1
    ring

/-- The resource concentrations stay nonnegative. -/
private theorem snd_nonneg (hg_pos : ∀ k, 0 < g k)
    (hz : IsIntegralCurveOn z (fun _ => vectorField d η g x) (Ici 0)) (hz0 : 0 ≤ (z 0).2)
    (k : Fin r) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (z t).2 k := by
  have hc := hz.continuousOn
  have key := image_le_of_deriv_right_lt_deriv_boundary' (a := 0) (b := t)
    (f := fun s => -(z s).2 k)
    (f' := fun s => -(g k - (z s).2 k * (1 + ∑ j, η k (x j) * (z s).1 j)))
    (B := fun _ => 0) (B' := fun _ => 0)
    (((continuous_apply k).comp_continuousOn
      (continuous_snd.comp_continuousOn (hc.mono Icc_subset_Ici_self))).neg)
    (fun s hs => by
      have h := hasDerivWithinAt_snd_apply ((hz s hs.1).mono (Ici_subset_Ici.2 hs.1)) k
      simp only [vectorField] at h
      exact h.neg)
    (by simpa using hz0 k)
    continuousOn_const (fun s _ => hasDerivWithinAt_const _ _ _)
    (fun s _ hs => by
      have h0 : (z s).2 k = 0 := by simpa using hs
      simp only [h0, zero_mul, sub_zero]
      linarith [hg_pos k])
  have := key ⟨ht, le_rfl⟩
  linarith

/-- The resource concentrations are positive at every positive time. -/
private theorem snd_pos (hg_pos : ∀ k, 0 < g k)
    (hz : IsIntegralCurveOn z (fun _ => vectorField d η g x) (Ici 0)) (hz0 : 0 ≤ (z 0).2)
    (k : Fin r) {t : ℝ} (ht : 0 < t) : 0 < (z t).2 k :=
  MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_nonneg_of_hasDerivAt
    (x := fun s => (z s).2 k) (fun _ hτ => snd_nonneg hg_pos hz hz0 k hτ)
    (hasDerivAt_snd_apply ((hz t ht.le).hasDerivAt (Ici_mem_nhds ht)) k) ht fun h0 => by
      simp only [vectorField, show (z t).2 k = 0 from h0, zero_mul, sub_zero]
      exact hg_pos k

/-! #### The Lyapunov function -/

/-- The Lyapunov function (3.13) of the source, up to a constant: a sum of Volterra functions
`volterra a y = y - a - a log (y / a)`, where `volterra 0 y = y`. -/
private noncomputable def lyap (ueq : Fin n → ℝ) (Req : Fin r → ℝ)
    (p : (Fin n → ℝ) × (Fin r → ℝ)) : ℝ :=
  ∑ i, volterra (ueq i) (p.1 i) + ∑ k, volterra (Req k) (p.2 k)

/-- Its derivative along the field: (3.15) of the source, with `c i` the growth deficit of
consumer `i` and `σ k` the consumption of resource `k` at the equilibrium. -/
private noncomputable def lyapDeriv (c : Fin n → ℝ) (σ Req : Fin r → ℝ)
    (p : (Fin n → ℝ) × (Fin r → ℝ)) : ℝ :=
  -(∑ i, c i * p.1 i) - ∑ k, (1 + σ k) * (p.2 k - Req k) ^ 2 / p.2 k

private theorem volterra_zero_left (y : ℝ) : volterra 0 y = y := by
  simp [volterra]

private theorem hasDerivAt_volterra' (a : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (volterra a) (1 - a / s) s := by
  rcases eq_or_ne a 0 with rfl | ha
  · have h : volterra 0 = id := funext volterra_zero_left
    rw [h, zero_div, sub_zero]
    exact hasDerivAt_id s
  · exact hasDerivAt_volterra ha hs

private theorem volterra_nonneg' {a y : ℝ} (ha : 0 ≤ a) (hy : 0 < y) : 0 ≤ volterra a y := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [volterra_zero_left]
    exact hy.le
  · exact volterra_nonneg ha hy

private theorem le_two_mul_of_volterra_le' {a y C : ℝ} (ha : 0 ≤ a) (hy : 0 < y)
    (h : volterra a y ≤ C) : y ≤ 2 * (C + a) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [volterra_zero_left] at h
    linarith
  · exact le_two_mul_of_volterra_le ha hy h

/-- The computation (3.14)–(3.15) of the source. -/
private theorem lyap_deriv_eq (d : E → ℝ) (η : Fin r → E → ℝ) (g : Fin r → ℝ) (x : Fin n → E)
    (ueq : Fin n → ℝ) (Req σ : Fin r → ℝ) (c : Fin n → ℝ)
    (hc : ∀ i, c i = d (x i) - ∑ k, η k (x i) * Req k) (hueqc : ∀ i, ueq i * c i = 0)
    (hσ : ∀ k, σ k = ∑ j, η k (x j) * ueq j) (hg : ∀ k, g k = Req k * (1 + σ k))
    (p : (Fin n → ℝ) × (Fin r → ℝ)) (hp1 : ∀ i, p.1 i ≠ 0) (hp2 : ∀ k, p.2 k ≠ 0) :
    ∑ i, (1 - ueq i / p.1 i) * (vectorField d η g x p).1 i +
      ∑ k, (1 - Req k / p.2 k) * (vectorField d η g x p).2 k = lyapDeriv c σ Req p := by
  simp only [vectorField, lyapDeriv]
  have h1 : ∀ i, (1 - ueq i / p.1 i) * (p.1 i * (-d (x i) + ∑ k, η k (x i) * p.2 k)) =
      -(c i * p.1 i) + ∑ k, η k (x i) * (p.1 i - ueq i) * (p.2 k - Req k) := by
    intro i
    have e1 : (1 - ueq i / p.1 i) * (p.1 i * (-d (x i) + ∑ k, η k (x i) * p.2 k)) =
        (p.1 i - ueq i) * (-d (x i) + ∑ k, η k (x i) * p.2 k) := by
      field_simp [hp1 i]
    have e2 : -d (x i) + ∑ k, η k (x i) * p.2 k = -c i + ∑ k, η k (x i) * (p.2 k - Req k) := by
      rw [hc i]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    have e3 : (p.1 i - ueq i) * ∑ k, η k (x i) * (p.2 k - Req k) =
        ∑ k, η k (x i) * (p.1 i - ueq i) * (p.2 k - Req k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1, e2, mul_add, e3]
    linear_combination hueqc i
  have h2 : ∀ k, (1 - Req k / p.2 k) * (g k - p.2 k * (1 + ∑ j, η k (x j) * p.1 j)) =
      -((1 + σ k) * (p.2 k - Req k) ^ 2 / p.2 k) -
        (p.2 k - Req k) * (∑ j, η k (x j) * p.1 j - σ k) := by
    intro k
    rw [hg k]
    field_simp [hp2 k]
    ring
  have h3 : ∑ i, ∑ k, η k (x i) * (p.1 i - ueq i) * (p.2 k - Req k) =
      ∑ k, (p.2 k - Req k) * (∑ j, η k (x j) * p.1 j - σ k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hσ k, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hs1 : ∑ i, (-(c i * p.1 i) + ∑ k, η k (x i) * (p.1 i - ueq i) * (p.2 k - Req k)) =
      -(∑ i, c i * p.1 i) + ∑ k, (p.2 k - Req k) * (∑ j, η k (x j) * p.1 j - σ k) := by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, h3]
  have hs2 : ∑ k, (-((1 + σ k) * (p.2 k - Req k) ^ 2 / p.2 k) -
        (p.2 k - Req k) * (∑ j, η k (x j) * p.1 j - σ k)) =
      -(∑ k, (1 + σ k) * (p.2 k - Req k) ^ 2 / p.2 k) -
        ∑ k, (p.2 k - Req k) * (∑ j, η k (x j) * p.1 j - σ k) := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl fun k _ => h2 k, hs1, hs2]
  ring

private theorem lyap_nonneg {ueq : Fin n → ℝ} {Req : Fin r → ℝ} (hueq : 0 ≤ ueq) (hReq : 0 ≤ Req)
    {p : (Fin n → ℝ) × (Fin r → ℝ)} (hp1 : ∀ i, 0 < p.1 i) (hp2 : ∀ k, 0 < p.2 k) :
    0 ≤ lyap ueq Req p :=
  add_nonneg (Finset.sum_nonneg fun i _ => volterra_nonneg' (hueq i) (hp1 i))
    (Finset.sum_nonneg fun k _ => volterra_nonneg' (hReq k) (hp2 k))

private theorem lyapDeriv_nonpos {c : Fin n → ℝ} {σ Req : Fin r → ℝ} (hc : 0 ≤ c) (hσ : 0 ≤ σ)
    {p : (Fin n → ℝ) × (Fin r → ℝ)} (hp1 : 0 ≤ p.1) (hp2 : ∀ k, 0 < p.2 k) :
    lyapDeriv c σ Req p ≤ 0 := by
  unfold lyapDeriv
  have h1 : 0 ≤ ∑ i, c i * p.1 i := Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hp1 i)
  have h2 : 0 ≤ ∑ k, (1 + σ k) * (p.2 k - Req k) ^ 2 / p.2 k :=
    Finset.sum_nonneg fun k _ =>
      div_nonneg (mul_nonneg (by linarith [show (0 : ℝ) ≤ σ k from hσ k]) (sq_nonneg _))
        (hp2 k).le
  linarith

/-- A bound on `lyap` confines the state to a box away from `R = 0`. -/
private theorem bounds_of_lyap_le {ueq : Fin n → ℝ} {Req : Fin r → ℝ} (hueq : 0 ≤ ueq)
    (hReq : ∀ k, 0 < Req k) {p : (Fin n → ℝ) × (Fin r → ℝ)} (hp1 : ∀ i, 0 < p.1 i)
    (hp2 : ∀ k, 0 < p.2 k) {C : ℝ} (hC : lyap ueq Req p ≤ C) :
    (∀ i, p.1 i ≤ 2 * (C + ueq i)) ∧ (∀ k, p.2 k ≤ 2 * (C + Req k)) ∧
      ∀ k, Req k * Real.exp (-(C + Req k) / Req k) ≤ p.2 k := by
  have hA : 0 ≤ ∑ i, volterra (ueq i) (p.1 i) :=
    Finset.sum_nonneg fun i _ => volterra_nonneg' (hueq i) (hp1 i)
  have hB : 0 ≤ ∑ k, volterra (Req k) (p.2 k) :=
    Finset.sum_nonneg fun k _ => volterra_nonneg' (hReq k).le (hp2 k)
  unfold lyap at hC
  have hi : ∀ i, volterra (ueq i) (p.1 i) ≤ C := fun i => by
    have := Finset.single_le_sum (f := fun i => volterra (ueq i) (p.1 i))
      (fun j _ => volterra_nonneg' (hueq j) (hp1 j)) (Finset.mem_univ i)
    linarith
  have hk : ∀ k, volterra (Req k) (p.2 k) ≤ C := fun k => by
    have := Finset.single_le_sum (f := fun k => volterra (Req k) (p.2 k))
      (fun j _ => volterra_nonneg' (hReq j).le (hp2 j)) (Finset.mem_univ k)
    linarith
  exact ⟨fun i => le_two_mul_of_volterra_le' (hueq i) (hp1 i) (hi i),
    fun k => le_two_mul_of_volterra_le (hReq k) (hp2 k) (hk k),
    fun k => le_of_volterra_le (hReq k) (hp2 k) (hk k)⟩

/-! #### Convergence -/

/-- A forward solution with values in a compact set on which the field is continuous is
Lipschitz on `[0, ∞)`, so a function continuous on the compact set is uniformly continuous
along it. -/
private theorem uniformContinuousOn_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → V} {K : Set V} (hK : IsCompact K) (hF : ContinuousOn F K) {w : ℝ → V}
    (hw : ∀ t, 0 ≤ t → HasDerivAt w (F (w t)) t) (hwK : ∀ t, 0 ≤ t → w t ∈ K) {H : V → ℝ}
    (hH : ContinuousOn H K) : UniformContinuousOn (fun t => H (w t)) (Ici 0) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF
  have hlip : ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), ‖w t - w s‖ ≤ max B 0 * ‖t - s‖ := by
    intro s hs t ht
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ => (hw τ hτ).hasDerivWithinAt)
      (fun τ hτ => (hB _ (hwK τ hτ)).trans (le_max_left _ _)) (convex_Ici 0) hs ht
  have hwuc : UniformContinuousOn w (Ici 0) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    refine ⟨ε / (max B 0 + 1), by positivity, fun s hs t ht hst => ?_⟩
    rw [dist_eq_norm] at hst ⊢
    calc ‖w s - w t‖ ≤ max B 0 * ‖s - t‖ := hlip t ht s hs
      _ ≤ max B 0 * (ε / (max B 0 + 1)) :=
          mul_le_mul_of_nonneg_left hst.le (le_max_right _ _)
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [le_max_right B 0]
  exact (hK.uniformContinuousOn_of_continuous hH).comp hwuc fun t ht => hwK t ht

/-- **Barbălat along a bounded trajectory**: if `W` converges and has derivative `H ∘ w`, with
`H` continuous on a compact set holding the solution `w`, then `H (w t) → 0`. -/
private theorem tendsto_zero_of_tendsto {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → V} {K : Set V} (hK : IsCompact K) (hF : ContinuousOn F K) {w : ℝ → V}
    (hw : ∀ t, 0 ≤ t → HasDerivAt w (F (w t)) t) (hwK : ∀ t, 0 ≤ t → w t ∈ K) {W : ℝ → ℝ}
    {c : ℝ} (hW : Tendsto W atTop (𝓝 c)) {H : V → ℝ} (hH : ContinuousOn H K)
    (hWd : ∀ t, 0 ≤ t → HasDerivAt W (H (w t)) t) : Tendsto (fun t => H (w t)) atTop (𝓝 0) :=
  MetaMathlibExt.tendsto_zero_of_hasDerivAt_of_uniformContinuousOn hW hWd
    (uniformContinuousOn_comp hK hF hw hwK hH)

private theorem eq_of_mapClusterPt_of_tendsto {α β : Type*} [TopologicalSpace α] [T2Space α]
    {l : Filter β} {f : β → α} {y c : α} (hy : MapClusterPt y l f) (hf : Tendsto f l (𝓝 c)) :
    y = c :=
  eq_of_nhds_neBot (ClusterPt.mono hy hf)

/-- **Convergence to the saturated equilibrium**: the Lyapunov function of Step 2 of the source,
with Barbălat's lemma in place of its Step 3, from time `1` on, when the resources are positive. -/
private theorem tendsto_of_isIntegralCurveOn (X : Set E) (d : E → ℝ) (η : Fin r → E → ℝ)
    (g : Fin r → ℝ) (hη_pos : ∀ k y, y ∈ X → 0 < η k y) (hg_pos : ∀ k, 0 < g k)
    (hA4 : ∀ (m : ℕ) (y : Fin m → E), (∀ i, y i ∈ X) → Function.Injective y →
      Set.Subsingleton {u : Fin m → ℝ | 0 ≤ u ∧
        ∀ i, d (y i) = ∑ k, η k (y i) * equilibriumResources η g y u k})
    (x : Fin n → E) (hx : ∀ i, x i ∈ X) (hinj : Function.Injective x) {ueq : Fin n → ℝ}
    (hsat : IsSaturated d η g x ueq) {z : ℝ → (Fin n → ℝ) × (Fin r → ℝ)}
    (hz : IsIntegralCurveOn z (fun _ => vectorField d η g x) (Ici 0))
    (hz1 : ∀ i, 0 < (z 0).1 i) (hz2 : 0 ≤ (z 0).2) :
    Tendsto z atTop (𝓝 (ueq, equilibriumResources η g x ueq)) := by
  classical
  set Req := equilibriumResources η g x ueq with hReq
  set σ : Fin r → ℝ := consumption η x ueq with hσdef
  set c : Fin n → ℝ := fun i => d (x i) - ∑ k, η k (x i) * Req k with hcdef
  set F := vectorField d η g x with hFdef
  have hReqpos : ∀ k, 0 < Req k := equilibriumResources_pos hη_pos hg_pos hx hsat.1
  have hσnn : 0 ≤ σ := fun k => consumption_nonneg hη_pos hx hsat.1 k
  have hcnn : 0 ≤ c := fun i => by
    have := (hsat.2 i).1
    simp only [hcdef, Pi.zero_apply]
    linarith
  have hueqc : ∀ i, ueq i * c i = 0 := fun i => by
    rcases (show (0 : ℝ) ≤ ueq i from hsat.1 i).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · have := (hsat.2 i).2 h
      simp only [hcdef]
      rw [this, sub_self, mul_zero]
  have hgR : ∀ k, g k = Req k * (1 + σ k) := fun k => by
    have hpos : 1 + σ k ≠ 0 := by linarith [show (0 : ℝ) ≤ σ k from hσnn k]
    exact (div_mul_cancel₀ (g k) hpos).symm
  -- positivity along the solution, and the Lyapunov function
  have hu : ∀ t, 0 ≤ t → ∀ i, 0 < (z t).1 i := fun t ht i => fst_pos hz hz1 i ht
  have hR : ∀ t, 0 < t → ∀ k, 0 < (z t).2 k := fun t ht k => snd_pos hg_pos hz hz2 k ht
  have hzd : ∀ t, 0 < t → HasDerivAt z (F (z t)) t := fun t ht =>
    (hz t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hVd : ∀ t, 0 < t →
      HasDerivAt (fun t => lyap ueq Req (z t)) (lyapDeriv c σ Req (z t)) t := by
    intro t ht
    have h := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hasDerivAt_volterra' (ueq i)
        (hu t ht.le i).ne').comp t (hasDerivAt_fst_apply (hzd t ht) i)).add
      (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hasDerivAt_volterra' (Req k)
        (hR t ht k).ne').comp t (hasDerivAt_snd_apply (hzd t ht) k))
    rw [← lyap_deriv_eq d η g x ueq Req σ c (fun i => rfl) hueqc (fun k => rfl) hgR (z t)
      (fun i => (hu t ht.le i).ne') (fun k => (hR t ht k).ne')]
    exact h
  have hanti : AntitoneOn (fun t => lyap ueq Req (z t)) (Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => lyapDeriv c σ Req (z t))
      (convex_Ioi 0) (fun t ht => (hVd t ht).continuousAt.continuousWithinAt) (fun t ht => ?_)
      (fun t ht => ?_)
    · rw [interior_Ioi] at ht ⊢
      exact (hVd t ht).hasDerivWithinAt
    · rw [interior_Ioi] at ht
      exact lyapDeriv_nonpos hcnn hσnn (fun i => (hu t ht.le i).le) (hR t ht)
  -- the solution stays in a compact box from time `1` on
  set C₀ := lyap ueq Req (z 1) with hC₀
  have hC₀nn : 0 ≤ C₀ := lyap_nonneg hsat.1 (fun k => (hReqpos k).le) (hu 1 zero_le_one)
    (hR 1 one_pos)
  set ρ : Fin r → ℝ := fun k => Req k * Real.exp (-(C₀ + Req k) / Req k) with hρdef
  have hρ : ∀ k, 0 < ρ k := fun k => mul_pos (hReqpos k) (Real.exp_pos _)
  set K : Set ((Fin n → ℝ) × (Fin r → ℝ)) :=
    Icc (0, ρ) (fun i => 2 * (C₀ + ueq i), fun k => 2 * (C₀ + Req k)) with hKdef
  have hKc : IsCompact K := isCompact_Icc
  have hKpos : ∀ p ∈ K, ∀ k, 0 < p.2 k := fun p hp k => lt_of_lt_of_le (hρ k) (hp.1.2 k)
  have hzK : ∀ t, 1 ≤ t → z t ∈ K := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := bounds_of_lyap_le hsat.1 hReqpos (hu t (by linarith))
      (hR t (by linarith)) (hanti (mem_Ioi.2 one_pos) (mem_Ioi.2 (by linarith)) ht)
    exact ⟨⟨fun i => (hu t (by linarith) i).le, fun k => h3 k⟩, ⟨fun i => h1 i, fun k => h2 k⟩⟩
  -- the solution from time `1`
  set w : ℝ → (Fin n → ℝ) × (Fin r → ℝ) := fun t => z (1 + t) with hwdef
  have hwd : ∀ t, 0 ≤ t → HasDerivAt w (F (w t)) t := fun t ht => by
    have h := (hzd (1 + t) (by linarith)).scomp t ((hasDerivAt_id t).const_add 1)
    simpa [w, Function.comp_def] using h
  have hwK : ∀ t, 0 ≤ t → w t ∈ K := fun t ht => hzK _ (by linarith)
  have hWd : ∀ t, 0 ≤ t →
      HasDerivAt (fun t => lyap ueq Req (w t)) (lyapDeriv c σ Req (w t)) t := fun t ht => by
    have h := (hVd (1 + t) (by linarith)).comp t ((hasDerivAt_id t).const_add 1)
    simpa [w, Function.comp_def] using h
  have hWt : Tendsto (fun t => lyap ueq Req (w t)) atTop
      (𝓝 (⨅ t : ℝ, lyap ueq Req (w (max t 0)))) := by
    have hmono : Antitone fun t : ℝ => lyap ueq Req (w (max t 0)) := fun s t hst =>
      hanti (mem_Ioi.2 (by have := le_max_right s 0; linarith))
        (mem_Ioi.2 (by have := le_max_right t 0; linarith))
        (by have := max_le_max hst (le_refl (0 : ℝ)); linarith)
    have hbdd : BddBelow (range fun t : ℝ => lyap ueq Req (w (max t 0))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨t, rfl⟩
      have := le_max_right t 0
      exact lyap_nonneg hsat.1 (fun k => (hReqpos k).le) (hu _ (by linarith))
        (hR _ (by linarith))
    refine (tendsto_atTop_ciInf hmono hbdd).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [max_eq_left ht]
  have hHc : ContinuousOn (lyapDeriv c σ Req) K := by
    have h1 : Continuous fun p : (Fin n → ℝ) × (Fin r → ℝ) => ∑ i, c i * p.1 i := by fun_prop
    have h2 : ContinuousOn (fun p : (Fin n → ℝ) × (Fin r → ℝ) =>
        ∑ k, (1 + σ k) * (p.2 k - Req k) ^ 2 / p.2 k) K :=
      continuousOn_finsetSum _ fun k _ =>
        ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => (hKpos p hp k).ne'
    exact h1.continuousOn.neg.sub h2
  have hFc : ContinuousOn F K := (continuous_vectorField d η g x).continuousOn
  -- Barbălat for the Lyapunov function
  have hH0 : Tendsto (fun t => lyapDeriv c σ Req (w t)) atTop (𝓝 0) :=
    tendsto_zero_of_tendsto hKc hFc hwd hwK hWt hHc hWd
  have hneg : Tendsto (fun t => -lyapDeriv c σ Req (w t)) atTop (𝓝 0) := by
    simpa using hH0.neg
  have hP : ∀ t, 0 ≤ t → 0 ≤ ∑ i, c i * (w t).1 i := fun t ht =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hcnn i) ((hwK t ht).1.1 i)
  have hQterm : ∀ t, 0 ≤ t → ∀ k, 0 ≤ (1 + σ k) * ((w t).2 k - Req k) ^ 2 / (w t).2 k :=
    fun t ht k => div_nonneg (mul_nonneg (by linarith [show (0 : ℝ) ≤ σ k from hσnn k])
      (sq_nonneg _)) (hKpos _ (hwK t ht) k).le
  have hnegH : ∀ t, -lyapDeriv c σ Req (w t) =
      (∑ i, c i * (w t).1 i) + ∑ k, (1 + σ k) * ((w t).2 k - Req k) ^ 2 / (w t).2 k := by
    intro t
    simp only [lyapDeriv]
    ring
  have hci : ∀ i, Tendsto (fun t => c i * (w t).1 i) atTop (𝓝 0) := fun i => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hneg ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact mul_nonneg (hcnn i) ((hwK t ht).1.1 i)
    · filter_upwards [eventually_ge_atTop 0] with t ht
      have h1 := Finset.single_le_sum (f := fun i => c i * (w t).1 i)
        (fun j _ => mul_nonneg (hcnn j) ((hwK t ht).1.1 j)) (Finset.mem_univ i)
      have h2 : 0 ≤ ∑ k, (1 + σ k) * ((w t).2 k - Req k) ^ 2 / (w t).2 k :=
        Finset.sum_nonneg fun k _ => hQterm t ht k
      rw [hnegH t]
      linarith
  have hRk : ∀ k, Tendsto (fun t => (w t).2 k) atTop (𝓝 (Req k)) := fun k => by
    have hM : 0 ≤ 2 * (C₀ + Req k) := by linarith [hReqpos k]
    have hsq : Tendsto (fun t => ((w t).2 k - Req k) ^ 2) atTop (𝓝 0) := by
      have h := hneg.const_mul (2 * (C₀ + Req k))
      rw [mul_zero] at h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
      · exact Eventually.of_forall fun t => sq_nonneg _
      · filter_upwards [eventually_ge_atTop 0] with t ht
        have hRpos := hKpos _ (hwK t ht) k
        have hRle : (w t).2 k ≤ 2 * (C₀ + Req k) := (hwK t ht).2.2 k
        have hterm : ((w t).2 k - Req k) ^ 2 / (w t).2 k ≤
            (1 + σ k) * ((w t).2 k - Req k) ^ 2 / (w t).2 k := by
          rw [mul_div_assoc]
          exact le_mul_of_one_le_left (div_nonneg (sq_nonneg _) hRpos.le)
            (by linarith [show (0 : ℝ) ≤ σ k from hσnn k])
        have hsingle := Finset.single_le_sum
          (f := fun k => (1 + σ k) * ((w t).2 k - Req k) ^ 2 / (w t).2 k)
          (fun j _ => hQterm t ht j) (Finset.mem_univ k)
        have hQle : (1 + σ k) * ((w t).2 k - Req k) ^ 2 / (w t).2 k ≤
            -lyapDeriv c σ Req (w t) := by
          rw [hnegH t]
          linarith [hP t ht]
        calc ((w t).2 k - Req k) ^ 2 = (w t).2 k * (((w t).2 k - Req k) ^ 2 / (w t).2 k) := by
              field_simp
          _ ≤ 2 * (C₀ + Req k) * (((w t).2 k - Req k) ^ 2 / (w t).2 k) :=
              mul_le_mul_of_nonneg_right hRle (div_nonneg (sq_nonneg _) hRpos.le)
          _ ≤ 2 * (C₀ + Req k) * -lyapDeriv c σ Req (w t) :=
              mul_le_mul_of_nonneg_left (hterm.trans hQle) hM
    have habs : Tendsto (fun t => |(w t).2 k - Req k|) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hsq
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using h
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.norm_eq_abs] using habs
  -- Barbălat for each resource
  have hsk : ∀ k, Tendsto (fun t => consumption η x (w t).1 k) atTop (𝓝 (σ k)) := fun k => by
    have hF2 : Tendsto (fun t => (F (w t)).2 k) atTop (𝓝 0) :=
      tendsto_zero_of_tendsto hKc hFc hwd hwK (hRk k) (H := fun p => (F p).2 k)
        ((continuous_apply k).comp (continuous_snd.comp
          (continuous_vectorField d η g x))).continuousOn
        (fun t ht => hasDerivAt_snd_apply (hwd t ht) k)
    have hlim : Tendsto (fun t => (g k - (F (w t)).2 k) / (w t).2 k - 1) atTop
        (𝓝 ((g k - 0) / Req k - 1)) :=
      ((tendsto_const_nhds.sub hF2).div (hRk k) (hReqpos k).ne').sub_const 1
    have heq : (g k - 0) / Req k - 1 = σ k := by
      rw [hgR k, sub_zero]
      field_simp [(hReqpos k).ne']
      ring
    rw [heq] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have hRpos := hKpos _ (hwK t ht) k
    simp only [hFdef, vectorField, consumption]
    field_simp
    ring
  -- every cluster point is the saturated equilibrium
  have hclust : ∀ p ∈ K, MapClusterPt p atTop w → p = (ueq, Req) := by
    intro p hpK hp
    have hp2 : p.2 = Req := funext fun k =>
      eq_of_mapClusterPt_of_tendsto (hp.continuousAt_comp
        (f := fun q : (Fin n → ℝ) × (Fin r → ℝ) => q.2 k) (by fun_prop)) (hRk k)
    have hps : ∀ k, consumption η x p.1 k = σ k := fun k =>
      eq_of_mapClusterPt_of_tendsto (hp.continuousAt_comp
        (f := fun q : (Fin n → ℝ) × (Fin r → ℝ) => consumption η x q.1 k)
        (by unfold consumption; fun_prop)) (hsk k)
    have hpc : ∀ i, c i * p.1 i = 0 := fun i =>
      eq_of_mapClusterPt_of_tendsto (hp.continuousAt_comp
        (f := fun q : (Fin n → ℝ) × (Fin r → ℝ) => c i * q.1 i) (by fun_prop)) (hci i)
    have hres : equilibriumResources η g x p.1 = Req := funext fun k => by
      rw [equilibriumResources_eq, hps k, hReq, equilibriumResources_eq]
    have hsatp : IsSaturated d η g x p.1 := by
      refine ⟨hpK.1.1, fun i => ?_⟩
      rw [hres]
      have hci' : ∑ k, η k (x i) * Req k = d (x i) - c i := by
        simp only [hcdef]
        ring
      refine ⟨by rw [hci']; linarith [show (0 : ℝ) ≤ c i from hcnn i], fun hpos => ?_⟩
      have h0 : c i = 0 := (mul_eq_zero.1 (hpc i)).resolve_right hpos.ne'
      rw [hci', h0, sub_zero]
    exact Prod.ext (isSaturated_unique X d η g hη_pos hg_pos hA4 x hx hinj hsatp hsat) hp2
  have hwT : Tendsto w atTop (𝓝 (ueq, Req)) :=
    hKc.tendsto_nhds_of_unique_mapClusterPt (eventually_atTop.2 ⟨0, hwK⟩) hclust
  refine (hwT.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)).congr fun t => ?_
  simp only [Function.comp_apply, id, w]
  congr 1
  ring

end Dynamics

/-! ### The theorem -/

/-- **Global convergence of the multi-resource chemostat.** For positive C² death rates and
consumption efficiencies on a compact trait space and positive resource inflows, assume (3.1):
`d y < ∑_k η_k(y) g_k` for every trait `y`; and (3.2): for every finite family of distinct traits
`y_1, …, y_m`, at most one nonnegative `u` satisfies `d(y_i) = ∑_k η_k(y_i) R_k(u)` for every `i`,
where `R_k(u) = g_k / (1 + ∑_j η_k(y_j) u_j)` (`equilibriumResources`). Then every finite nonempty
collection of distinct traits has a nonnegative equilibrium attracting every forward solution
with strictly positive initial consumer densities and nonnegative initial resources. It is the
unique nonnegative equilibrium that is saturated: each absent consumer has nonpositive growth.
At every nonnegative equilibrium the resources are `g_k / (1 + ∑_j η_k(x_j) u_j)`.

The compact trait space is represented by a subset `X` of a real normed vector space; C² means
`ContDiffOn ℝ 2` on `X`. Forward solutions use derivatives within `[0, ∞)`, including at time zero.

The proof uses neither the compactness of `X`, nor the smoothness of `d` and `η`, nor
assumption (3.1), nor `1 ≤ n`; the statement keeps them as part of the model.

Source: Nicolas Champagnat, Pierre-Emmanuel Jabin and Sylvie Méléard, "Adaptation in a stochastic
multi-resources chemostat model", Journal de Mathématiques Pures et Appliquées 101(6) (2014),
755–788, https://doi.org/10.1016/j.matpur.2013.10.003. Numbering as in arXiv:1302.0552v1 (2013):
system (2.11), p. 11; assumptions (3.1) and (3.2), p. 12; Theorem 3.2, p. 14. -/
theorem exists_equilibrium_globalConvergence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n r : ℕ} (X : Set E) (_hX : IsCompact X)
    (d : E → ℝ) (η : Fin r → E → ℝ) (g : Fin r → ℝ)
    (_hd_smooth : ContDiffOn ℝ 2 d X) (_hη_smooth : ∀ k, ContDiffOn ℝ 2 (η k) X)
    (hd_pos : ∀ y ∈ X, 0 < d y) (hη_pos : ∀ k y, y ∈ X → 0 < η k y)
    (hg_pos : ∀ k, 0 < g k)
    (_hA3 : ∀ y ∈ X, d y < ∑ k, η k y * g k)
    (hA4 : ∀ (m : ℕ) (y : Fin m → E), (∀ i, y i ∈ X) → Function.Injective y →
      Set.Subsingleton {u : Fin m → ℝ | 0 ≤ u ∧
        ∀ i, d (y i) = ∑ k, η k (y i) * equilibriumResources η g y u k})
    (_hn : 1 ≤ n) (x : Fin n → E) (hx : ∀ i, x i ∈ X)
    (hdistinct : Function.Injective x) :
    ∃ e : (Fin n → ℝ) × (Fin r → ℝ),
      0 ≤ e ∧ vectorField d η g x e = 0 ∧
      (∀ i, e.1 i = 0 → -d (x i) + ∑ k, η k (x i) * e.2 k ≤ 0) ∧
      (∀ e' : (Fin n → ℝ) × (Fin r → ℝ), 0 ≤ e' → vectorField d η g x e' = 0 →
        (∀ i, e'.1 i = 0 → -d (x i) + ∑ k, η k (x i) * e'.2 k ≤ 0) → e' = e) ∧
      (∀ z : ℝ → (Fin n → ℝ) × (Fin r → ℝ),
        IsIntegralCurveOn z (fun _ => vectorField d η g x) (Set.Ici 0) →
        (∀ i, 0 < (z 0).1 i) → 0 ≤ (z 0).2 → Tendsto z atTop (𝓝 e)) ∧
      ∀ e' : (Fin n → ℝ) × (Fin r → ℝ), 0 ≤ e' → vectorField d η g x e' = 0 →
        ∀ k, e'.2 k = equilibriumResources η g x e'.1 k := by
  obtain ⟨ueq, hsat⟩ := exists_isSaturated X d η g hd_pos hη_pos hg_pos x hx
  have hR := equilibriumResources_pos hη_pos hg_pos hx hsat.1
  refine ⟨(ueq, equilibriumResources η g x ueq), ⟨hsat.1, fun k => (hR k).le⟩,
    vectorField_eq_zero_of_isSaturated hη_pos hx hsat, fun i _ => ?_, fun e' he' hF hstab => ?_,
    fun z hz hz1 hz2 =>
      tendsto_of_isIntegralCurveOn X d η g hη_pos hg_pos hA4 x hx hdistinct hsat hz hz1 hz2,
    fun e' he' hF k => resources_of_vectorField_eq_zero hη_pos hx he' hF k⟩
  · linarith [(hsat.2 i).1]
  · have h1 : e'.1 = ueq := isSaturated_unique X d η g hη_pos hg_pos hA4 x hx hdistinct
      (isSaturated_of_vectorField_eq_zero hη_pos hx he' hF hstab) hsat
    refine Prod.ext h1 (funext fun k => ?_)
    rw [resources_of_vectorField_eq_zero hη_pos hx he' hF k, h1]

end WantedExt.Biology.MultiResourceChemostatWanted
