/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.MoranGameGraphShapes
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.Analysis.Integration.UniformMeshRiemannSums
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak selection and large population size in the two-strategy Moran game

In the Moran process with `N` individuals of types `A` and `B` and payoff matrix
`!![a, b; c, d]`, the fitnesses with `i` individuals of type `A` are
`f_A(i) = (a (i-1) + b (N-i)) / (N-1)` and `f_B(i) = (c i + d (N-i-1)) / (N-1)`
(`MoranGameGraphShapes.fitA` and `fitB` with selection parameter `1`). For `N ≥ 2` and positive
payoffs, `ρ_A = fixation N a b c d 1 1` and `ρ_B = 1 - fixation N a b c d 1 (N - 1)` are the
fixation probabilities of a single `A` and of a single `B`
(`MoranGameGraphShapes.moranGame_fixation_graph_shapes`). Weak selection replaces each payoff `x`
by `1 + w x` with `w > 0` small. Sample and Allen compare the two ways of combining the limits
`w → 0` and `N → ∞`: the wN limit, weak selection first, and the Nw limit, large population
first.

## Main definitions

* `HoldsWN`, `HoldsNW`: a statement about `(N, w)` holds in the wN, resp. the Nw, limit.
* `AsympWN`, `AsympNW`: `f ∼ g + o(w)` in the wN, resp. the Nw, limit.

## Main results

* `moranGame_weakSelection_largePopulation`: for all real payoffs, the wN expansion
  `ρ_A ∼ 1/N + (w/6)(a + 2b - c - 2d) + o(w)` and the wN criteria for `ρ_A > 1/N` and for
  `ρ_A > ρ_B`; for positive payoffs, the limit of `ρ_A` as `N → ∞`; and for all real payoffs, the
  Nw expansions of `ρ_A` and the Nw criteria for `ρ_A > 1/N` and for `ρ_A > ρ_B`, with the
  borderline case `a + b = c + d` of the source's Corollaries 5, 7 and 9 corrected.

## Proof

For `N ≥ 2` and positive payoffs, `ρ_A = (∑_{k<N} t_k)⁻¹` with
`t_k = ∏_{j=1}^{k} f_B(j) / f_A(j)`, and `ρ_B = t_{N-1} ρ_A`. Under weak selection both are
differentiable in `w` near `0`, with explicit derivatives at `w = 0`, which give the wN
statements. In the borderline case `a + 2b = c + 2d`, `b = c`, `a ≠ b` the derivative of `ρ_A`
at `w = 0` vanishes, and for `N ≥ 3` the sign of `ρ_A - 1/N` comes from
`∑_k t_k ≥ N + ∑_k log t_k` and the positive second derivative of `∑_k log t_k` at `w = 0`.

For the large-population limit at positive payoffs, `log t_k` is a right Riemann sum of
`log (d + x (c - d))` minus a left Riemann sum of `log (b + x (a - b))` on the mesh `1 / (N - 1)`,
so it lies within a constant of `(N - 1) G(k / (N - 1))`, where `G(y) = ∫_0^y log f̃` with the
monotone `f̃(x) = (d + x (c - d)) / (b + x (a - b))`, and `G(1) = I`. Geometric bounds from the
convexity or concavity of `G` and dominated convergence of series give the limits of
`∑_k t_k`; when `I = 0` the trapezoidal rule gives `t_{N-1} → √(a c / (b d))`. The same estimates
compare `ρ_A` with `1/N` and with `ρ_B` for large `N` (Theorems 6 and 8 of the source). The Nw
statements follow by applying them to the payoffs `1 + w x`: the sign of `I` is that of
`c + d - a - b` for all small `w > 0` when `a + b ≠ c + d`, and that of `(a - c)(c - b)` for
every `w > 0` with positive payoffs `1 + w x` when `a + b = c + d`.

## References

* C. Sample and B. Allen, *The limits of weak selection and large population size in
  evolutionary game theory*, arXiv:1610.07081v1 (2016), Definitions 1–4, Theorems 1–4, 6 and 8
  and Corollaries 5, 7 and 9.
-/

@[expose] public section

open Filter Finset Real
open scoped Topology

namespace Domains.Biology.Ecology.MoranGameOrderOfLimits

open Domains.Biology.Ecology.MoranGameGraphShapes
open MathlibExt.Probability.BirthDeathChain
open MathlibExt.Analysis.Integration

/-! ### The two orders of limits -/

/-- **Statement true in the wN limit of weak selection and large population.** A statement
`S N w` about a population size `N : ℕ` and a selection strength `w : ℝ` holds in the wN limit
when `∃ N₀, ∀ N ≥ N₀, ∃ w₀ > 0, ∀ w, 0 < w → w < w₀ → S N w`.

Source: C. Sample and B. Allen, "The limits of weak selection and large population size in
evolutionary game theory", arXiv:1610.07081 (2016), Definition 1. -/
def HoldsWN (S : ℕ → ℝ → Prop) : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ w₀ > 0, ∀ w : ℝ, 0 < w → w < w₀ → S N w

/-- **Statement true in the Nw limit of large population and weak selection.** A statement
`S N w` about a population size `N : ℕ` and a selection strength `w : ℝ` holds in the Nw limit
when `∃ w₀ > 0, ∀ w, 0 < w → w < w₀ → ∃ N₀, ∀ N ≥ N₀, S N w`.

Source: C. Sample and B. Allen, "The limits of weak selection and large population size in
evolutionary game theory", arXiv:1610.07081 (2016), Definition 3. -/
def HoldsNW (S : ℕ → ℝ → Prop) : Prop :=
  ∃ w₀ > 0, ∀ w : ℝ, 0 < w → w < w₀ → ∃ N₀ : ℕ, ∀ N ≥ N₀, S N w

/-- **Expansion `f ∼ g + o(w)` in the wN limit of weak selection and large population.** For
`f g : ℕ → ℝ → ℝ`: there is `R : ℕ → ℝ → ℝ` with `f N w = g N w + w R N w` for every `N` and
every `w > 0`, and there is `L : ℕ → ℝ` with `R N w → L N` as `w → 0` through `w > 0` for every
large enough `N`, and `L N → 0` as `N → ∞`; that is, `lim_{N → ∞} lim_{w → 0⁺} R N w = 0`.

Source: C. Sample and B. Allen, "The limits of weak selection and large population size in
evolutionary game theory", arXiv:1610.07081 (2016), Definition 2. -/
def AsympWN (f g : ℕ → ℝ → ℝ) : Prop :=
  ∃ R : ℕ → ℝ → ℝ, (∀ N, ∀ w > 0, f N w = g N w + w * R N w) ∧
    ∃ L : ℕ → ℝ, (∀ᶠ N in atTop, Tendsto (R N) (𝓝[>] 0) (𝓝 (L N))) ∧ Tendsto L atTop (𝓝 0)

/-- **Expansion `f ∼ g + o(w)` in the Nw limit of large population and weak selection.** For
`f g : ℕ → ℝ → ℝ`: there is `R : ℕ → ℝ → ℝ` with `f N w = g N w + w R N w` for every `N` and
every `w > 0`, and there is `L : ℝ → ℝ` with `R N w → L w` as `N → ∞` for every small enough
`w > 0`, and `L w → 0` as `w → 0` through `w > 0`; that is,
`lim_{w → 0⁺} lim_{N → ∞} R N w = 0`.

Source: C. Sample and B. Allen, "The limits of weak selection and large population size in
evolutionary game theory", arXiv:1610.07081 (2016), Definition 4. -/
def AsympNW (f g : ℕ → ℝ → ℝ) : Prop :=
  ∃ R : ℕ → ℝ → ℝ, (∀ N, ∀ w > 0, f N w = g N w + w * R N w) ∧
    ∃ L : ℝ → ℝ, (∀ᶠ w in 𝓝[>] 0, Tendsto (fun N => R N w) atTop (𝓝 (L w))) ∧
      Tendsto L (𝓝[>] 0) (𝓝 0)

variable {a b c d : ℝ}

/-! ### Products of fitness ratios -/

-- The product `t_k = ∏_{i<k} f_B(i+1) / f_A(i+1)` of the game `!![a, b; c, d]` with fitness
-- equal to payoff (selection parameter `1` of `MoranGameGraphShapes.fitA` and `fitB`).
private noncomputable def tp (N : ℕ) (a b c d : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ range k, fitB N c d 1 (i + 1) / fitA N a b 1 (i + 1)

private theorem tp_zero (N : ℕ) (a b c d : ℝ) : tp N a b c d 0 = 1 := by simp [tp]

private theorem tp_succ (N : ℕ) (a b c d : ℝ) (k : ℕ) :
    tp N a b c d (k + 1) = tp N a b c d k * (fitB N c d 1 (k + 1) / fitA N a b 1 (k + 1)) := by
  rw [tp, tp, prod_range_succ]

private theorem cast_sub_one {N : ℕ} (hN : 1 ≤ N) : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
  rw [Nat.cast_sub hN, Nat.cast_one]

-- For `N ≥ 2`, the fitnesses with selection parameter `1` are affine in the state.
private theorem fitA_one_eq {N : ℕ} (hN : 2 ≤ N) (a b : ℝ) (j : ℕ) :
    fitA N a b 1 j = b + ((j : ℝ) - 1) / ((N : ℝ) - 1) * (a - b) := by
  have hN' : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  unfold fitA
  field_simp
  ring

private theorem fitB_one_eq {N : ℕ} (hN : 2 ≤ N) (c d : ℝ) (j : ℕ) :
    fitB N c d 1 j = d + (j : ℝ) / ((N : ℝ) - 1) * (c - d) := by
  have hN' : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  unfold fitB
  field_simp
  ring

-- For positive payoffs and `N ≥ 2`, the products `t_k` with `k ≤ N - 1` are positive.
private theorem tp_pos {N : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) {k : ℕ} (hk : k ≤ N - 1) : 0 < tp N a b c d k := by
  unfold tp
  refine prod_pos fun i hi => div_pos ?_ ?_
  · exact fitB_pos hN hc hd zero_le_one le_rfl (by rw [mem_range] at hi; omega)
  · exact fitA_pos hN ha hb zero_le_one le_rfl (by omega) (by rw [mem_range] at hi; omega)

-- Each `t_k` with `k < N` is at most `∑_{j<N} t_j`, which is positive.
private theorem tp_le_sum {N : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) {k : ℕ} (hk : k < N) : tp N a b c d k ≤ ∑ j ∈ range N, tp N a b c d j :=
  single_le_sum (f := fun j => tp N a b c d j)
    (fun j hj => (tp_pos hN ha hb hc hd (by rw [mem_range] at hj; omega)).le) (mem_range.2 hk)

private theorem sum_tp_pos {N : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) : 0 < ∑ j ∈ range N, tp N a b c d j :=
  sum_pos (fun k hk => tp_pos hN ha hb hc hd (by rw [mem_range] at hk; omega))
    ⟨0, mem_range.2 (by omega)⟩

-- Reindexing `∑_{j=1}^{M} F j = ∑_{i<M} F (i + 1)`, and the product version.
private theorem sum_Icc_one {β : Type*} [AddCommMonoid β] (F : ℕ → β) (M : ℕ) :
    ∑ j ∈ Icc 1 M, F j = ∑ i ∈ range M, F (i + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact sum_congr rfl fun i _ => by rw [add_comm]

private theorem prod_Icc_one {β : Type*} [CommMonoid β] (F : ℕ → β) (M : ℕ) :
    ∏ j ∈ Icc 1 M, F j = ∏ i ∈ range M, F (i + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  exact prod_congr rfl fun i _ => by rw [add_comm]

-- `ρ_A = (∑_{k<N} t_k)⁻¹` for `N ≥ 2` and positive payoffs.
private theorem fixation_one_eq_inv {N : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    fixation N a b c d 1 1 = (∑ k ∈ range N, tp N a b c d k)⁻¹ := by
  rw [fixation_one_eq hN ha hb hc hd zero_le_one le_rfl]
  congr 1
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [sum_range_succ', Nat.add_sub_cancel, tp_zero, add_comm, sum_Icc_one]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [prod_Icc_one]
  unfold tp
  refine prod_congr rfl fun j _ => ?_
  rw [ratio, inv_div]

-- `ρ_B = t_{N-1} ρ_A` for `N ≥ 2` and positive payoffs.
private theorem one_sub_fixation_eq {N : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    1 - fixation N a b c d 1 (N - 1) = tp N a b c d (N - 1) * fixation N a b c d 1 1 := by
  have hlast := fixation_last hN ha hb hc hd zero_le_one le_rfl
  have hsub := fixation_succ_sub (N := N) (a := a) (b := b) (c := c) (d := d) (w := 1) (N - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N), hlast] at hsub
  rw [hsub, rho_eq_prod hN ha hb hc hd zero_le_one le_rfl (by omega), prod_Icc_one]
  unfold fixation
  rw [scale_one, div_eq_mul_one_div]
  congr 1
  unfold tp
  refine prod_congr rfl fun j _ => ?_
  rw [ratio, inv_div]

/-! ### Riemann sums of the logarithms of the fitness profiles -/

-- `p + x (q - p) > 0` on `[0, 1]` for `p, q > 0`.
private theorem affine_pos {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 < p + x * (q - p) := by
  obtain ⟨hx0, hx1⟩ := hx
  rcases eq_or_lt_of_le hx0 with h | h
  · subst h
    simpa using hp
  · nlinarith [mul_pos h hq, mul_nonneg (sub_nonneg.2 hx1) hp.le]

private theorem continuousOn_log_affine {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ContinuousOn (fun x => log (p + x * (q - p))) (Set.Icc 0 1) :=
  ContinuousOn.log (by fun_prop) fun _ hx => (affine_pos hp hq hx).ne'

private theorem intervalIntegrable_log_affine {p q y : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    IntervalIntegrable (fun x => log (p + x * (q - p))) MeasureTheory.volume 0 y :=
  ((continuousOn_log_affine hp hq).mono (by
    rw [Set.uIcc_of_le hy0]
    exact Set.Icc_subset_Icc le_rfl hy1)).intervalIntegrable

private theorem log_affine_monotoneOn {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h : p ≤ q) :
    MonotoneOn (fun x => log (p + x * (q - p))) (Set.Icc 0 1) := fun x hx _ _ hxy =>
  log_le_log (affine_pos hp hq hx) (by nlinarith)

private theorem log_affine_antitoneOn {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h : q ≤ p) :
    AntitoneOn (fun x => log (p + x * (q - p))) (Set.Icc 0 1) := fun _ _ y hy hxy =>
  log_le_log (affine_pos hp hq hy) (by nlinarith)

-- For `p, q > 0`, `1 ≤ M` and `k ≤ M`, both Riemann sums of `g x = log (p + x (q - p))` on the
-- mesh `1 / M` over `[0, k / M]` lie within `|log q - log p|` of `M ∫_0^{k/M} g`.
private theorem abs_riemann_log_affine_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {M k : ℕ}
    (hM : 0 < M) (hk : k ≤ M) :
    |∑ i ∈ range k, log (p + ((i : ℝ) + 1) / M * (q - p)) -
        M * ∫ x in (0 : ℝ)..k / M, log (p + x * (q - p))| ≤ |log q - log p| ∧
      |∑ i ∈ range k, log (p + (i : ℝ) / M * (q - p)) -
        M * ∫ x in (0 : ℝ)..k / M, log (p + x * (q - p))| ≤ |log q - log p| := by
  set g : ℝ → ℝ := fun x => log (p + x * (q - p)) with hg
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hkM : (k : ℝ) / M ≤ 1 := by
    rw [div_le_one hMpos]
    exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k / M := by positivity
  have hsub : Set.Icc (0 : ℝ) (0 + k * (M : ℝ)⁻¹) ⊆ Set.Icc 0 1 := by
    rw [zero_add, ← div_eq_mul_inv]
    exact Set.Icc_subset_Icc le_rfl hkM
  have hR : ∑ i ∈ range k, log (p + ((i : ℝ) + 1) / M * (q - p)) =
      ∑ i ∈ range k, g (0 + ((i : ℝ) + 1) * (M : ℝ)⁻¹) := by
    refine sum_congr rfl fun i _ => ?_
    simp only [hg, zero_add, div_eq_mul_inv]
  have hL : ∑ i ∈ range k, log (p + (i : ℝ) / M * (q - p)) =
      ∑ i ∈ range k, g (0 + (i : ℝ) * (M : ℝ)⁻¹) := by
    refine sum_congr rfl fun i _ => ?_
    simp only [hg, zero_add, div_eq_mul_inv]
  have hI : ∫ x in (0 : ℝ)..k / M, log (p + x * (q - p)) =
      ∫ x in (0 : ℝ)..0 + k * (M : ℝ)⁻¹, g x := by
    simp only [hg, zero_add, div_eq_mul_inv]
  have htel : ∑ i ∈ range k, g (0 + ((i : ℝ) + 1) * (M : ℝ)⁻¹) -
      ∑ i ∈ range k, g (0 + (i : ℝ) * (M : ℝ)⁻¹) = g (k / M) - g 0 := by
    rw [← sum_sub_distrib]
    have := sum_range_sub (fun i : ℕ => g ((i : ℝ) * (M : ℝ)⁻¹)) k
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul] at this
    simp only [zero_add]
    rw [this, div_eq_mul_inv]
  rw [hR, hL, hI]
  set R := ∑ i ∈ range k, g (0 + ((i : ℝ) + 1) * (M : ℝ)⁻¹)
  set L := ∑ i ∈ range k, g (0 + (i : ℝ) * (M : ℝ)⁻¹)
  set J := ∫ x in (0 : ℝ)..0 + k * (M : ℝ)⁻¹, g x
  have hg0 : g 0 = log p := by simp [hg]
  have hg1 : g 1 = log q := by simp [hg]
  have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmem1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmemk : (k : ℝ) / M ∈ Set.Icc (0 : ℝ) 1 := ⟨hk0, hkM⟩
  have hscale : ∀ {X Y : ℝ}, X * (M : ℝ)⁻¹ ≤ Y → X ≤ M * Y := fun {X Y} h => by
    have := mul_le_mul_of_nonneg_left h hMpos.le
    rwa [mul_comm X, ← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul] at this
  have hscale' : ∀ {X Y : ℝ}, Y ≤ X * (M : ℝ)⁻¹ → M * Y ≤ X := fun {X Y} h => by
    have := mul_le_mul_of_nonneg_left h hMpos.le
    rwa [mul_comm X, ← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul] at this
  rcases le_total p q with hpq | hqp
  · have hmono := log_affine_monotoneOn hp hq hpq
    obtain ⟨h1, h2⟩ := sum_mul_le_integral_le_sum_mul_of_monotoneOn (inv_pos.2 hMpos)
      (hmono.mono hsub)
    have h1' := hscale h1
    have h2' := hscale' h2
    have hk1 : g (k / M) ≤ g 1 := hmono hmemk hmem1 hkM
    have hk2 : g 0 ≤ g (k / M) := hmono hmem0 hmemk hk0
    have hlog : log p ≤ log q := log_le_log hp hpq
    rw [abs_of_nonneg (sub_nonneg.2 hlog)]
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  · have hanti := log_affine_antitoneOn hp hq hqp
    obtain ⟨h1, h2⟩ := sum_mul_le_integral_le_sum_mul_of_antitoneOn (inv_pos.2 hMpos)
      (hanti.mono hsub)
    have h1' := hscale h1
    have h2' := hscale' h2
    have hk1 : g 1 ≤ g (k / M) := hanti hmemk hmem1 hkM
    have hk2 : g (k / M) ≤ g 0 := hanti hmem0 hmemk hk0
    have hlog : log q ≤ log p := log_le_log hq hqp
    rw [abs_of_nonpos (sub_nonpos.2 hlog)]
    constructor <;> rw [abs_le] <;> constructor <;> linarith

-- The log-ratio profile `ℓ x = log (d + x (c - d)) - log (b + x (a - b))` and its primitive
-- `G y = ∫_0^y ℓ`.
private noncomputable def ell (a b c d x : ℝ) : ℝ :=
  log (d + x * (c - d)) - log (b + x * (a - b))

private noncomputable def G (a b c d y : ℝ) : ℝ := ∫ x in (0 : ℝ)..y, ell a b c d x

-- For `N ≥ 2`, positive payoffs and `k ≤ N - 1`, `log t_k` is a right Riemann sum of
-- `log (d + x (c - d))` minus a left Riemann sum of `log (b + x (a - b))`, on the mesh
-- `1 / (N - 1)`.
private theorem log_tp_eq {N : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) {k : ℕ} (hk : k ≤ N - 1) :
    log (tp N a b c d k) =
      ∑ i ∈ range k, log (d + ((i : ℝ) + 1) / ((N - 1 : ℕ) : ℝ) * (c - d)) -
        ∑ i ∈ range k, log (b + (i : ℝ) / ((N - 1 : ℕ) : ℝ) * (a - b)) := by
  have hfB : ∀ i ∈ range k, 0 < fitB N c d 1 (i + 1) := fun i hi =>
    fitB_pos hN hc hd zero_le_one le_rfl (by rw [mem_range] at hi; omega)
  have hfA : ∀ i ∈ range k, 0 < fitA N a b 1 (i + 1) := fun i hi =>
    fitA_pos hN ha hb zero_le_one le_rfl (by omega) (by rw [mem_range] at hi; omega)
  unfold tp
  rw [log_prod (fun i hi => (div_pos (hfB i hi) (hfA i hi)).ne'), ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [log_div (hfB i hi).ne' (hfA i hi).ne', fitB_one_eq hN, fitA_one_eq hN,
    cast_sub_one (by omega)]
  push_cast
  ring_nf

-- **Riemann-sum bound.** `|log t_k - M G (k / M)| ≤ |log c - log d| + |log a - log b|` for
-- `M = N - 1 ≥ 1`, positive payoffs and `k ≤ M`.
private theorem abs_log_tp_sub_le {N : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) {k : ℕ} (hk : k ≤ N - 1) :
    |log (tp N a b c d k) - ((N - 1 : ℕ) : ℝ) * G a b c d (k / ((N - 1 : ℕ) : ℝ))| ≤
      |log c - log d| + |log a - log b| := by
  have hM : 0 < N - 1 := by omega
  obtain ⟨hB1, -⟩ := abs_riemann_log_affine_le hd hc hM hk
  obtain ⟨-, hA2⟩ := abs_riemann_log_affine_le hb ha hM hk
  have hMpos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hM
  have hy0 : (0 : ℝ) ≤ k / ((N - 1 : ℕ) : ℝ) := by positivity
  have hy1 : (k : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hMpos]
    exact_mod_cast hk
  have hG : G a b c d (k / ((N - 1 : ℕ) : ℝ)) =
      (∫ x in (0 : ℝ)..k / ((N - 1 : ℕ) : ℝ), log (d + x * (c - d))) -
        ∫ x in (0 : ℝ)..k / ((N - 1 : ℕ) : ℝ), log (b + x * (a - b)) :=
    intervalIntegral.integral_sub (intervalIntegrable_log_affine hd hc hy0 hy1)
      (intervalIntegrable_log_affine hb ha hy0 hy1)
  rw [log_tp_eq hN ha hb hc hd hk, hG]
  calc _ = |(∑ i ∈ range k, log (d + ((i : ℝ) + 1) / ((N - 1 : ℕ) : ℝ) * (c - d)) -
          ((N - 1 : ℕ) : ℝ) * ∫ x in (0 : ℝ)..k / ((N - 1 : ℕ) : ℝ), log (d + x * (c - d))) -
        (∑ i ∈ range k, log (b + (i : ℝ) / ((N - 1 : ℕ) : ℝ) * (a - b)) -
          ((N - 1 : ℕ) : ℝ) * ∫ x in (0 : ℝ)..k / ((N - 1 : ℕ) : ℝ), log (b + x * (a - b)))| := by
        congr 1
        ring
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hB1 hA2)

-- The two exponential bounds on `t_k` that the Riemann-sum bound gives (same hypotheses).
private theorem tp_le_exp {N : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) {k : ℕ} (hk : k ≤ N - 1) :
    tp N a b c d k ≤ exp (((N - 1 : ℕ) : ℝ) * G a b c d (k / ((N - 1 : ℕ) : ℝ)) +
      (|log c - log d| + |log a - log b|)) := by
  have h := (abs_le.1 (abs_log_tp_sub_le hN ha hb hc hd hk)).2
  rw [← exp_log (tp_pos hN ha hb hc hd hk)]
  exact exp_le_exp.2 (by linarith)

private theorem exp_le_tp {N : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) {k : ℕ} (hk : k ≤ N - 1) :
    exp (((N - 1 : ℕ) : ℝ) * G a b c d (k / ((N - 1 : ℕ) : ℝ)) -
      (|log c - log d| + |log a - log b|)) ≤ tp N a b c d k := by
  have h := (abs_le.1 (abs_log_tp_sub_le hN ha hb hc hd hk)).1
  rw [← exp_log (tp_pos hN ha hb hc hd hk)]
  exact exp_le_exp.2 (by linarith)

/-! ### The log-ratio profile and its primitive -/

private theorem continuousOn_ell (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ContinuousOn (ell a b c d) (Set.Icc 0 1) :=
  (continuousOn_log_affine hd hc).sub (continuousOn_log_affine hb ha)

private theorem intervalIntegrable_ell (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (ell a b c d) MeasureTheory.volume x y :=
  ((continuousOn_ell ha hb hc hd).mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable

private theorem G_zero : G a b c d 0 = 0 := by simp [G]

-- For positive payoffs and `x, y ∈ [0, 1]`, `G y - G x = ∫_x^y ℓ`.
private theorem G_sub_G (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    G a b c d y - G a b c d x = ∫ t in x..y, ell a b c d t := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  exact intervalIntegral.integral_interval_sub_left (intervalIntegrable_ell ha hb hc hd h0 hy)
    (intervalIntegrable_ell ha hb hc hd h0 hx)

-- For positive payoffs, `I = ∫_0^1 log ((d + x (c - d)) / (b + x (a - b))) dx` is `G 1`.
private theorem integral_log_div_eq_G (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ∫ x in (0 : ℝ)..1, log ((d + x * (c - d)) / (b + x * (a - b))) = G a b c d 1 := by
  unfold G
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le zero_le_one] at hx
  simp only [ell]
  exact log_div (affine_pos hd hc hx).ne' (affine_pos hb ha hx).ne'

private theorem ell_zero : ell a b c d 0 = log d - log b := by simp [ell]

private theorem ell_one : ell a b c d 1 = log c - log a := by simp [ell]

-- For positive payoffs, `ℓ` is monotone on `[0, 1]` when `a d ≤ b c` and antitone when
-- `b c ≤ a d`, strictly if the inequality is strict.
private theorem ell_le_ell (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a * d ≤ b * c) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hxy : x ≤ y) : ell a b c d x ≤ ell a b c d y := by
  have hBx := affine_pos hd hc hx
  have hBy := affine_pos hd hc hy
  have hAx := affine_pos hb ha hx
  have hAy := affine_pos hb ha hy
  have key : (d + x * (c - d)) * (b + y * (a - b)) ≤ (d + y * (c - d)) * (b + x * (a - b)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 h)]
  have := log_le_log (mul_pos hBx hAy) key
  rw [log_mul hBx.ne' hAy.ne', log_mul hBy.ne' hAx.ne'] at this
  simp only [ell]
  linarith

private theorem ell_lt_ell (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a * d < b * c) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hxy : x < y) : ell a b c d x < ell a b c d y := by
  have hBx := affine_pos hd hc hx
  have hBy := affine_pos hd hc hy
  have hAx := affine_pos hb ha hx
  have hAy := affine_pos hb ha hy
  have key : (d + x * (c - d)) * (b + y * (a - b)) < (d + y * (c - d)) * (b + x * (a - b)) := by
    nlinarith [mul_pos (sub_pos.2 hxy) (sub_pos.2 h)]
  have := log_lt_log (mul_pos hBx hAy) key
  rw [log_mul hBx.ne' hAy.ne', log_mul hBy.ne' hAx.ne'] at this
  simp only [ell]
  linarith

private theorem ell_le_ell_of_anti (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b * c ≤ a * d) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hxy : x ≤ y) : ell a b c d y ≤ ell a b c d x := by
  have hBx := affine_pos hd hc hx
  have hBy := affine_pos hd hc hy
  have hAx := affine_pos hb ha hx
  have hAy := affine_pos hb ha hy
  have key : (d + y * (c - d)) * (b + x * (a - b)) ≤ (d + x * (c - d)) * (b + y * (a - b)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 h)]
  have := log_le_log (mul_pos hBy hAx) key
  rw [log_mul hBx.ne' hAy.ne', log_mul hBy.ne' hAx.ne'] at this
  simp only [ell]
  linarith

private theorem ell_lt_ell_of_anti (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b * c < a * d) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hxy : x < y) : ell a b c d y < ell a b c d x := by
  have hBx := affine_pos hd hc hx
  have hBy := affine_pos hd hc hy
  have hAx := affine_pos hb ha hx
  have hAy := affine_pos hb ha hy
  have key : (d + y * (c - d)) * (b + x * (a - b)) < (d + x * (c - d)) * (b + y * (a - b)) := by
    nlinarith [mul_pos (sub_pos.2 hxy) (sub_pos.2 h)]
  have := log_lt_log (mul_pos hBy hAx) key
  rw [log_mul hBx.ne' hAy.ne', log_mul hBy.ne' hAx.ne'] at this
  simp only [ell]
  linarith

private theorem ell_monotoneOn (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a * d ≤ b * c) : MonotoneOn (ell a b c d) (Set.Icc 0 1) :=
  fun _ hx _ hy hxy => ell_le_ell ha hb hc hd h hx hy hxy

-- Chord bounds for `G` when the payoffs are positive and `ℓ` is monotone (`a d ≤ b c`).
private theorem G_le_mul_G_one (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a * d ≤ b * c) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    G a b c d y ≤ y * G a b c d 1 := by
  have := mul_integral_le_mul_integral_of_monotoneOn (ell_monotoneOn ha hb hc hd h) hy.1 hy.2
  simp only [sub_zero, one_mul] at this
  exact this

private theorem G_le_two_mul_G_half (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a * d ≤ b * c) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    G a b c d y ≤ 2 * y * G a b c d (1 / 2) := by
  have hmono : MonotoneOn (ell a b c d) (Set.Icc 0 (1 / 2)) :=
    (ell_monotoneOn ha hb hc hd h).mono (Set.Icc_subset_Icc le_rfl (by norm_num))
  have := mul_integral_le_mul_integral_of_monotoneOn hmono hy0 hy1
  simp only [sub_zero] at this
  unfold G
  nlinarith

private theorem G_le_two_mul_one_sub (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a * d ≤ b * c) (hG1 : G a b c d 1 = 0) {y : ℝ} (hy0 : 1 / 2 ≤ y) (hy1 : y ≤ 1) :
    G a b c d y ≤ 2 * (1 - y) * G a b c d (1 / 2) := by
  have hmono : MonotoneOn (ell a b c d) (Set.Icc (1 / 2) 1) :=
    (ell_monotoneOn ha hb hc hd h).mono (Set.Icc_subset_Icc (by norm_num) le_rfl)
  have := mul_integral_le_mul_integral_of_monotoneOn hmono hy0 hy1
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hy1⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [← G_sub_G ha hb hc hd hhalf hyI, ← G_sub_G ha hb hc hd hhalf h1, hG1] at this
  nlinarith

-- Bounds for `G` when the payoffs are positive and `ℓ` is antitone (`b c ≤ a d`).
private theorem G_sub_G_le_of_anti (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b * c ≤ a * d) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hxy : x ≤ y) : G a b c d y - G a b c d x ≤ (y - x) * ell a b c d x := by
  rw [G_sub_G ha hb hc hd hx hy]
  have := intervalIntegral.integral_mono_on hxy (intervalIntegrable_ell ha hb hc hd hx hy)
    intervalIntegrable_const (fun t ht => ell_le_ell_of_anti ha hb hc hd h hx
      ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩ ht.1)
  simpa [intervalIntegral.integral_const, smul_eq_mul] using this

private theorem mul_ell_le_G_of_anti (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b * c ≤ a * d) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    y * ell a b c d y ≤ G a b c d y := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have := intervalIntegral.integral_mono_on hy.1 intervalIntegrable_const
    (intervalIntegrable_ell ha hb hc hd h0 hy) (fun t ht => ell_le_ell_of_anti ha hb hc hd h
      ⟨ht.1, ht.2.trans hy.2⟩ hy ht.2)
  simpa [G, intervalIntegral.integral_const, smul_eq_mul] using this

/-! ### Limits of the fitness ratios -/

private theorem tendsto_natCast_sub_one : Tendsto (fun N : ℕ => (N : ℝ) - 1) atTop atTop := by
  simpa [sub_eq_add_neg] using
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))

private theorem tendsto_div_natCast_sub_one (r : ℝ) :
    Tendsto (fun N : ℕ => r / ((N : ℝ) - 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_sub_one

-- For `b ≠ 0` and fixed `j`, `f_B(j) / f_A(j) → d / b` as `N → ∞`.
private theorem tendsto_ratio_start (hb : b ≠ 0) (j : ℕ) :
    Tendsto (fun N : ℕ => fitB N c d 1 j / fitA N a b 1 j) atTop (𝓝 (d / b)) := by
  have hB : Tendsto (fun N : ℕ => d + (j : ℝ) / ((N : ℝ) - 1) * (c - d)) atTop (𝓝 d) := by
    simpa using tendsto_const_nhds.add ((tendsto_div_natCast_sub_one j).mul_const (c - d))
  have hA : Tendsto (fun N : ℕ => b + ((j : ℝ) - 1) / ((N : ℝ) - 1) * (a - b)) atTop
      (𝓝 b) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_div_natCast_sub_one ((j : ℝ) - 1)).mul_const (a - b))
  refine (hB.div hA hb).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  simp only [Pi.div_apply]
  rw [fitB_one_eq hN, fitA_one_eq hN]

-- For `b ≠ 0` and fixed `k`, `t_k → (d / b) ^ k` as `N → ∞`.
private theorem tendsto_tp (hb : b ≠ 0) (k : ℕ) :
    Tendsto (fun N => tp N a b c d k) atTop (𝓝 ((d / b) ^ k)) := by
  have := tendsto_finsetProd (range k)
    (fun i _ => tendsto_ratio_start (a := a) (c := c) (d := d) hb (i + 1))
  simp only [prod_const, card_range] at this
  exact this

-- For `c ≠ 0` and fixed `i`, `f_A(N-1-i) / f_B(N-1-i) → a / c` as `N → ∞`.
private theorem tendsto_ratio_end (hc : c ≠ 0) (i : ℕ) :
    Tendsto (fun N : ℕ => fitA N a b 1 (N - 1 - i) / fitB N c d 1 (N - 1 - i)) atTop
      (𝓝 (a / c)) := by
  have hB : Tendsto (fun N : ℕ => d + (1 - (i : ℝ) / ((N : ℝ) - 1)) * (c - d)) atTop
      (𝓝 c) := by
    have := tendsto_const_nhds (x := d).add
      ((tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_div_natCast_sub_one i)).mul_const (c - d))
    rwa [sub_zero, one_mul, add_sub_cancel] at this
  have hA : Tendsto (fun N : ℕ => b + (1 - ((i : ℝ) + 1) / ((N : ℝ) - 1)) * (a - b)) atTop
      (𝓝 a) := by
    have := tendsto_const_nhds (x := b).add
      ((tendsto_const_nhds (x := (1 : ℝ)).sub
        (tendsto_div_natCast_sub_one ((i : ℝ) + 1))).mul_const (a - b))
    rwa [sub_zero, one_mul, add_sub_cancel] at this
  refine (hA.div hB hc).congr' ?_
  filter_upwards [eventually_ge_atTop (i + 2)] with N hN
  have hN2 : 2 ≤ N := by omega
  have hNr : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hcast : ((N - 1 - i : ℕ) : ℝ) = (N : ℝ) - 1 - i := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have e1 : ((N : ℝ) - 1 - i - 1) / ((N : ℝ) - 1) = 1 - ((i : ℝ) + 1) / ((N : ℝ) - 1) := by
    field_simp
    ring
  have e2 : ((N : ℝ) - 1 - i) / ((N : ℝ) - 1) = 1 - (i : ℝ) / ((N : ℝ) - 1) := by
    field_simp
  simp only [Pi.div_apply]
  rw [fitA_one_eq hN2, fitB_one_eq hN2, hcast, e1, e2]

-- The products `u_l = ∏_{i<l} f_A(N-1-i) / f_B(N-1-i)`; for `c ≠ 0`, `u_l → (a / c) ^ l`, and
-- for `N ≥ 2`, positive payoffs and `l ≤ N - 1`, `t_{N-1-l} = t_{N-1} u_l`.
private noncomputable def tailProd (N : ℕ) (a b c d : ℝ) (l : ℕ) : ℝ :=
  ∏ i ∈ range l, fitA N a b 1 (N - 1 - i) / fitB N c d 1 (N - 1 - i)

private theorem tendsto_tailProd (hc : c ≠ 0) (l : ℕ) :
    Tendsto (fun N => tailProd N a b c d l) atTop (𝓝 ((a / c) ^ l)) := by
  have := tendsto_finsetProd (range l)
    (fun i _ => tendsto_ratio_end (a := a) (b := b) (d := d) hc i)
  simp only [prod_const, card_range] at this
  exact this

private theorem tp_sub_eq {N : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) {l : ℕ} (hl : l ≤ N - 1) :
    tp N a b c d (N - 1 - l) = tp N a b c d (N - 1) * tailProd N a b c d l := by
  induction l with
  | zero => simp [tailProd]
  | succ l ih =>
    have hfB : 0 < fitB N c d 1 (N - 1 - l) := fitB_pos hN hc hd zero_le_one le_rfl (by omega)
    have hfA : 0 < fitA N a b 1 (N - 1 - l) :=
      fitA_pos hN ha hb zero_le_one le_rfl (by omega) (by omega)
    have hstep := tp_succ N a b c d (N - 1 - (l + 1))
    rw [show N - 1 - (l + 1) + 1 = N - 1 - l by omega, ih (by omega)] at hstep
    rw [tailProd, prod_range_succ, ← tailProd]
    field_simp at hstep ⊢
    linear_combination -hstep

/-! ### Dominated convergence of truncated sums -/

-- If `F N k → g k` for every `k`, `|F N k| ≤ C r^k` for all large `N` and all `k < n N` with
-- `0 ≤ r < 1`, and `n N → ∞`, then `∑_{k < n N} F N k → ∑' k, g k`.
private theorem tendsto_sum_range_of_le_geometric {F : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {n : ℕ → ℕ}
    {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1) (hn : Tendsto n atTop atTop)
    (hF : ∀ k, Tendsto (fun N => F N k) atTop (𝓝 (g k)))
    (hb : ∀ᶠ N in atTop, ∀ k < n N, |F N k| ≤ C * r ^ k) :
    Tendsto (fun N => ∑ k ∈ range (n N), F N k) atTop (𝓝 (∑' k, g k)) := by
  have hsum : Summable fun k : ℕ => C * r ^ k :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have key := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun N k => if k < n N then F N k else 0) (g := g) hsum (fun k => by
      refine (hF k).congr' ?_
      filter_upwards [hn.eventually_gt_atTop k] with N hN
      simp [hN]) (by
      filter_upwards [hb] with N hN k
      split_ifs with hk
      · rw [Real.norm_eq_abs]
        exact hN k hk
      · simp only [norm_zero]
        positivity)
  refine key.congr fun N => ?_
  rw [tsum_eq_sum (s := range (n N)) (fun k hk => by
    rw [mem_range] at hk
    simp [hk])]
  exact sum_congr rfl fun k hk => by simp [mem_range.1 hk]

/-! ### The large-population limit of `ρ_A` -/

-- The constant of the Riemann-sum bound.
private noncomputable def C₀ (a b c d : ℝ) : ℝ := |log c - log d| + |log a - log b|

private theorem C₀_nonneg : 0 ≤ C₀ a b c d := by unfold C₀; positivity

private theorem natCast_sub_one_pos {N : ℕ} (hN : 2 ≤ N) : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
  exact_mod_cast (show 0 < N - 1 by omega)

private theorem div_mem_Icc {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N - 1) :
    (k : ℝ) / ((N - 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by positivity, by rw [div_le_one (natCast_sub_one_pos hN)]; exact_mod_cast hk⟩

-- `M G (k / M) ≤ -δ k` from `G y ≤ -δ y`.
private theorem mul_G_le {N k : ℕ} (hN : 2 ≤ N) {δ : ℝ}
    (hG : G a b c d (k / ((N - 1 : ℕ) : ℝ)) ≤ -δ * (k / ((N - 1 : ℕ) : ℝ))) :
    ((N - 1 : ℕ) : ℝ) * G a b c d (k / ((N - 1 : ℕ) : ℝ)) ≤ -δ * k := by
  have hM := natCast_sub_one_pos hN
  calc _ ≤ ((N - 1 : ℕ) : ℝ) * (-δ * (k / ((N - 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hG hM.le
    _ = -δ * k := by field_simp

-- For positive payoffs and `b ≤ d`, `∑_{k<N} t_k → ∞`.
private theorem tendsto_sum_tp_atTop_of_le (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hbd : b ≤ d) : Tendsto (fun N => ∑ k ∈ range N, tp N a b c d k) atTop atTop := by
  rw [tendsto_atTop]
  intro B
  obtain ⟨K, hK⟩ := exists_nat_gt B
  have hlim : Tendsto (fun N => ∑ k ∈ range (K + 1), tp N a b c d k) atTop
      (𝓝 (∑ k ∈ range (K + 1), (d / b) ^ k)) :=
    tendsto_finsetSum _ fun k _ => tendsto_tp hb.ne' k
  have hge : (K : ℝ) + 1 ≤ ∑ k ∈ range (K + 1), (d / b) ^ k := by
    have h1 : 1 ≤ d / b := by rw [le_div_iff₀ hb]; linarith
    calc (K : ℝ) + 1 = ∑ _k ∈ range (K + 1), (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun k _ => one_le_pow₀ h1
  filter_upwards [hlim.eventually (lt_mem_nhds (show B < ∑ k ∈ range (K + 1), (d / b) ^ k by
    linarith)), eventually_ge_atTop (K + 2)] with N hN hNK
  refine hN.le.trans ?_
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun k hk _ =>
    (tp_pos (by omega) ha hb hc hd (by rw [mem_range] at hk; omega)).le

-- For `N ≥ 2` and positive payoffs, `exp (M G 1 - C₀) ≤ t_{N-1} ≤ exp (M G 1 + C₀)`.
private theorem exp_le_tp_last {N : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) :
    exp (((N - 1 : ℕ) : ℝ) * G a b c d 1 - C₀ a b c d) ≤ tp N a b c d (N - 1) := by
  have := exp_le_tp hN ha hb hc hd (le_refl (N - 1))
  rwa [div_self (natCast_sub_one_pos hN).ne'] at this

private theorem tp_last_le_exp {N : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) :
    tp N a b c d (N - 1) ≤ exp (((N - 1 : ℕ) : ℝ) * G a b c d 1 + C₀ a b c d) := by
  have := tp_le_exp hN ha hb hc hd (le_refl (N - 1))
  rwa [div_self (natCast_sub_one_pos hN).ne'] at this

private theorem tendsto_natCast_sub_one' : Tendsto (fun N : ℕ => ((N - 1 : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)

-- For positive payoffs and `G 1 > 0`, `t_{N-1} → ∞`.
private theorem tendsto_tp_last_atTop (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hI : 0 < G a b c d 1) : Tendsto (fun N => tp N a b c d (N - 1)) atTop atTop := by
  have hlin : Tendsto (fun N : ℕ => ((N - 1 : ℕ) : ℝ) * G a b c d 1 - C₀ a b c d) atTop
      atTop := by
    simpa [sub_eq_add_neg] using (tendsto_natCast_sub_one'.atTop_mul_const hI).atTop_add
      (tendsto_const_nhds (x := -C₀ a b c d))
  refine tendsto_atTop_mono' atTop ?_ (tendsto_exp_atTop.comp hlin)
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact exp_le_tp_last hN ha hb hc hd

-- For positive payoffs and `G 1 < 0`, `t_{N-1} → 0`.
private theorem tendsto_tp_last_zero (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hI : G a b c d 1 < 0) : Tendsto (fun N => tp N a b c d (N - 1)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun N : ℕ => ((N - 1 : ℕ) : ℝ) * G a b c d 1 + C₀ a b c d) atTop
      atBot := by
    exact (tendsto_natCast_sub_one'.atTop_mul_const_of_neg hI).atBot_add tendsto_const_nhds
  refine squeeze_zero' ?_ ?_ (tendsto_exp_atBot.comp hlin)
  · filter_upwards [eventually_ge_atTop 2] with N hN
    exact (tp_pos hN ha hb hc hd le_rfl).le
  · filter_upwards [eventually_ge_atTop 2] with N hN
    exact tp_last_le_exp hN ha hb hc hd

-- For positive payoffs, `d < b` and `G 1 < 0`, `∑_{k<N} t_k → b / (b - d)`.
private theorem tendsto_sum_tp_of_neg (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hbd : d < b) (hI : G a b c d 1 < 0) :
    Tendsto (fun N => ∑ k ∈ range N, tp N a b c d k) atTop (𝓝 (b / (b - d))) := by
  obtain ⟨δ, hδ, hGδ⟩ : ∃ δ > 0, ∀ y ∈ Set.Icc (0 : ℝ) 1, G a b c d y ≤ -δ * y := by
    rcases le_total (a * d) (b * c) with h | h
    · refine ⟨-G a b c d 1, by linarith, fun y hy => ?_⟩
      have := G_le_mul_G_one ha hb hc hd h hy
      linarith
    · refine ⟨log b - log d, by linarith [log_lt_log hd hbd], fun y hy => ?_⟩
      have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have := G_sub_G_le_of_anti ha hb hc hd h h0 hy hy.1
      rw [G_zero, sub_zero, sub_zero, ell_zero] at this
      linarith
  have hdb : d / b < 1 := (div_lt_one hb).2 hbd
  have hg : ∑' k, (d / b) ^ k = b / (b - d) := by
    rw [tsum_geometric_of_lt_one (by positivity) hdb]
    have : b - d ≠ 0 := by linarith
    field_simp
  rw [← hg]
  refine tendsto_sum_range_of_le_geometric (C := exp (C₀ a b c d)) (r := exp (-δ))
    (exp_pos _).le (exp_pos _).le (exp_lt_one_iff.2 (by linarith)) tendsto_id
    (fun k => tendsto_tp hb.ne' k) ?_
  filter_upwards [eventually_ge_atTop 2] with N hN k hk
  have hk' : k ≤ N - 1 := by omega
  rw [abs_of_pos (tp_pos hN ha hb hc hd hk')]
  refine (tp_le_exp hN ha hb hc hd hk').trans ?_
  rw [← exp_nat_mul, ← exp_add]
  apply exp_le_exp.2
  have := mul_G_le hN (hGδ _ (div_mem_Icc hN hk'))
  rw [C₀] at *
  nlinarith

-- For positive payoffs, `a d < b c` and `G 1 = 0`, `G (1/2) < 0`.
private theorem G_half_neg (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a * d < b * c) (hG1 : G a b c d 1 = 0) : G a b c d (1 / 2) < 0 := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsplit := G_sub_G ha hb hc hd hhalf h1
  have hshift : ∫ t in (1 / 2 : ℝ)..1, ell a b c d t =
      ∫ t in (0 : ℝ)..1 / 2, ell a b c d (t + 1 / 2) := by
    rw [intervalIntegral.integral_comp_add_right]
    norm_num
  have hlt : ∫ t in (0 : ℝ)..1 / 2, ell a b c d t <
      ∫ t in (0 : ℝ)..1 / 2, ell a b c d (t + 1 / 2) := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
    · exact (continuousOn_ell ha hb hc hd).mono (Set.Icc_subset_Icc le_rfl (by norm_num))
    · exact (continuousOn_ell ha hb hc hd).comp (continuous_id.add continuous_const).continuousOn
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · intro t ht
      exact (ell_lt_ell ha hb hc hd h ⟨by linarith [ht.1], by linarith [ht.2]⟩
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith)).le
    · exact ⟨0, ⟨le_rfl, by norm_num⟩, ell_lt_ell ha hb hc hd h ⟨le_rfl, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ (by norm_num)⟩
  have hG : G a b c d (1 / 2) = ∫ t in (0 : ℝ)..1 / 2, ell a b c d t := rfl
  rw [hshift, hG1] at hsplit
  linarith

private theorem contDiffOn_log_affine {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ContDiffOn ℝ 2 (fun x => log (p + x * (q - p))) (Set.Icc 0 1) :=
  ((contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn).log
    fun _ hx => (affine_pos hp hq hx).ne'

-- **Endpoint correction.** For positive payoffs,
-- `log t_{N-1} - M G 1 → (log c - log d + log a - log b) / 2`.
private theorem tendsto_log_tp_last (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Tendsto (fun N : ℕ => log (tp N a b c d (N - 1)) - ((N - 1 : ℕ) : ℝ) * G a b c d 1) atTop
      (𝓝 ((log c - log d + (log a - log b)) / 2)) := by
  have hB := (tendsto_sum_sub_mul_integral_of_contDiffOn (contDiffOn_log_affine hd hc)).comp
    (tendsto_sub_atTop_nat 1)
  have hA := (tendsto_sum_sub_mul_integral_of_contDiffOn (contDiffOn_log_affine hb ha)).comp
    (tendsto_sub_atTop_nat 1)
  have hlim := (hB.sub hA).add_const (log a - log b)
  have hval : (log (d + 1 * (c - d)) - log (d + 0 * (c - d))) / 2 -
      (log (b + 1 * (a - b)) - log (b + 0 * (a - b))) / 2 + (log a - log b) =
      (log c - log d + (log a - log b)) / 2 := by
    simp only [one_mul, zero_mul, add_zero, add_sub_cancel]
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  simp only [Function.comp]
  rw [log_tp_eq hN ha hb hc hd le_rfl]
  have hG1 : G a b c d 1 = (∫ x in (0 : ℝ)..1, log (d + x * (c - d))) -
      ∫ x in (0 : ℝ)..1, log (b + x * (a - b)) :=
    intervalIntegral.integral_sub (intervalIntegrable_log_affine hd hc zero_le_one le_rfl)
      (intervalIntegrable_log_affine hb ha zero_le_one le_rfl)
  have hM := natCast_sub_one_pos hN
  have htel : ∑ i ∈ range (N - 1), log (b + ((i : ℝ) + 1) / ((N - 1 : ℕ) : ℝ) * (a - b)) -
      ∑ i ∈ range (N - 1), log (b + (i : ℝ) / ((N - 1 : ℕ) : ℝ) * (a - b)) = log a - log b := by
    rw [← sum_sub_distrib]
    have := sum_range_sub (fun i : ℕ => log (b + (i : ℝ) / ((N - 1 : ℕ) : ℝ) * (a - b))) (N - 1)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, zero_mul, add_zero] at this
    rw [this, div_self hM.ne', one_mul, add_sub_cancel]
  rw [hG1]
  linear_combination -htel

-- For positive payoffs and `G 1 = 0`, `t_{N-1} → √(a c / (b d))`.
private theorem tendsto_tp_last_of_eq_zero (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hG1 : G a b c d 1 = 0) :
    Tendsto (fun N => tp N a b c d (N - 1)) atTop (𝓝 (√(a * c / (b * d)))) := by
  have h := tendsto_log_tp_last ha hb hc hd
  simp only [hG1, mul_zero, sub_zero] at h
  have hexp := (continuous_exp.tendsto _).comp h
  have hval : exp ((log c - log d + (log a - log b)) / 2) = √(a * c / (b * d)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity),
      log_div (by positivity) (by positivity), log_mul ha.ne' hc.ne', log_mul hb.ne' hd.ne']
    congr 1
    ring
  rw [hval] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  simp only [Function.comp]
  exact exp_log (tp_pos hN ha hb hc hd le_rfl)

-- For `N ≥ 2` and positive payoffs: splitting `∑_{k<N} t_k` at `N / 2` and reflecting the upper
-- half.
private theorem sum_tp_split {N : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) :
    ∑ k ∈ range N, tp N a b c d k = ∑ k ∈ range (N / 2), tp N a b c d k +
      tp N a b c d (N - 1) * ∑ l ∈ range (N - N / 2), tailProd N a b c d l := by
  rw [← sum_range_add_sum_Ico _ (Nat.div_le_self N 2), sum_Ico_eq_sum_range, mul_sum]
  congr 1
  rw [← sum_range_reflect]
  refine sum_congr rfl fun l hl => ?_
  rw [mem_range] at hl
  rw [show N / 2 + (N - N / 2 - 1 - l) = N - 1 - l by omega]
  exact tp_sub_eq hN ha hb hc hd (by omega)

-- Geometric domination of the two halves, for `N ≥ 2`, positive payoffs and monotone `ℓ`
-- (`a d ≤ b c`), the second one when moreover `G 1 = 0`.
private theorem tp_le_geom_half {N : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (h : a * d ≤ b * c) {k : ℕ} (hk : k < N / 2) :
    tp N a b c d k ≤ exp (C₀ a b c d) * exp (2 * G a b c d (1 / 2)) ^ k := by
  have hk' : k ≤ N - 1 := by omega
  have hM := natCast_sub_one_pos hN
  have hy := div_mem_Icc hN hk'
  have hy2 : (k : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hM]
    have : (2 * k : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 * k ≤ N - 1 by omega)
    linarith
  have hG := G_le_two_mul_G_half ha hb hc hd h hy.1 hy2
  refine (tp_le_exp hN ha hb hc hd hk').trans ?_
  rw [← exp_nat_mul, ← exp_add]
  apply exp_le_exp.2
  have : ((N - 1 : ℕ) : ℝ) * G a b c d (k / ((N - 1 : ℕ) : ℝ)) ≤ k * (2 * G a b c d (1 / 2)) := by
    calc _ ≤ ((N - 1 : ℕ) : ℝ) * (2 * (k / ((N - 1 : ℕ) : ℝ)) * G a b c d (1 / 2)) :=
          mul_le_mul_of_nonneg_left hG hM.le
      _ = k * (2 * G a b c d (1 / 2)) := by field_simp
  rw [C₀] at *
  linarith

private theorem tailProd_le_geom {N : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (h : a * d ≤ b * c) (hG1 : G a b c d 1 = 0) {l : ℕ} (hl : l < N - N / 2) :
    tailProd N a b c d l ≤ exp (2 * C₀ a b c d) * exp (2 * G a b c d (1 / 2)) ^ l := by
  have hl' : l ≤ N - 1 := by omega
  have hk' : N - 1 - l ≤ N - 1 := by omega
  have hM := natCast_sub_one_pos hN
  have hlast := tp_pos hN ha hb hc hd (le_refl (N - 1))
  have hrel := tp_sub_eq hN ha hb hc hd hl'
  have hup : tailProd N a b c d l = tp N a b c d (N - 1 - l) / tp N a b c d (N - 1) := by
    rw [hrel]
    field_simp
  have hcast : ((N - 1 - l : ℕ) : ℝ) = ((N - 1 : ℕ) : ℝ) - l := by
    rw [Nat.cast_sub (by omega)]
  have hy := div_mem_Icc hN hk'
  have hy2 : 1 / 2 ≤ ((N - 1 - l : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hM, hcast]
    have : (2 * l : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * l ≤ N - 1 by omega)
    linarith
  have hG := G_le_two_mul_one_sub ha hb hc hd h hG1 hy2 hy.2
  have hnum := tp_le_exp hN ha hb hc hd hk'
  have hden := exp_le_tp_last hN ha hb hc hd
  rw [hG1, mul_zero, zero_sub] at hden
  rw [hup, div_le_iff₀ hlast]
  refine hnum.trans ?_
  calc exp (((N - 1 : ℕ) : ℝ) * G a b c d (((N - 1 - l : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)) +
        C₀ a b c d)
      ≤ exp (2 * C₀ a b c d) * exp (2 * G a b c d (1 / 2)) ^ l * exp (-C₀ a b c d) := by
        rw [← exp_nat_mul, ← exp_add, ← exp_add]
        apply exp_le_exp.2
        have : ((N - 1 : ℕ) : ℝ) * G a b c d (((N - 1 - l : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)) ≤
            l * (2 * G a b c d (1 / 2)) := by
          calc _ ≤ ((N - 1 : ℕ) : ℝ) * (2 * (1 - ((N - 1 - l : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)) *
                G a b c d (1 / 2)) := mul_le_mul_of_nonneg_left hG hM.le
            _ = l * (2 * G a b c d (1 / 2)) := by
                rw [hcast]
                field_simp
                ring
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

-- For positive payoffs, `d < b`, `a < c` and `G 1 = 0`,
-- `∑_{k<N} t_k → b / (b - d) + √(a c / (b d)) c / (c - a)`.
private theorem tendsto_sum_tp_of_eq_zero (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hbd : d < b) (hac : a < c) (hG1 : G a b c d 1 = 0) :
    Tendsto (fun N => ∑ k ∈ range N, tp N a b c d k) atTop
      (𝓝 (b / (b - d) + √(a * c / (b * d)) * (c / (c - a)))) := by
  have h : a * d < b * c := by nlinarith
  have hG2 := G_half_neg ha hb hc hd h hG1
  have hr1 : exp (2 * G a b c d (1 / 2)) < 1 := exp_lt_one_iff.2 (by linarith)
  have hdb : d / b < 1 := (div_lt_one hb).2 hbd
  have hac' : a / c < 1 := (div_lt_one hc).2 hac
  have hg1 : ∑' k, (d / b) ^ k = b / (b - d) := by
    rw [tsum_geometric_of_lt_one (by positivity) hdb]
    have : b - d ≠ 0 := by linarith
    field_simp
  have hg2 : ∑' l, (a / c) ^ l = c / (c - a) := by
    rw [tsum_geometric_of_lt_one (by positivity) hac']
    have : c - a ≠ 0 := by linarith
    field_simp
  have hfirst : Tendsto (fun N => ∑ k ∈ range (N / 2), tp N a b c d k) atTop
      (𝓝 (b / (b - d))) := by
    rw [← hg1]
    refine tendsto_sum_range_of_le_geometric (C := exp (C₀ a b c d))
      (r := exp (2 * G a b c d (1 / 2))) (exp_pos _).le (exp_pos _).le hr1
      (Nat.tendsto_div_const_atTop two_ne_zero) (fun k => tendsto_tp hb.ne' k) ?_
    filter_upwards [eventually_ge_atTop 2] with N hN k hk
    rw [abs_of_pos (tp_pos hN ha hb hc hd (by omega))]
    exact tp_le_geom_half hN ha hb hc hd h.le hk
  have hsecond : Tendsto (fun N => ∑ l ∈ range (N - N / 2), tailProd N a b c d l) atTop
      (𝓝 (c / (c - a))) := by
    rw [← hg2]
    have hn : Tendsto (fun N : ℕ => N - N / 2) atTop atTop :=
      tendsto_atTop_mono (fun N => by omega) (Nat.tendsto_div_const_atTop two_ne_zero)
    refine tendsto_sum_range_of_le_geometric (C := exp (2 * C₀ a b c d))
      (r := exp (2 * G a b c d (1 / 2))) (exp_pos _).le (exp_pos _).le hr1 hn
      (fun l => tendsto_tailProd hc.ne' l) ?_
    filter_upwards [eventually_ge_atTop 2] with N hN l hl
    have hpos : 0 < tailProd N a b c d l := by
      unfold tailProd
      refine prod_pos fun i hi => div_pos ?_ ?_
      · exact fitA_pos hN ha hb zero_le_one le_rfl (by rw [mem_range] at hi; omega) (by omega)
      · exact fitB_pos hN hc hd zero_le_one le_rfl (by omega)
    rw [abs_of_pos hpos]
    exact tailProd_le_geom hN ha hb hc hd h.le hG1 hl
  have hlast := tendsto_tp_last_of_eq_zero ha hb hc hd hG1
  refine (hfirst.add (hlast.mul hsecond)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [sum_tp_split hN ha hb hc hd]

-- For positive payoffs, `d < b` and `c ≤ a`, `G 1 < 0`.
private theorem G_one_neg_of_le (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hbd : d < b) (hca : c ≤ a) : G a b c d 1 < 0 := by
  have hneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < -ell a b c d x := by
    intro x hx
    have hxI : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
    have hlt : d + x * (c - d) < b + x * (a - b) := by
      nlinarith [mul_pos (sub_pos.2 hbd) (sub_pos.2 hx.2), mul_nonneg hx.1.le (sub_nonneg.2 hca)]
    have := log_lt_log (affine_pos hd hc hxI) hlt
    simp only [ell]
    linarith
  have := intervalIntegral.intervalIntegral_pos_of_pos_on
    ((intervalIntegrable_ell ha hb hc hd ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).neg)
    hneg zero_lt_one
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at this
  unfold G
  linarith

-- For positive payoffs, `ρ_A → L⁻¹` when `∑_{k<N} t_k → L ≠ 0`, and `ρ_A → 0` when
-- `∑_{k<N} t_k → ∞`.
private theorem tendsto_fixation_of_sum {L : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hL : L ≠ 0)
    (h : Tendsto (fun N => ∑ k ∈ range N, tp N a b c d k) atTop (𝓝 L)) :
    Tendsto (fun N => fixation N a b c d 1 1) atTop (𝓝 L⁻¹) := by
  refine (h.inv₀ hL).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [fixation_one_eq_inv hN ha hb hc hd]

private theorem tendsto_fixation_of_sum_atTop (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (h : Tendsto (fun N => ∑ k ∈ range N, tp N a b c d k) atTop atTop) :
    Tendsto (fun N => fixation N a b c d 1 1) atTop (𝓝 0) := by
  refine h.inv_tendsto_atTop.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [Pi.inv_apply, fixation_one_eq_inv hN ha hb hc hd]

-- **Large-population limit of `ρ_A`** (Theorem 4 of Sample and Allen) for positive payoffs, with
-- `G 1` in place of `I`.
private theorem largePopulation_G (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ((b ≤ d ∨ (d < b ∧ a < c ∧ 0 < G a b c d 1)) →
      Tendsto (fun N => fixation N a b c d 1 1) atTop (𝓝 0)) ∧
    (d < b → a < c → G a b c d 1 = 0 →
      Tendsto (fun N => fixation N a b c d 1 1) atTop
        (𝓝 ((b - d) * (c - a) / (b * (c - a) + c * (b - d) * √(a * c / (b * d)))))) ∧
    (d < b → (c ≤ a ∨ G a b c d 1 < 0) →
      Tendsto (fun N => fixation N a b c d 1 1) atTop (𝓝 ((b - d) / b))) := by
  refine ⟨fun h => ?_, fun hbd hac hG1 => ?_, fun hbd h => ?_⟩
  · rcases h with hbd | ⟨-, -, hI⟩
    · exact tendsto_fixation_of_sum_atTop ha hb hc hd (tendsto_sum_tp_atTop_of_le ha hb hc hd hbd)
    · refine tendsto_fixation_of_sum_atTop ha hb hc hd (tendsto_atTop_mono' atTop ?_
        (tendsto_tp_last_atTop ha hb hc hd hI))
      filter_upwards [eventually_ge_atTop 2] with N hN
      exact tp_le_sum hN ha hb hc hd (by omega)
  · have hlim := tendsto_sum_tp_of_eq_zero ha hb hc hd hbd hac hG1
    have hpos : 0 < b / (b - d) + √(a * c / (b * d)) * (c / (c - a)) := by
      have h1 : 0 < b - d := by linarith
      have h2 : 0 < c - a := by linarith
      positivity
    have := tendsto_fixation_of_sum ha hb hc hd hpos.ne' hlim
    convert this using 2
    have h1 : b - d ≠ 0 := by linarith
    have h2 : c - a ≠ 0 := by linarith
    field_simp
  · have hI : G a b c d 1 < 0 := h.elim (G_one_neg_of_le ha hb hc hd hbd) id
    have hlim := tendsto_sum_tp_of_neg ha hb hc hd hbd hI
    have := tendsto_fixation_of_sum ha hb hc hd (by
      have : 0 < b - d := by linarith
      positivity) hlim
    rwa [inv_div] at this

/-! ### Comparison with `1 / N` and between `ρ_A` and `ρ_B` for large `N` -/

-- For `α > 0`, exponential growth beats linear growth.
private theorem eventually_lt_exp {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) < exp (α * ((N : ℝ) - 1) - β) := by
  have h := (tendsto_exp_mul_div_rpow_atTop 1 α hα).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_gt_atTop (exp (α + β)), eventually_gt_atTop 0] with N hN hN0
  simp only [Function.comp, rpow_one] at hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  rw [lt_div_iff₀ hNpos] at hN
  have he : exp (α * ((N : ℝ) - 1) - β) = exp (α * N) * exp (-(α + β)) := by
    rw [← exp_add]
    ring_nf
  rw [he]
  calc (N : ℝ) = exp (α + β) * N * exp (-(α + β)) := by
        rw [mul_comm (exp _) _, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    _ < exp (α * N) * exp (-(α + β)) := mul_lt_mul_of_pos_right hN (exp_pos _)

-- For `N ≥ 2` and positive payoffs, `ρ_A < 1 / N` if `∑_{k<N} t_k > N`, and `1 / N < ρ_A` if
-- `∑_{k<N} t_k < N`.
private theorem fixation_lt_inv_of_lt {N : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (h : (N : ℝ) < ∑ k ∈ range N, tp N a b c d k) :
    fixation N a b c d 1 1 < 1 / (N : ℝ) := by
  rw [fixation_one_eq_inv hN ha hb hc hd, one_div]
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact inv_strictAnti₀ (by linarith) h

private theorem inv_lt_fixation_of_lt {N : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (h : ∑ k ∈ range N, tp N a b c d k < N) :
    1 / (N : ℝ) < fixation N a b c d 1 1 := by
  rw [fixation_one_eq_inv hN ha hb hc hd, one_div]
  exact inv_strictAnti₀ (sum_tp_pos hN ha hb hc hd) h

-- For positive payoffs and `G 1 > 0`, `∑_{k<N} t_k > N` eventually.
private theorem eventually_lt_sum_of_G_one_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hI : 0 < G a b c d 1) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) < ∑ k ∈ range N, tp N a b c d k := by
  filter_upwards [eventually_lt_exp hI (C₀ a b c d), eventually_ge_atTop 2] with N hN hN2
  refine hN.trans_le ?_
  have := exp_le_tp_last hN2 ha hb hc hd
  rw [cast_sub_one (by omega), mul_comm] at this
  exact this.trans (tp_le_sum hN2 ha hb hc hd (by omega))

-- For positive payoffs and `b < d`, `∑_{k<N} t_k > N` eventually.
private theorem eventually_lt_sum_of_lt (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hbd : b < d) : ∀ᶠ N : ℕ in atTop, (N : ℝ) < ∑ k ∈ range N, tp N a b c d k := by
  have hell0 : 0 < ell a b c d 0 := by rw [ell_zero]; linarith [log_lt_log hb hbd]
  rcases le_or_gt (a * d) (b * c) with h | h
  · -- `ℓ ≥ ℓ 0 > 0`, so `G 1 > 0`
    refine eventually_lt_sum_of_G_one_pos ha hb hc hd ?_
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (intervalIntegrable_ell ha hb hc hd h0 ⟨zero_le_one, le_rfl⟩)
      (fun t ht => ell_le_ell ha hb hc hd h h0 ht ht.1)
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at this
    unfold G
    linarith
  · -- `ℓ` is antitone: use the point `y₀` where `ℓ y₀ > 0`
    set K := |a - b - c + d| + 1 with hK
    have hKpos : 0 < K := by positivity
    set y₀ := min 1 ((d - b) / (2 * K)) with hy₀
    have hy₀pos : 0 < y₀ := lt_min one_pos (div_pos (by linarith) (by positivity))
    have hy₀1 : y₀ ≤ 1 := min_le_left _ _
    have hy₀I : y₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hy₀pos.le, hy₀1⟩
    have hell : 0 < ell a b c d y₀ := by
      have hle : y₀ * (a - b - c + d) ≤ y₀ * K := by
        apply mul_le_mul_of_nonneg_left _ hy₀pos.le
        linarith [le_abs_self (a - b - c + d)]
      have hyK : y₀ * K ≤ (d - b) / 2 := by
        have := min_le_right 1 ((d - b) / (2 * K))
        calc y₀ * K ≤ (d - b) / (2 * K) * K := mul_le_mul_of_nonneg_right this hKpos.le
          _ = (d - b) / 2 := by field_simp
      have hlt : b + y₀ * (a - b) < d + y₀ * (c - d) := by nlinarith
      have := log_lt_log (affine_pos hb ha hy₀I) hlt
      simp only [ell]
      linarith
    set α := y₀ * ell a b c d y₀ with hα
    have hαpos : 0 < α := mul_pos hy₀pos hell
    filter_upwards [eventually_lt_exp hαpos (ell a b c d y₀ + C₀ a b c d),
      eventually_ge_atTop 2] with N hN hN2
    refine hN.trans_le ?_
    set M : ℝ := ((N - 1 : ℕ) : ℝ) with hM
    have hMpos : 0 < M := natCast_sub_one_pos hN2
    set k := ⌊y₀ * M⌋₊ with hk
    have hkle : (k : ℝ) ≤ y₀ * M := Nat.floor_le (by positivity)
    have hkgt : y₀ * M - 1 < k := by
      have := Nat.lt_floor_add_one (y₀ * M)
      linarith
    have hkN : k ≤ N - 1 := by
      have : (k : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by nlinarith
      exact_mod_cast this
    have hyk : (k : ℝ) / M ≤ y₀ := by rw [div_le_iff₀ hMpos]; linarith
    have hykI := div_mem_Icc hN2 hkN
    have hG : (k : ℝ) / M * ell a b c d y₀ ≤ G a b c d (k / M) := by
      have h1 := mul_ell_le_G_of_anti ha hb hc hd h.le hykI
      have h2 : ell a b c d y₀ ≤ ell a b c d (k / M) :=
        ell_le_ell_of_anti ha hb hc hd h.le hykI hy₀I hyk
      nlinarith [hykI.1]
    have hMG : (k : ℝ) * ell a b c d y₀ ≤ M * G a b c d (k / M) := by
      have := mul_le_mul_of_nonneg_left hG hMpos.le
      calc (k : ℝ) * ell a b c d y₀ = M * ((k : ℝ) / M * ell a b c d y₀) := by field_simp
        _ ≤ _ := this
    have htk := exp_le_tp hN2 ha hb hc hd hkN
    have hcast := cast_sub_one (show 1 ≤ N by omega)
    calc exp (α * ((N : ℝ) - 1) - (ell a b c d y₀ + C₀ a b c d))
        ≤ exp (M * G a b c d (k / M) - C₀ a b c d) := by
          apply exp_le_exp.2
          rw [← hcast, ← hM]
          nlinarith
      _ ≤ tp N a b c d k := htk
      _ ≤ _ := tp_le_sum hN2 ha hb hc hd (by omega)

-- For positive payoffs with `d = b` and `c < a`, `∑_{k<N} t_k < N` eventually.
private theorem eventually_sum_lt_of_eq (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hca : c < a) : ∀ᶠ N : ℕ in atTop, ∑ k ∈ range N, tp N a b c b k < N := by
  have h : b * c < a * b := by nlinarith
  have hell0 : ell a b c b 0 = 0 := by rw [ell_zero]; ring
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set C := C₀ a b c b with hC
  have hC0 : 0 ≤ C := C₀_nonneg
  set ε := exp (-C) / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    have : exp (-C) ≤ 1 := exp_le_one_iff.2 (by linarith)
    linarith
  have hεI : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε0.le, hε1⟩
  set η := ell a b c b ε with hη
  have hηneg : η < 0 := by
    have := ell_lt_ell_of_anti ha hb hc hb h h0 hεI hε0
    rwa [hell0] at this
  have hG0 : ∀ y ∈ Set.Icc (0 : ℝ) 1, G a b c b y ≤ 0 := fun y hy => by
    have := G_sub_G_le_of_anti ha hb hc hb h.le h0 hy hy.1
    rwa [G_zero, sub_zero, hell0, mul_zero] at this
  have hGη : ∀ y ∈ Set.Icc (0 : ℝ) 1, ε ≤ y → G a b c b y ≤ (y - ε) * η := fun y hy hεy => by
    have := G_sub_G_le_of_anti ha hb hc hb h.le hεI hy hεy
    linarith [hG0 ε hεI]
  set q := exp η with hq
  have hq0 : 0 ≤ q := (exp_pos _).le
  have hq1 : q < 1 := exp_lt_one_iff.2 hηneg
  set K' := exp C * (1 + (1 - q)⁻¹) with hK'
  filter_upwards [eventually_ge_atTop 2, eventually_gt_atTop ⌈2 * K'⌉₊] with N hN2 hNK
  set M : ℝ := ((N - 1 : ℕ) : ℝ) with hM
  have hMpos : 0 < M := natCast_sub_one_pos hN2
  set K := ⌈ε * M⌉₊ with hK
  have hKle : (K : ℝ) < ε * M + 1 := Nat.ceil_lt_add_one (by positivity)
  have hKge : ε * M ≤ K := Nat.le_ceil _
  have hterm : ∀ k ∈ range N, tp N a b c b k ≤
      exp C * (if k < K then 1 else q ^ (k - K)) := by
    intro k hk
    rw [mem_range] at hk
    have hk' : k ≤ N - 1 := by omega
    have hkI := div_mem_Icc hN2 hk'
    refine (tp_le_exp hN2 ha hb hc hb hk').trans ?_
    change exp (M * G a b c b (k / M) + C) ≤ _
    split_ifs with hkK
    · rw [mul_one]
      apply exp_le_exp.2
      have := mul_nonpos_of_nonneg_of_nonpos hMpos.le (hG0 _ hkI)
      linarith
    · push Not at hkK
      have hεk : ε ≤ (k : ℝ) / M := by
        rw [le_div_iff₀ hMpos]
        have : (K : ℝ) ≤ k := by exact_mod_cast hkK
        linarith
      have hG := hGη _ hkI hεk
      have hMG : M * G a b c b (k / M) ≤ ((k - K : ℕ) : ℝ) * η := by
        have h1 : M * G a b c b (k / M) ≤ M * (((k : ℝ) / M - ε) * η) :=
          mul_le_mul_of_nonneg_left hG hMpos.le
        have h2 : M * (((k : ℝ) / M - ε) * η) = ((k : ℝ) - ε * M) * η := by field_simp
        have h3 : ((k - K : ℕ) : ℝ) = (k : ℝ) - K := by rw [Nat.cast_sub hkK]
        rw [h3]
        nlinarith
      rw [hq, ← exp_nat_mul, ← exp_add]
      apply exp_le_exp.2
      linarith
  have hsum : ∑ k ∈ range N, (if k < K then (1 : ℝ) else q ^ (k - K)) ≤ K + (1 - q)⁻¹ := by
    have hnn : ∀ k, (0 : ℝ) ≤ if k < K then 1 else q ^ (k - K) := fun k => by
      split_ifs
      · exact zero_le_one
      · exact pow_nonneg hq0 _
    calc ∑ k ∈ range N, (if k < K then (1 : ℝ) else q ^ (k - K))
        ≤ ∑ k ∈ range (K + N), (if k < K then (1 : ℝ) else q ^ (k - K)) :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun k _ _ => hnn k
      _ = K + ∑ j ∈ range N, q ^ j := by
          rw [sum_range_add]
          congr 1
          · rw [sum_ite_of_true (fun k hk => mem_range.1 hk)]
            simp
          · refine sum_congr rfl fun j _ => ?_
            simp
      _ ≤ K + (1 - q)⁻¹ := by
          have := (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum (range N)
            (fun i _ => pow_nonneg hq0 i)
          rw [tsum_geometric_of_lt_one hq0 hq1] at this
          linarith
  have hS : ∑ k ∈ range N, tp N a b c b k ≤ exp C * (K + (1 - q)⁻¹) := by
    calc ∑ k ∈ range N, tp N a b c b k
        ≤ ∑ k ∈ range N, exp C * (if k < K then 1 else q ^ (k - K)) := sum_le_sum hterm
      _ = exp C * ∑ k ∈ range N, (if k < K then (1 : ℝ) else q ^ (k - K)) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (exp_pos _).le
  have hεC : exp C * ε = 1 / 2 := by
    rw [hε, mul_div_assoc', ← exp_add, add_neg_cancel, exp_zero]
  have hN' : (2 * K' : ℝ) < N := by
    have := Nat.lt_of_ceil_lt hNK
    exact_mod_cast this
  have hMN : M = (N : ℝ) - 1 := cast_sub_one (by omega)
  have hexpC := exp_pos C
  calc ∑ k ∈ range N, tp N a b c b k ≤ exp C * (K + (1 - q)⁻¹) := hS
    _ ≤ exp C * (ε * M + 1 + (1 - q)⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ hexpC.le
        linarith
    _ = M / 2 + K' := by
        rw [hK', mul_add, mul_add, ← mul_assoc, hεC]
        ring
    _ < N := by
        rw [hMN]
        linarith

-- For `N ≥ 2`, positive payoffs, `c = a` and `d = b`: `t_k = (b + (k / M) (a - b)) / b` for
-- `k ≤ N - 1`, and `∑_{k<N} t_k = (a + b) N / (2b)`.
private theorem tp_of_eq {N : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) {k : ℕ}
    (hk : k ≤ N - 1) : tp N a b a b k = (b + (k : ℝ) / ((N : ℝ) - 1) * (a - b)) / b := by
  have hMN := cast_sub_one (show 1 ≤ N by omega)
  induction k with
  | zero =>
    rw [tp_zero]
    field_simp
    simp
  | succ k ih =>
    have hkI := div_mem_Icc hN (show k ≤ N - 1 by omega)
    rw [hMN] at hkI
    have hpos := affine_pos hb ha hkI
    rw [tp_succ, ih (by omega), fitB_one_eq hN, fitA_one_eq hN]
    push_cast
    rw [add_sub_cancel_right]
    set X := b + (k : ℝ) / ((N : ℝ) - 1) * (a - b) with hX
    set Y := b + ((k : ℝ) + 1) / ((N : ℝ) - 1) * (a - b) with hY
    rw [div_mul_div_comm, mul_comm X Y, mul_div_mul_right _ _ hpos.ne']

private theorem sum_tp_of_eq {N : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) :
    ∑ k ∈ range N, tp N a b a b k = (a + b) * N / (2 * b) := by
  rw [sum_congr rfl fun k hk => tp_of_eq hN ha hb (by rw [mem_range] at hk; omega)]
  have hsum : ∑ k ∈ range N, (k : ℝ) = N * ((N : ℝ) - 1) / 2 := by
    have h := sum_range_id_mul_two N
    have h' : ((∑ i ∈ range N, i : ℕ) : ℝ) * 2 = (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_sum, cast_sub_one (by omega)] at h'
    linarith
  have hM : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [← sum_div, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [show ∑ i ∈ range N, (i : ℝ) / ((N : ℝ) - 1) * (a - b) =
      (∑ i ∈ range N, (i : ℝ)) / ((N : ℝ) - 1) * (a - b) by
    rw [sum_div, sum_mul]]
  rw [hsum]
  field_simp
  ring

-- For `N ≥ 2`, positive payoffs, `c = b` and `d = a`, `f_B(j) = f_A(N - j)`, so `t_{N-1} = 1`.
private theorem tp_last_of_symm {N : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) :
    tp N a b b a (N - 1) = 1 := by
  have hM : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hterm : ∀ i ∈ range (N - 1),
      fitB N b a 1 (i + 1) = (fun j => fitA N a b 1 (j + 1)) (N - 1 - 1 - i) := by
    intro i hi
    rw [mem_range] at hi
    simp only
    rw [fitB_one_eq hN, fitA_one_eq hN]
    have hc : ((N - 1 - 1 - i + 1 : ℕ) : ℝ) = (N : ℝ) - 1 - i := by
      rw [show N - 1 - 1 - i + 1 = N - 1 - i by omega, Nat.cast_sub (by omega),
        cast_sub_one (by omega)]
    rw [hc]
    push_cast
    field_simp
    ring
  have hrefl := prod_range_reflect (fun j => fitA N a b 1 (j + 1)) (N - 1)
  unfold tp
  rw [prod_div_distrib, prod_congr rfl hterm, hrefl, div_self]
  exact (prod_pos fun i hi => fitA_pos hN ha hb zero_le_one le_rfl (by omega)
    (by rw [mem_range] at hi; omega)).ne'

-- For positive payoffs with `a c = b d`, `G 1 = log c - log b`.
private theorem G_one_of_mul_eq (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a * c = b * d) : G a b c d 1 = log c - log b := by
  have hd' : d = a * c / b := by field_simp; linarith
  have hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < b + (1 - x) * (a - b) := fun x hx =>
    affine_pos hb ha ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hB : ∀ x ∈ Set.uIcc (0 : ℝ) 1, log (d + x * (c - d)) =
      (log c - log b) + log (b + (1 - x) * (a - b)) := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have h1 : d + x * (c - d) = (c / b) * (b + (1 - x) * (a - b)) := by
      rw [hd']
      field_simp
      ring
    rw [h1, log_mul (by positivity) (hpos x hx).ne', log_div hc.ne' hb.ne']
  have hcont : ContinuousOn (fun x => log (b + (1 - x) * (a - b))) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.log (by fun_prop) fun x hx => (hpos x hx).ne'
  have hrefl : ∫ x in (0 : ℝ)..1, log (b + (1 - x) * (a - b)) =
      ∫ x in (0 : ℝ)..1, log (b + x * (a - b)) := by
    have := intervalIntegral.integral_comp_sub_left (fun x => log (b + x * (a - b)))
      (a := 0) (b := 1) 1
    simpa using this
  unfold G ell
  rw [intervalIntegral.integral_sub (intervalIntegrable_log_affine hd hc zero_le_one le_rfl)
    (intervalIntegrable_log_affine hb ha zero_le_one le_rfl), intervalIntegral.integral_congr hB,
    intervalIntegral.integral_add intervalIntegrable_const hcont.intervalIntegrable,
    intervalIntegral.integral_const, hrefl]
  simp

-- `ρ_A > 0` for `N ≥ 2` and positive payoffs.
private theorem fixation_one_pos {N : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) : 0 < fixation N a b c d 1 1 := by
  rw [fixation_one_eq_inv hN ha hb hc hd]
  exact inv_pos.2 (sum_tp_pos hN ha hb hc hd)

-- A positive limit beats `1 / N`.
private theorem eventually_inv_lt_of_tendsto {f : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (h : Tendsto f atTop (𝓝 L)) : ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) < f N := by
  have h1 : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [h.eventually (lt_mem_nhds (half_lt_self hL)),
    h1.eventually (gt_mem_nhds (half_pos hL))] with N h2 h3
  linarith

-- For positive payoffs with `d = b` and `a < c`, `G 1 > 0`.
private theorem G_one_pos_of_eq (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hac : a < c) :
    0 < G a b c b 1 := by
  have h : a * b < b * c := by nlinarith
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hell0 : ell a b c b 0 = 0 := by rw [ell_zero]; ring
  have hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < ell a b c b x := fun x hx => by
    have := ell_lt_ell ha hb hc hb h h0 (Set.Ioo_subset_Icc_self hx) hx.1
    rwa [hell0] at this
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_ell ha hb hc hb h0 ⟨zero_le_one, le_rfl⟩) hpos zero_lt_one

-- **`ρ_A > 1/N` for large `N`** (Theorem 6 of Sample and Allen), for positive payoffs and with
-- `G 1` for `I`.
private theorem eventually_inv_lt_fixation_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) :
    (∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) < fixation N a b c d 1 1) ↔
      ((d < b ∧ c ≤ a) ∨ (d < b ∧ a < c ∧ G a b c d 1 ≤ 0) ∨ (b = d ∧ c < a) ∨
        (b = d ∧ a = c ∧ c < b)) := by
  obtain ⟨hT1, hT2, hT3⟩ := largePopulation_G ha hb hc hd
  constructor
  · intro hev
    by_contra hnot
    push Not at hnot
    obtain ⟨n1, n2, n3, n4⟩ := hnot
    -- in every remaining case `ρ_A ≤ 1 / N` eventually
    have hbad : ∀ᶠ N : ℕ in atTop, fixation N a b c d 1 1 ≤ 1 / (N : ℝ) := by
      rcases lt_trichotomy b d with hbd | hbd | hbd
      · filter_upwards [eventually_lt_sum_of_lt ha hb hc hd hbd, eventually_ge_atTop 2]
          with N hN hN2
        exact (fixation_lt_inv_of_lt hN2 ha hb hc hd hN).le
      · subst hbd
        rcases lt_trichotomy a c with hac | hac | hac
        · filter_upwards [eventually_lt_sum_of_G_one_pos ha hb hc hb
            (G_one_pos_of_eq ha hb hc hac), eventually_ge_atTop 2] with N hN hN2
          exact (fixation_lt_inv_of_lt hN2 ha hb hc hb hN).le
        · subst hac
          have hle : b ≤ a := n4 rfl rfl
          filter_upwards [eventually_ge_atTop 2] with N hN2
          rw [fixation_one_eq_inv hN2 ha hb ha hb, sum_tp_of_eq hN2 ha hb, inv_div]
          have hNpos : (0 : ℝ) < N := by
            have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
            linarith
          rw [div_le_div_iff₀ (by positivity) hNpos]
          nlinarith
        · exact absurd (n3 rfl) (not_le.2 hac)
      · have hac : a < c := n1 hbd
        have hI : 0 < G a b c d 1 := n2 hbd hac
        filter_upwards [eventually_lt_sum_of_G_one_pos ha hb hc hd hI, eventually_ge_atTop 2]
          with N hN hN2
        exact (fixation_lt_inv_of_lt hN2 ha hb hc hd hN).le
    obtain ⟨N, hN⟩ := (hev.and hbad).exists
    exact absurd hN.1 (not_lt.2 hN.2)
  · rintro (⟨hbd, hca⟩ | ⟨hbd, hac, hI⟩ | ⟨hbd, hca⟩ | ⟨hbd, hac, hcb⟩)
    · exact eventually_inv_lt_of_tendsto (div_pos (by linarith) hb) (hT3 hbd (Or.inl hca))
    · rcases hI.lt_or_eq with hI | hI
      · exact eventually_inv_lt_of_tendsto (div_pos (by linarith) hb) (hT3 hbd (Or.inr hI))
      · have h1 : 0 < b - d := by linarith
        have h2 : 0 < c - a := by linarith
        exact eventually_inv_lt_of_tendsto (by positivity) (hT2 hbd hac hI)
    · subst hbd
      filter_upwards [eventually_sum_lt_of_eq ha hb hc hca, eventually_ge_atTop 2] with N hN hN2
      exact inv_lt_fixation_of_lt hN2 ha hb hc hb hN
    · subst hbd hac
      filter_upwards [eventually_ge_atTop 2] with N hN2
      rw [fixation_one_eq_inv hN2 ha hb ha hb, sum_tp_of_eq hN2 ha hb, inv_div]
      have hNpos : (0 : ℝ) < N := by
        have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
        linarith
      rw [div_lt_div_iff₀ hNpos (by positivity)]
      nlinarith

-- **`ρ_A > ρ_B` for large `N`** (Theorem 8 of Sample and Allen), for positive payoffs and with
-- `G 1` for `I`.
private theorem eventually_rhoB_lt_rhoA_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) :
    (∀ᶠ N : ℕ in atTop, 1 - fixation N a b c d 1 (N - 1) < fixation N a b c d 1 1) ↔
      (G a b c d 1 < 0 ∨ (G a b c d 1 = 0 ∧ a * c < b * d)) := by
  -- `ρ_B < ρ_A` iff `t_{N-1} < 1`
  have hiff : ∀ N : ℕ, 2 ≤ N → (1 - fixation N a b c d 1 (N - 1) < fixation N a b c d 1 1 ↔
      tp N a b c d (N - 1) < 1) := fun N hN => by
    rw [one_sub_fixation_eq hN ha hb hc hd]
    have := fixation_one_pos hN ha hb hc hd
    constructor
    · intro h
      by_contra h'
      push Not at h'
      nlinarith
    · intro h
      nlinarith
  have hev : (∀ᶠ N : ℕ in atTop, 1 - fixation N a b c d 1 (N - 1) < fixation N a b c d 1 1) ↔
      ∀ᶠ N : ℕ in atTop, tp N a b c d (N - 1) < 1 := by
    constructor <;> intro h <;> filter_upwards [h, eventually_ge_atTop 2] with N hN hN2
    · exact (hiff N hN2).1 hN
    · exact (hiff N hN2).2 hN
  rw [hev]
  have hsqrt : ∀ {x : ℝ}, 0 ≤ x → (√x < 1 ↔ x < 1) := fun hx => by
    rw [sqrt_lt' one_pos, one_pow]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    obtain ⟨n1, n2⟩ := hnot
    have hbad : ∀ᶠ N : ℕ in atTop, 1 ≤ tp N a b c d (N - 1) := by
      rcases n1.lt_or_eq with hI | hI
      · exact (tendsto_tp_last_atTop ha hb hc hd hI).eventually_ge_atTop 1
      · have hge := n2 hI.symm
        rcases hge.lt_or_eq with hlt | heq
        · have hlim := tendsto_tp_last_of_eq_zero ha hb hc hd hI.symm
          have h1 : 1 < √(a * c / (b * d)) := by
            rw [lt_sqrt zero_le_one, one_pow, one_lt_div (by positivity)]
            exact hlt
          exact (hlim.eventually (lt_mem_nhds h1)).mono fun N hN => hN.le
        · -- the symmetric game: `c = b`, `d = a`, and `t_{N-1} = 1`
          have hG := G_one_of_mul_eq ha hb hc hd heq.symm
          rw [← hI] at hG
          have hcb : c = b := by
            have : log c = log b := by linarith
            exact log_injOn_pos (Set.mem_Ioi.2 hc) (Set.mem_Ioi.2 hb) this
          subst hcb
          have hda : d = a := by
            have : c * d = c * a := by linarith
            exact mul_left_cancel₀ hc.ne' this
          subst hda
          filter_upwards [eventually_ge_atTop 2] with N hN2
          rw [tp_last_of_symm hN2 ha hc]
    obtain ⟨N, hN⟩ := (h.and hbad).exists
    exact absurd hN.1 (not_lt.2 hN.2)
  · rintro (hI | ⟨hI, hac⟩)
    · exact (tendsto_tp_last_zero ha hb hc hd hI).eventually (gt_mem_nhds one_pos)
    · have hlim := tendsto_tp_last_of_eq_zero ha hb hc hd hI
      have h1 : √(a * c / (b * d)) < 1 := by
        rw [hsqrt (by positivity), div_lt_one (by positivity)]
        exact hac
      exact hlim.eventually (gt_mem_nhds h1)

/-! ### Weak selection at a fixed population size -/

-- For `N ≥ 2`, the weak-selection fitnesses are `f_A^w(j) = 1 + w f_A(j)` and
-- `f_B^w(j) = 1 + w f_B(j)`.
private theorem fitA_weak {N : ℕ} (hN : 2 ≤ N) (a b w : ℝ) (j : ℕ) :
    fitA N (1 + w * a) (1 + w * b) 1 j = 1 + w * fitA N a b 1 j := by
  rw [fitA_one_eq hN, fitA_one_eq hN]
  ring

private theorem fitB_weak {N : ℕ} (hN : 2 ≤ N) (c d w : ℝ) (j : ℕ) :
    fitB N (1 + w * c) (1 + w * d) 1 j = 1 + w * fitB N c d 1 j := by
  rw [fitB_one_eq hN, fitB_one_eq hN]
  ring

-- Near `w = 0` the weak-selection payoffs `1 + w x` are positive.
private theorem eventually_weak_pos (a b c d : ℝ) :
    ∀ᶠ w in 𝓝 (0 : ℝ), 0 < 1 + w * a ∧ 0 < 1 + w * b ∧ 0 < 1 + w * c ∧ 0 < 1 + w * d := by
  have h : ∀ x : ℝ, ∀ᶠ w in 𝓝 (0 : ℝ), 0 < 1 + w * x := fun x => by
    have : Tendsto (fun w : ℝ => 1 + w * x) (𝓝 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const x)
    exact this.eventually (lt_mem_nhds one_pos)
  filter_upwards [h a, h b, h c, h d] with w h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

-- The products `∏_{i<k} (1 + w f_B(i+1)) / (1 + w f_A(i+1))`.
private noncomputable def wprod (N : ℕ) (a b c d w : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ range k, (1 + w * fitB N c d 1 (i + 1)) / (1 + w * fitA N a b 1 (i + 1))

private theorem tp_weak {N : ℕ} (hN : 2 ≤ N) (a b c d w : ℝ) (k : ℕ) :
    tp N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) k = wprod N a b c d w k := by
  unfold tp wprod
  refine prod_congr rfl fun i _ => ?_
  rw [fitA_weak hN, fitB_weak hN]

private theorem wprod_zero_w (N : ℕ) (a b c d : ℝ) (k : ℕ) : wprod N a b c d 0 k = 1 := by
  simp [wprod]

-- For `N ≥ 2`, `ρ_A(N, w) = (∑_{k<N} wprod k)⁻¹` where the weak-selection payoffs are positive.
private theorem fixation_weak_eq {N : ℕ} (hN : 2 ≤ N) {a b c d w : ℝ}
    (h : 0 < 1 + w * a ∧ 0 < 1 + w * b ∧ 0 < 1 + w * c ∧ 0 < 1 + w * d) :
    fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1 =
      (∑ k ∈ range N, wprod N a b c d w k)⁻¹ := by
  rw [fixation_one_eq_inv hN h.1 h.2.1 h.2.2.1 h.2.2.2]
  simp only [tp_weak hN]

private theorem eventually_fixation_weak {N : ℕ} (hN : 2 ≤ N) (a b c d : ℝ) :
    ∀ᶠ w in 𝓝 (0 : ℝ), fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1 =
      (∑ k ∈ range N, wprod N a b c d w k)⁻¹ := by
  filter_upwards [eventually_weak_pos a b c d] with w hw
  exact fixation_weak_eq hN hw

private theorem fixation_weak_zero {N : ℕ} (hN : 2 ≤ N) :
    fixation N 1 1 1 1 1 1 = 1 / (N : ℝ) := by
  have := (eventually_fixation_weak hN 0 0 0 0).self_of_nhds
  simp only [mul_zero, add_zero] at this
  rw [this]
  simp [wprod_zero_w]

-- For `N ≥ 2`, each factor of `wprod` is positive where the weak-selection payoffs are.
private theorem weak_factor_pos {N : ℕ} (hN : 2 ≤ N) {a b c d w : ℝ}
    (h : 0 < 1 + w * a ∧ 0 < 1 + w * b ∧ 0 < 1 + w * c ∧ 0 < 1 + w * d) {i : ℕ}
    (hi : i + 1 < N) :
    0 < 1 + w * fitA N a b 1 (i + 1) ∧ 0 < 1 + w * fitB N c d 1 (i + 1) := by
  rw [← fitA_weak hN, ← fitB_weak hN]
  exact ⟨fitA_pos hN h.1 h.2.1 zero_le_one le_rfl (by omega) (by omega),
    fitB_pos hN h.2.2.1 h.2.2.2 zero_le_one le_rfl (by omega)⟩

-- The derivative at `w = 0` of one factor and of `wprod k`.
private theorem hasDerivAt_ratio (α β : ℝ) :
    HasDerivAt (fun w : ℝ => (1 + w * β) / (1 + w * α)) (β - α) 0 := by
  have h1 : HasDerivAt (fun w : ℝ => 1 + w * β) β 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const β).const_add 1
  have h2 : HasDerivAt (fun w : ℝ => 1 + w * α) α 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const α).const_add 1
  have := h1.div h2 (by simp)
  convert this using 1
  simp

private theorem hasDerivAt_wprod (N : ℕ) (a b c d : ℝ) (k : ℕ) :
    HasDerivAt (fun w => wprod N a b c d w k)
      (∑ i ∈ range k, (fitB N c d 1 (i + 1) - fitA N a b 1 (i + 1))) 0 := by
  refine (HasDerivAt.fun_finsetProd (u := range k)
    (f := fun i w => (1 + w * fitB N c d 1 (i + 1)) / (1 + w * fitA N a b 1 (i + 1)))
    (fun i _ => hasDerivAt_ratio (fitA N a b 1 (i + 1)) (fitB N c d 1 (i + 1)))).congr_deriv ?_
  refine sum_congr rfl fun i _ => ?_
  simp

private theorem hasDerivAt_sum_wprod (N : ℕ) (a b c d : ℝ) :
    HasDerivAt (fun w => ∑ k ∈ range N, wprod N a b c d w k)
      (∑ k ∈ range N, ∑ i ∈ range k, (fitB N c d 1 (i + 1) - fitA N a b 1 (i + 1))) 0 :=
  HasDerivAt.fun_sum fun k _ => hasDerivAt_wprod N a b c d k

-- Sums of polynomials in `i`.
private theorem sum_linear (p q : ℝ) (n : ℕ) :
    ∑ i ∈ range n, (p + q * (i : ℝ)) = p * n + q * (n * (n - 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private theorem sum_sum_quadratic (p q r : ℝ) (n : ℕ) :
    ∑ k ∈ range n, ∑ i ∈ range k, (p + q * (i : ℝ) + r * (i : ℝ) ^ 2) =
      p * (n * (n - 1) / 2) + q * (n * (n - 1) * (n - 2) / 6) +
        r * (n * (n - 1) ^ 2 * (n - 2) / 12) := by
  have hin : ∀ m : ℕ, ∑ i ∈ range m, (p + q * (i : ℝ) + r * (i : ℝ) ^ 2) =
      p * m + q * (m * (m - 1) / 2) + r * (m * (m - 1) * (2 * m - 1) / 6) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, hin]
    push_cast
    ring

private theorem natCast_sub_one_ne {N : ℕ} (hN : 2 ≤ N) : (N : ℝ) - 1 ≠ 0 := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

-- For `N ≥ 2`, `f_B(i+1) - f_A(i+1)` is affine in `i`.
private theorem beta_sub_alpha {N : ℕ} (hN : 2 ≤ N) (a b c d : ℝ) (i : ℕ) :
    fitB N c d 1 (i + 1) - fitA N a b 1 (i + 1) =
      ((d - b) + (c - d) / ((N : ℝ) - 1)) + (c - d - a + b) / ((N : ℝ) - 1) * i := by
  have hM := natCast_sub_one_ne hN
  rw [fitB_one_eq hN, fitA_one_eq hN]
  push_cast
  field_simp
  ring

-- For `N ≥ 2`, `S'(0) = -N (N (a + 2b - c - 2d) - (2a + b + c - 4d)) / 6`.
private theorem sum_sum_beta_sub_alpha {N : ℕ} (hN : 2 ≤ N) (a b c d : ℝ) :
    ∑ k ∈ range N, ∑ i ∈ range k, (fitB N c d 1 (i + 1) - fitA N a b 1 (i + 1)) =
      -(N * (N * (a + 2 * b - c - 2 * d) - (2 * a + b + c - 4 * d))) / 6 := by
  have hM := natCast_sub_one_ne hN
  have := sum_sum_quadratic ((d - b) + (c - d) / ((N : ℝ) - 1))
    ((c - d - a + b) / ((N : ℝ) - 1)) 0 N
  simp only [zero_mul, add_zero] at this
  rw [sum_congr rfl fun k _ => sum_congr rfl fun i _ => beta_sub_alpha hN a b c d i, this]
  field_simp
  ring

-- For `N ≥ 2`, `P'(0) = -(N (a + b - c - d) - 2a + 2d) / 2`.
private theorem sum_beta_sub_alpha {N : ℕ} (hN : 2 ≤ N) (a b c d : ℝ) :
    ∑ i ∈ range (N - 1), (fitB N c d 1 (i + 1) - fitA N a b 1 (i + 1)) =
      -(N * (a + b - c - d) - 2 * a + 2 * d) / 2 := by
  have hM := natCast_sub_one_ne hN
  rw [sum_congr rfl fun i _ => beta_sub_alpha hN a b c d i, sum_linear, cast_sub_one (by omega)]
  field_simp
  ring

-- For `N ≥ 2`, the derivative of `ρ_A(N, w)` at `w = 0`.
private theorem hasDerivAt_fixation_weak {N : ℕ} (hN : 2 ≤ N) (a b c d : ℝ) :
    HasDerivAt (fun w => fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1)
      ((N * (a + 2 * b - c - 2 * d) - (2 * a + b + c - 4 * d)) / (6 * N)) 0 := by
  have hS := hasDerivAt_sum_wprod N a b c d
  have hS0 : ∑ k ∈ range N, wprod N a b c d 0 k = N := by simp [wprod_zero_w]
  have hNpos : (N : ℝ) ≠ 0 := by positivity
  have hinv := hS.inv (by rw [hS0]; exact hNpos)
  rw [sum_sum_beta_sub_alpha hN, hS0] at hinv
  refine (hinv.congr_of_eventuallyEq (eventually_fixation_weak hN a b c d)).congr_deriv ?_
  field_simp

-- A positive (negative) derivative at `0` makes `f` larger (smaller) than `f 0` just right of `0`.
private theorem eventually_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0)
    (hpos : 0 < f') : ∀ᶠ w in 𝓝[>] (0 : ℝ), f 0 < f w := by
  filter_upwards [hf.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos),
    self_mem_nhdsWithin] with w hw hw0
  simp only [zero_add, smul_eq_mul] at hw
  have hw0' : (0 : ℝ) < w := hw0
  have := (mul_pos_iff_of_pos_left (inv_pos.2 hw0')).1 hw
  linarith

private theorem eventually_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0)
    (hneg : f' < 0) : ∀ᶠ w in 𝓝[>] (0 : ℝ), f w < f 0 := by
  have := eventually_lt_of_hasDerivAt_pos hf.neg (by linarith)
  filter_upwards [this] with w hw
  simp only [Pi.neg_apply] at hw
  linarith

-- `Λ(w) = ∑_{k<N} ∑_{i<k} (log (1 + w f_B(i+1)) - log (1 + w f_A(i+1)))` and its derivative;
-- for `N ≥ 2` and positive weak-selection payoffs, `S(w) ≥ N + Λ(w)`.
private noncomputable def Lam (N : ℕ) (a b c d w : ℝ) : ℝ :=
  ∑ k ∈ range N, ∑ i ∈ range k,
    (log (1 + w * fitB N c d 1 (i + 1)) - log (1 + w * fitA N a b 1 (i + 1)))

private noncomputable def Lam1 (N : ℕ) (a b c d w : ℝ) : ℝ :=
  ∑ k ∈ range N, ∑ i ∈ range k,
    (fitB N c d 1 (i + 1) / (1 + w * fitB N c d 1 (i + 1)) -
      fitA N a b 1 (i + 1) / (1 + w * fitA N a b 1 (i + 1)))

private theorem sum_wprod_ge {N : ℕ} (hN : 2 ≤ N) {a b c d w : ℝ}
    (h : 0 < 1 + w * a ∧ 0 < 1 + w * b ∧ 0 < 1 + w * c ∧ 0 < 1 + w * d) :
    N + Lam N a b c d w ≤ ∑ k ∈ range N, wprod N a b c d w k := by
  have hN' : (N : ℝ) = ∑ _k ∈ range N, (1 : ℝ) := by simp
  rw [hN', Lam, ← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  have hfac : ∀ i ∈ range k,
      0 < 1 + w * fitA N a b 1 (i + 1) ∧ 0 < 1 + w * fitB N c d 1 (i + 1) :=
    fun i hi => weak_factor_pos hN h (by rw [mem_range] at hk hi; omega)
  have hpos : 0 < wprod N a b c d w k :=
    prod_pos fun i hi => div_pos (hfac i hi).2 (hfac i hi).1
  have hlog : log (wprod N a b c d w k) = ∑ i ∈ range k,
      (log (1 + w * fitB N c d 1 (i + 1)) - log (1 + w * fitA N a b 1 (i + 1))) := by
    unfold wprod
    rw [log_prod fun i hi => (div_pos (hfac i hi).2 (hfac i hi).1).ne']
    exact sum_congr rfl fun i hi => log_div (hfac i hi).2.ne' (hfac i hi).1.ne'
  rw [← hlog]
  have := add_one_le_exp (log (wprod N a b c d w k))
  rw [exp_log hpos] at this
  linarith

private theorem hasDerivAt_Lam {N : ℕ} (hN : 2 ≤ N) {a b c d w : ℝ}
    (h : 0 < 1 + w * a ∧ 0 < 1 + w * b ∧ 0 < 1 + w * c ∧ 0 < 1 + w * d) :
    HasDerivAt (fun v => Lam N a b c d v) (Lam1 N a b c d w) w := by
  unfold Lam Lam1
  refine HasDerivAt.fun_sum fun k hk => HasDerivAt.fun_sum fun i hi => ?_
  obtain ⟨hA, hB⟩ := weak_factor_pos hN h (i := i) (by rw [mem_range] at hk hi; omega)
  have hlin : ∀ x : ℝ, HasDerivAt (fun v : ℝ => 1 + v * x) x w := fun x => by
    simpa using ((hasDerivAt_id w).mul_const x).const_add 1
  exact ((hlin _).log hB.ne').sub ((hlin _).log hA.ne')

private theorem hasDerivAt_Lam1 (N : ℕ) (a b c d : ℝ) :
    HasDerivAt (fun v => Lam1 N a b c d v)
      (∑ k ∈ range N, ∑ i ∈ range k,
        (fitA N a b 1 (i + 1) ^ 2 - fitB N c d 1 (i + 1) ^ 2)) 0 := by
  unfold Lam1
  refine HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun i _ => ?_
  have hq : ∀ x : ℝ, HasDerivAt (fun v : ℝ => x / (1 + v * x)) (-x ^ 2) 0 := fun x => by
    have h1 : HasDerivAt (fun v : ℝ => 1 + v * x) x 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x).const_add 1
    have := (hasDerivAt_const (0 : ℝ) x).div h1 (by simp)
    convert this using 1
    simp
    ring
  convert (hq _).sub (hq _) using 1
  ring

-- For `N ≥ 2`, `c = b` and `d = (a + b) / 2`, `Λ''(0) = N (N - 2) (N + 1) (a - b)² / (48 (N - 1))`.
private theorem sum_sum_sq_borderline {N : ℕ} (hN : 2 ≤ N) (a b : ℝ) :
    ∑ k ∈ range N, ∑ i ∈ range k,
        (fitA N a b 1 (i + 1) ^ 2 - fitB N b ((a + b) / 2) 1 (i + 1) ^ 2) =
      N * (N - 2) * (N + 1) * (a - b) ^ 2 / (48 * (N - 1)) := by
  have hM := natCast_sub_one_ne hN
  have hterm : ∀ i : ℕ, fitA N a b 1 (i + 1) ^ 2 - fitB N b ((a + b) / 2) 1 (i + 1) ^ 2 =
      (b ^ 2 - (a + b) ^ 2 / 4 + (a ^ 2 - b ^ 2) / (2 * ((N : ℝ) - 1)) -
          (a - b) ^ 2 / (4 * ((N : ℝ) - 1) ^ 2)) +
        (2 * b * (a - b) / ((N : ℝ) - 1) + (a ^ 2 - b ^ 2) / (2 * ((N : ℝ) - 1)) -
          (a - b) ^ 2 / (2 * ((N : ℝ) - 1) ^ 2)) * i +
        (3 * (a - b) ^ 2 / (4 * ((N : ℝ) - 1) ^ 2)) * (i : ℝ) ^ 2 := by
    intro i
    rw [fitA_one_eq hN, fitB_one_eq hN]
    push_cast
    field_simp
    ring
  rw [sum_congr rfl fun k _ => sum_congr rfl fun i _ => hterm i, sum_sum_quadratic]
  field_simp
  ring

-- **Second-order term.** For `N ≥ 3`, `c = b`, `d = (a + b) / 2` and `a ≠ b`, `ρ_A(N, w) < 1 / N`
-- for all small `w > 0`.
private theorem eventually_fixation_lt_inv_borderline {N : ℕ} (hN : 3 ≤ N) {a b : ℝ}
    (hab : a ≠ b) : ∀ᶠ w in 𝓝[>] (0 : ℝ),
      fixation N (1 + w * a) (1 + w * b) (1 + w * b) (1 + w * ((a + b) / 2)) 1 1 <
        1 / (N : ℝ) := by
  have hN2 : 2 ≤ N := by omega
  have hL10 : Lam1 N a b b ((a + b) / 2) 0 = 0 := by
    simp only [Lam1, zero_mul, add_zero, div_one]
    rw [sum_sum_beta_sub_alpha hN2]
    ring
  have hL2pos : 0 < ∑ k ∈ range N, ∑ i ∈ range k,
      (fitA N a b 1 (i + 1) ^ 2 - fitB N b ((a + b) / 2) 1 (i + 1) ^ 2) := by
    rw [sum_sum_sq_borderline hN2]
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    have hab' : 0 < (a - b) ^ 2 := by
      have : a - b ≠ 0 := sub_ne_zero.2 hab
      positivity
    apply div_pos
    · exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hab'
    · linarith
  have hev1 := eventually_lt_of_hasDerivAt_pos (hasDerivAt_Lam1 N a b b ((a + b) / 2)) hL2pos
  rw [hL10] at hev1
  obtain ⟨ε₁, hε₁, hε₁'⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 hev1
  obtain ⟨ε₂, hε₂, hε₂'⟩ := Metric.eventually_nhds_iff.1 (eventually_weak_pos a b b ((a + b) / 2))
  refine (nhdsGT_basis (0 : ℝ)).eventually_iff.2 ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun w hw => ?_⟩
  have hw0 : 0 < w := hw.1
  have hw1 : w < ε₁ := hw.2.trans_le (min_le_left _ _)
  have hw2 : w < ε₂ := hw.2.trans_le (min_le_right _ _)
  have hposx : ∀ x ∈ Set.Icc 0 w, 0 < 1 + x * a ∧ 0 < 1 + x * b ∧ 0 < 1 + x * b ∧
      0 < 1 + x * ((a + b) / 2) := fun x hx =>
    hε₂' (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; linarith [hx.2])
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun v => Lam N a b b ((a + b) / 2) v)
    (Lam1 N a b b ((a + b) / 2)) hw0
    (fun x hx => (hasDerivAt_Lam hN2 (hposx x hx)).continuousAt.continuousWithinAt)
    (fun x hx => hasDerivAt_Lam hN2 (hposx x (Set.Ioo_subset_Icc_self hx)))
  have hΛ0 : Lam N a b b ((a + b) / 2) 0 = 0 := by simp [Lam]
  have hξpos : 0 < Lam1 N a b b ((a + b) / 2) ξ := hε₁' ⟨hξ.1, hξ.2.trans hw1⟩
  have hΛw : 0 < Lam N a b b ((a + b) / 2) w := by
    rw [hΛ0, sub_zero, sub_zero] at hξeq
    rw [hξeq] at hξpos
    exact (div_pos_iff_of_pos_right hw0).1 hξpos
  have hpw := hposx w ⟨hw0.le, le_rfl⟩
  have hS := sum_wprod_ge hN2 hpw
  have hNpos : (0 : ℝ) < N := by positivity
  rw [fixation_weak_eq hN2 hpw, one_div]
  exact inv_strictAnti₀ hNpos (by linarith)

/-! ### Statements in the two orders of limits -/

private theorem holdsWN_iff (S : ℕ → ℝ → Prop) :
    HoldsWN S ↔ ∀ᶠ N in atTop, ∀ᶠ w in 𝓝[>] (0 : ℝ), S N w := by
  unfold HoldsWN
  rw [eventually_atTop]
  refine exists_congr fun N₀ => forall₂_congr fun N _ => ?_
  rw [(nhdsGT_basis (0 : ℝ)).eventually_iff]
  refine exists_congr fun w₀ => and_congr_right fun _ => ?_
  exact ⟨fun h w hw => h w hw.1 hw.2, fun h w hw1 hw2 => h ⟨hw1, hw2⟩⟩

private theorem holdsNW_iff (S : ℕ → ℝ → Prop) :
    HoldsNW S ↔ ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ᶠ N in atTop, S N w := by
  unfold HoldsNW
  rw [(nhdsGT_basis (0 : ℝ)).eventually_iff]
  refine exists_congr fun w₀ => and_congr_right fun _ => ?_
  exact ⟨fun h w hw => eventually_atTop.2 (h w hw.1 hw.2),
    fun h w hw1 hw2 => eventually_atTop.1 (h ⟨hw1, hw2⟩)⟩

private theorem not_holdsWN_of {S : ℕ → ℝ → Prop}
    (h : ∀ᶠ N in atTop, ∀ᶠ w in 𝓝[>] (0 : ℝ), ¬ S N w) : ¬ HoldsWN S := by
  rw [holdsWN_iff]
  intro hS
  obtain ⟨N, h1, h2⟩ := (hS.and h).exists
  obtain ⟨w, hw1, hw2⟩ := (h1.and h2).exists
  exact hw2 hw1

private theorem not_holdsNW_of {S : ℕ → ℝ → Prop}
    (h : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ᶠ N in atTop, ¬ S N w) : ¬ HoldsNW S := by
  rw [holdsNW_iff]
  intro hS
  obtain ⟨w, h1, h2⟩ := (hS.and h).exists
  obtain ⟨N, hN1, hN2⟩ := (h1.and h2).exists
  exact hN2 hN1

/-! ### The wN limit -/

-- **Theorem 1 of Sample and Allen.** `ρ_A ∼ 1/N + (w/6)(a + 2b - c - 2d) + o(w)` in the wN
-- limit, for any real payoffs.
private theorem asympWN_fixation (a b c d : ℝ) :
    AsympWN (fun N w => fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1)
      (fun N w => 1 / N + w / 6 * (a + 2 * b - c - 2 * d)) := by
  refine ⟨fun N w => (fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1 -
      (1 / (N : ℝ) + w / 6 * (a + 2 * b - c - 2 * d))) / w, fun N w hw => ?_,
    fun N => -(2 * a + b + c - 4 * d) / 6 / N, ?_, tendsto_const_div_atTop_nhds_zero_nat _⟩
  · field_simp
    ring
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlim := (hasDerivAt_fixation_weak hN a b c d).tendsto_slope_zero_right.sub_const
      ((a + 2 * b - c - 2 * d) / 6)
    have hNne : (N : ℝ) ≠ 0 := by positivity
    have hval : (N * (a + 2 * b - c - 2 * d) - (2 * a + b + c - 4 * d)) / (6 * N) -
        (a + 2 * b - c - 2 * d) / 6 = -(2 * a + b + c - 4 * d) / 6 / N := by
      field_simp
      ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw0 : w ≠ 0 := ne_of_gt hw
    simp only [zero_add, smul_eq_mul, zero_mul, add_zero]
    rw [fixation_weak_zero hN]
    field_simp
    ring

-- For `N ≥ 2` and four equal payoffs, `ρ_A(N, w) = 1 / N` where `1 + w a > 0`.
private theorem fixation_weak_const {N : ℕ} (hN : 2 ≤ N) {a w : ℝ} (h : 0 < 1 + w * a) :
    fixation N (1 + w * a) (1 + w * a) (1 + w * a) (1 + w * ((a + a) / 2)) 1 1 = 1 / (N : ℝ) := by
  have hh : (a + a) / 2 = a := by ring
  rw [hh, fixation_weak_eq hN ⟨h, h, h, h⟩]
  have hw1 : ∀ k, wprod N a a a a w k = 1 := fun k =>
    prod_eq_one fun i _ => by
      rw [fitA_one_eq hN, fitB_one_eq hN]
      simp only [sub_self, mul_zero, add_zero]
      exact div_self h.ne'
  simp [hw1]

-- **Theorem 2 of Sample and Allen.** `ρ_A > 1/N` in the wN limit iff `a + 2b > c + 2d`, or
-- `a + 2b = c + 2d` and `b > c`, for any real payoffs.
private theorem holdsWN_inv_lt_iff (a b c d : ℝ) :
    HoldsWN (fun N w => 1 / (N : ℝ) <
        fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1) ↔
      (c + 2 * d < a + 2 * b ∨ (a + 2 * b = c + 2 * d ∧ c < b)) := by
  have hpos : ∀ N : ℕ, 2 ≤ N →
      0 < N * (a + 2 * b - c - 2 * d) - (2 * a + b + c - 4 * d) →
      ∀ᶠ w in 𝓝[>] (0 : ℝ), 1 / (N : ℝ) <
        fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1 := by
    intro N hN h
    have hNpos : (0 : ℝ) < N := by positivity
    have := eventually_lt_of_hasDerivAt_pos (hasDerivAt_fixation_weak hN a b c d)
      (div_pos h (by positivity))
    simp only [zero_mul, add_zero, fixation_weak_zero hN] at this
    exact this
  have hneg : ∀ N : ℕ, 2 ≤ N →
      N * (a + 2 * b - c - 2 * d) - (2 * a + b + c - 4 * d) < 0 →
      ∀ᶠ w in 𝓝[>] (0 : ℝ), ¬ (1 / (N : ℝ) <
        fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1) := by
    intro N hN h
    have hNpos : (0 : ℝ) < N := by positivity
    have := eventually_lt_of_hasDerivAt_neg (hasDerivAt_fixation_weak hN a b c d)
      (div_neg_of_neg_of_pos h (by positivity))
    simp only [zero_mul, add_zero, fixation_weak_zero hN] at this
    filter_upwards [this] with w hw
    exact not_lt.2 hw.le
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    obtain ⟨n1, n2⟩ := hnot
    refine not_holdsWN_of ?_ h
    rcases n1.lt_or_eq with hlt | heq
    · have hX : a + 2 * b - c - 2 * d < 0 := by linarith
      filter_upwards [eventually_ge_atTop 2,
        (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hX).eventually_lt_atBot
          (2 * a + b + c - 4 * d)] with N hN hNX
      exact hneg N hN (by linarith)
    · have hX0 : a + 2 * b - c - 2 * d = 0 := by linarith
      have hcb : b ≤ c := n2 heq
      rcases hcb.lt_or_eq with hbc | hbc
      · filter_upwards [eventually_ge_atTop 2] with N hN
        refine hneg N hN ?_
        rw [hX0, mul_zero]
        linarith
      · subst hbc
        have hd : d = (a + b) / 2 := by linarith
        subst hd
        rcases eq_or_ne a b with hab | hab
        · subst hab
          filter_upwards [eventually_ge_atTop 2] with N hN
          filter_upwards [eventually_nhdsWithin_of_eventually_nhds
            (eventually_weak_pos a a a ((a + a) / 2))] with w hw
          rw [fixation_weak_const hN hw.1]
          exact lt_irrefl _
        · filter_upwards [eventually_ge_atTop 3] with N hN
          filter_upwards [eventually_fixation_lt_inv_borderline hN hab] with w hw
          exact not_lt.2 hw.le
  · rintro (h | ⟨h1, h2⟩)
    · have hX : 0 < a + 2 * b - c - 2 * d := by linarith
      rw [holdsWN_iff]
      filter_upwards [eventually_ge_atTop 2,
        (tendsto_natCast_atTop_atTop.atTop_mul_const hX).eventually_gt_atTop
          (2 * a + b + c - 4 * d)] with N hN hNX
      exact hpos N hN (by linarith)
    · have hX0 : a + 2 * b - c - 2 * d = 0 := by linarith
      rw [holdsWN_iff]
      filter_upwards [eventually_ge_atTop 2] with N hN
      refine hpos N hN ?_
      rw [hX0, mul_zero]
      linarith

-- For `N ≥ 2`, `ρ_B < ρ_A` iff `wprod (N-1) < 1`, where the weak-selection payoffs are positive.
private theorem rhoB_lt_iff_weak {N : ℕ} (hN : 2 ≤ N) {a b c d w : ℝ}
    (h : 0 < 1 + w * a ∧ 0 < 1 + w * b ∧ 0 < 1 + w * c ∧ 0 < 1 + w * d) :
    1 - fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 (N - 1) <
        fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1 ↔
      wprod N a b c d w (N - 1) < 1 := by
  rw [one_sub_fixation_eq hN h.1 h.2.1 h.2.2.1 h.2.2.2, tp_weak hN]
  have := fixation_one_pos hN h.1 h.2.1 h.2.2.1 h.2.2.2
  constructor
  · intro h'
    by_contra h''
    push Not at h''
    nlinarith
  · intro h'
    nlinarith

-- **Theorem 3 of Sample and Allen.** `ρ_A > ρ_B` in the wN limit iff `a + b > c + d`, or
-- `a + b = c + d` and `b > c`, for any real payoffs.
private theorem holdsWN_rhoB_lt_iff (a b c d : ℝ) :
    HoldsWN (fun N w =>
        1 - fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 (N - 1) <
          fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1) ↔
      (c + d < a + b ∨ (a + b = c + d ∧ c < b)) := by
  have hderiv : ∀ N : ℕ, 2 ≤ N → HasDerivAt (fun w => wprod N a b c d w (N - 1))
      (-(N * (a + b - c - d) - 2 * a + 2 * d) / 2) 0 := fun N hN => by
    have := hasDerivAt_wprod N a b c d (N - 1)
    rwa [sum_beta_sub_alpha hN] at this
  have hpos : ∀ N : ℕ, 2 ≤ N → 0 < N * (a + b - c - d) - 2 * a + 2 * d →
      ∀ᶠ w in 𝓝[>] (0 : ℝ),
        1 - fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 (N - 1) <
          fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1 := by
    intro N hN h
    have := eventually_lt_of_hasDerivAt_neg (hderiv N hN) (by linarith)
    filter_upwards [this, eventually_nhdsWithin_of_eventually_nhds (eventually_weak_pos a b c d)]
      with w hw hw'
    rw [rhoB_lt_iff_weak hN hw']
    rwa [wprod_zero_w] at hw
  have hneg : ∀ N : ℕ, 2 ≤ N → N * (a + b - c - d) - 2 * a + 2 * d < 0 →
      ∀ᶠ w in 𝓝[>] (0 : ℝ), ¬ (1 - fixation N (1 + w * a) (1 + w * b) (1 + w * c)
        (1 + w * d) 1 (N - 1) <
          fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1) := by
    intro N hN h
    have := eventually_lt_of_hasDerivAt_pos (hderiv N hN) (by linarith)
    filter_upwards [this, eventually_nhdsWithin_of_eventually_nhds (eventually_weak_pos a b c d)]
      with w hw hw'
    rw [rhoB_lt_iff_weak hN hw']
    rw [wprod_zero_w] at hw
    exact not_lt.2 hw.le
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    obtain ⟨n1, n2⟩ := hnot
    refine not_holdsWN_of ?_ h
    rcases n1.lt_or_eq with hlt | heq
    · have hX : a + b - c - d < 0 := by linarith
      filter_upwards [eventually_ge_atTop 2,
        (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hX).eventually_lt_atBot
          (2 * a - 2 * d)] with N hN hNX
      exact hneg N hN (by linarith)
    · have hX0 : a + b - c - d = 0 := by linarith
      have hcb : b ≤ c := n2 heq
      rcases hcb.lt_or_eq with hbc | hbc
      · filter_upwards [eventually_ge_atTop 2] with N hN
        refine hneg N hN ?_
        rw [hX0, mul_zero]
        linarith
      · -- the symmetric game: `c = b`, `d = a`, and `ρ_B = ρ_A`
        subst hbc
        have hd : d = a := by linarith
        subst d
        filter_upwards [eventually_ge_atTop 2] with N hN
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_weak_pos a b b a)]
          with w hw
        rw [rhoB_lt_iff_weak hN hw, ← tp_weak hN, tp_last_of_symm hN hw.1 hw.2.1]
        exact lt_irrefl _
  · rintro (h | ⟨h1, h2⟩)
    · have hX : 0 < a + b - c - d := by linarith
      rw [holdsWN_iff]
      filter_upwards [eventually_ge_atTop 2,
        (tendsto_natCast_atTop_atTop.atTop_mul_const hX).eventually_gt_atTop
          (2 * a - 2 * d)] with N hN hNX
      exact hpos N hN (by linarith)
    · have hX0 : a + b - c - d = 0 := by linarith
      rw [holdsWN_iff]
      filter_upwards [eventually_ge_atTop 2] with N hN
      refine hpos N hN ?_
      rw [hX0, mul_zero]
      linarith

/-! ### The sign of `I` under weak selection -/

private theorem abs_log_one_add_sub_le {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |log (1 + y) - y| ≤ 2 * y ^ 2 := by
  have h := abs_log_sub_add_sum_range_le (x := -y) (by rw [abs_neg]; linarith) 1
  simp only [sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, sub_neg_eq_add,
    abs_neg] at h
  have h1 : |y| ^ 2 / (1 - |y|) ≤ 2 * y ^ 2 := by
    rw [div_le_iff₀ (by linarith), sq_abs]
    nlinarith [sq_nonneg y, abs_nonneg y]
  calc |log (1 + y) - y| = |-y + log (1 + y)| := by ring_nf
    _ ≤ _ := h.trans h1

private theorem abs_affine_le {p q x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |p + x * (q - p)| ≤ |p| + |q| := by
  have e : p + x * (q - p) = (1 - x) * p + x * q := by ring
  rw [e]
  calc |(1 - x) * p + x * q| ≤ |(1 - x) * p| + |x * q| := abs_add_le _ _
    _ = (1 - x) * |p| + x * |q| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hx.2]), abs_of_nonneg hx.1]
    _ ≤ |p| + |q| := by nlinarith [abs_nonneg p, abs_nonneg q, hx.1, hx.2]

-- The weak-selection integrand: `ℓ_w(x) = log (1 + w φ_B(x)) - log (1 + w φ_A(x))`.
private theorem ell_weak (a b c d w x : ℝ) :
    ell (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) x =
      log (1 + w * (d + x * (c - d))) - log (1 + w * (b + x * (a - b))) := by
  simp only [ell]
  ring_nf

-- `|I(w) - w (c + d - a - b) / 2| ≤ 4 (w K)²` with `K = |a| + |b| + |c| + |d|`, for `w > 0` with
-- `w K ≤ 1/2`.
private theorem abs_G_weak_sub_le (a b c d : ℝ) {w : ℝ} (hw0 : 0 < w)
    (hw1 : w * (|a| + |b| + |c| + |d|) ≤ 1 / 2) :
    |G (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 - w * ((c + d - a - b) / 2)| ≤
      4 * (w * (|a| + |b| + |c| + |d|)) ^ 2 := by
  set K := |a| + |b| + |c| + |d| with hK
  have hpos : ∀ x : ℝ, |x| ≤ |a| + |b| + |c| + |d| → 0 < 1 + w * x := fun x hx => by
    have : |w * x| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hw0]
      nlinarith
    linarith [neg_abs_le (w * x)]
  have hpa := hpos a (by linarith [abs_nonneg b, abs_nonneg c, abs_nonneg d])
  have hpb := hpos b (by linarith [abs_nonneg a, abs_nonneg c, abs_nonneg d])
  have hpc := hpos c (by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg d])
  have hpd := hpos d (by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c])
  have hlin : ∫ x in (0 : ℝ)..1, (w * (d + x * (c - d)) - w * (b + x * (a - b))) =
      w * ((c + d - a - b) / 2) := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
        (fun x : ℝ => w * (d - b) * x + w * (c - d - a + b) * x ^ 2 / 2)
        (w * (d + x * (c - d)) - w * (b + x * (a - b))) x := by
      intro x _
      have h1 : HasDerivAt (fun x : ℝ => w * (d - b) * x) (w * (d - b)) x := by
        simpa using (hasDerivAt_id x).const_mul (w * (d - b))
      have h2 : HasDerivAt (fun x : ℝ => w * (c - d - a + b) * x ^ 2 / 2)
          (w * (c - d - a + b) * x) x := by
        have := ((hasDerivAt_pow 2 x).const_mul (w * (c - d - a + b))).div_const 2
        convert this using 1
        simp only [Nat.cast_ofNat]
        ring
      exact (h1.add h2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ =>
        w * (d + x * (c - d)) - w * (b + x * (a - b))).intervalIntegrable 0 1)]
    ring
  have hint : IntervalIntegrable (ell (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d))
      MeasureTheory.volume 0 1 :=
    intervalIntegrable_ell hpa hpb hpc hpd ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hdiff : G (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 - w * ((c + d - a - b) / 2) =
      ∫ x in (0 : ℝ)..1, (ell (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) x -
        (w * (d + x * (c - d)) - w * (b + x * (a - b)))) := by
    rw [intervalIntegral.integral_sub hint ((by fun_prop : Continuous fun x : ℝ =>
      w * (d + x * (c - d)) - w * (b + x * (a - b))).intervalIntegrable 0 1), hlin]
    rfl
  rw [hdiff]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := 4 * (w * K) ^ 2)
    (f := fun x => ell (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) x -
      (w * (d + x * (c - d)) - w * (b + x * (a - b)))) (fun x hx => by
      rw [Set.uIoc_of_le zero_le_one] at hx
      have hxI : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hx
      have hB := abs_affine_le (p := d) (q := c) hxI
      have hA := abs_affine_le (p := b) (q := a) hxI
      have hBw : |w * (d + x * (c - d))| ≤ w * K := by
        rw [abs_mul, abs_of_pos hw0]
        exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg a, abs_nonneg b]) hw0.le
      have hAw : |w * (b + x * (a - b))| ≤ w * K := by
        rw [abs_mul, abs_of_pos hw0]
        exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg c, abs_nonneg d]) hw0.le
      have h1 := abs_log_one_add_sub_le (hBw.trans hw1)
      have h2 := abs_log_one_add_sub_le (hAw.trans hw1)
      have hB2 : (w * (d + x * (c - d))) ^ 2 ≤ (w * K) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hBw 2
      have hA2 : (w * (b + x * (a - b))) ^ 2 ≤ (w * K) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hAw 2
      rw [Real.norm_eq_abs, ell_weak]
      calc |log (1 + w * (d + x * (c - d))) - log (1 + w * (b + x * (a - b))) -
            (w * (d + x * (c - d)) - w * (b + x * (a - b)))|
          = |(log (1 + w * (d + x * (c - d))) - w * (d + x * (c - d))) -
              (log (1 + w * (b + x * (a - b))) - w * (b + x * (a - b)))| := by ring_nf
        _ ≤ |log (1 + w * (d + x * (c - d))) - w * (d + x * (c - d))| +
              |log (1 + w * (b + x * (a - b))) - w * (b + x * (a - b))| := abs_sub _ _
        _ ≤ 4 * (w * K) ^ 2 := by linarith)
  simpa using hbound

-- For `a + b < c + d` (resp. `c + d < a + b`), `I(w) > 0` (resp. `< 0`) for small `w > 0`.
private theorem eventually_G_weak_pos (a b c d : ℝ) (h : a + b < c + d) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), 0 < G (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 := by
  set K := |a| + |b| + |c| + |d| with hK
  have hK0 : 0 ≤ K := by positivity
  set sgap := c + d - a - b with hs
  have hs0 : 0 < sgap := by linarith
  refine (nhdsGT_basis (0 : ℝ)).eventually_iff.2
    ⟨min (1 / (2 * (K + 1))) (sgap / (16 * (K + 1) ^ 2)),
      lt_min (by positivity) (by positivity), fun w hw => ?_⟩
  have hw0 : 0 < w := hw.1
  have hw1 : w < 1 / (2 * (K + 1)) := hw.2.trans_le (min_le_left _ _)
  have hw2 : w < sgap / (16 * (K + 1) ^ 2) := hw.2.trans_le (min_le_right _ _)
  have hwK : w * K ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hw1
    nlinarith
  have hb := abs_G_weak_sub_le a b c d hw0 hwK
  have hsq : 4 * (w * K) ^ 2 < w * (sgap / 2) := by
    rw [lt_div_iff₀ (by positivity)] at hw2
    have hK2 : K ^ 2 ≤ (K + 1) ^ 2 := by nlinarith
    have h1 : (w * K) ^ 2 ≤ w * (w * (K + 1) ^ 2) := by
      calc (w * K) ^ 2 = w ^ 2 * K ^ 2 := by ring
        _ ≤ w ^ 2 * (K + 1) ^ 2 := mul_le_mul_of_nonneg_left hK2 (sq_nonneg w)
        _ = w * (w * (K + 1) ^ 2) := by ring
    have h2 := mul_lt_mul_of_pos_left hw2 hw0
    nlinarith
  have := (abs_le.1 hb).1
  linarith

private theorem eventually_G_weak_neg (a b c d : ℝ) (h : c + d < a + b) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), G (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 < 0 := by
  set K := |a| + |b| + |c| + |d| with hK
  have hK0 : 0 ≤ K := by positivity
  set sgap := a + b - c - d with hs
  have hs0 : 0 < sgap := by linarith
  refine (nhdsGT_basis (0 : ℝ)).eventually_iff.2
    ⟨min (1 / (2 * (K + 1))) (sgap / (16 * (K + 1) ^ 2)),
      lt_min (by positivity) (by positivity), fun w hw => ?_⟩
  have hw0 : 0 < w := hw.1
  have hw1 : w < 1 / (2 * (K + 1)) := hw.2.trans_le (min_le_left _ _)
  have hw2 : w < sgap / (16 * (K + 1) ^ 2) := hw.2.trans_le (min_le_right _ _)
  have hwK : w * K ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hw1
    nlinarith
  have hb := abs_G_weak_sub_le a b c d hw0 hwK
  have hsq : 4 * (w * K) ^ 2 < w * (sgap / 2) := by
    rw [lt_div_iff₀ (by positivity)] at hw2
    have hK2 : K ^ 2 ≤ (K + 1) ^ 2 := by nlinarith
    have h1 : (w * K) ^ 2 ≤ w * (w * (K + 1) ^ 2) := by
      calc (w * K) ^ 2 = w ^ 2 * K ^ 2 := by ring
        _ ≤ w ^ 2 * (K + 1) ^ 2 := mul_le_mul_of_nonneg_left hK2 (sq_nonneg w)
        _ = w * (w * (K + 1) ^ 2) := by ring
    have h2 := mul_lt_mul_of_pos_left hw2 hw0
    nlinarith
  have := (abs_le.1 hb).2
  linarith

-- For positive payoffs with `a + b = c + d`, `I` has the sign of `(a - b)² - (c - d)²`.
private theorem G_one_sign_of_add_eq (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hsum : a + b = c + d) :
    ((c - d) ^ 2 < (a - b) ^ 2 → 0 < G a b c d 1) ∧
      ((a - b) ^ 2 < (c - d) ^ 2 → G a b c d 1 < 0) ∧
      ((a - b) ^ 2 = (c - d) ^ 2 → G a b c d 1 = 0) := by
  have hflip : ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 - x ∈ Set.Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  -- symmetrization of `∫_0^1 log φ`
  have hsym : ∀ p q : ℝ, 0 < p → 0 < q →
      2 * ∫ x in (0 : ℝ)..1, log (p + x * (q - p)) =
        ∫ x in (0 : ℝ)..1, log ((p + x * (q - p)) * (p + (1 - x) * (q - p))) := by
    intro p q hp hq
    have hrefl : ∫ x in (0 : ℝ)..1, log (p + (1 - x) * (q - p)) =
        ∫ x in (0 : ℝ)..1, log (p + x * (q - p)) := by
      have := intervalIntegral.integral_comp_sub_left (fun x => log (p + x * (q - p)))
        (a := 0) (b := 1) 1
      simpa using this
    have hcont2 : ContinuousOn (fun x => log (p + (1 - x) * (q - p))) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact ContinuousOn.log (by fun_prop) fun x hx => (affine_pos hp hq (hflip x hx)).ne'
    have h1 : ∫ x in (0 : ℝ)..1, log ((p + x * (q - p)) * (p + (1 - x) * (q - p))) =
        ∫ x in (0 : ℝ)..1, (log (p + x * (q - p)) + log (p + (1 - x) * (q - p))) :=
      intervalIntegral.integral_congr fun x hx => by
        rw [Set.uIcc_of_le zero_le_one] at hx
        exact log_mul (affine_pos hp hq hx).ne' (affine_pos hp hq (hflip x hx)).ne'
    rw [h1, intervalIntegral.integral_add (intervalIntegrable_log_affine hp hq zero_le_one le_rfl)
      hcont2.intervalIntegrable, hrefl]
    ring
  have hG : 2 * G a b c d 1 =
      ∫ x in (0 : ℝ)..1, (log ((d + x * (c - d)) * (d + (1 - x) * (c - d))) -
        log ((b + x * (a - b)) * (b + (1 - x) * (a - b)))) := by
    have hsplit : G a b c d 1 = (∫ x in (0 : ℝ)..1, log (d + x * (c - d))) -
        ∫ x in (0 : ℝ)..1, log (b + x * (a - b)) :=
      intervalIntegral.integral_sub (intervalIntegrable_log_affine hd hc zero_le_one le_rfl)
        (intervalIntegrable_log_affine hb ha zero_le_one le_rfl)
    have hcB : ContinuousOn (fun x => log ((d + x * (c - d)) * (d + (1 - x) * (c - d))))
        (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact ContinuousOn.log (by fun_prop) fun x hx =>
        (mul_pos (affine_pos hd hc hx) (affine_pos hd hc (hflip x hx))).ne'
    have hcA : ContinuousOn (fun x => log ((b + x * (a - b)) * (b + (1 - x) * (a - b))))
        (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact ContinuousOn.log (by fun_prop) fun x hx =>
        (mul_pos (affine_pos hb ha hx) (affine_pos hb ha (hflip x hx))).ne'
    rw [hsplit, intervalIntegral.integral_sub hcB.intervalIntegrable hcA.intervalIntegrable,
      ← hsym d c hd hc, ← hsym b a hb ha]
    ring
  -- the pointwise comparison
  have hdiff : ∀ x : ℝ, (d + x * (c - d)) * (d + (1 - x) * (c - d)) -
      (b + x * (a - b)) * (b + (1 - x) * (a - b)) =
        ((a - b) ^ 2 - (c - d) ^ 2) * (x - 1 / 2) ^ 2 := by
    intro x
    have hd' : d = a + b - c := by linarith
    subst hd'
    ring
  have hposA : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < (b + x * (a - b)) * (b + (1 - x) * (a - b)) :=
    fun x hx => mul_pos (affine_pos hb ha hx) (affine_pos hb ha (hflip x hx))
  have hposB : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < (d + x * (c - d)) * (d + (1 - x) * (c - d)) :=
    fun x hx => mul_pos (affine_pos hd hc hx) (affine_pos hd hc (hflip x hx))
  have hcA : ContinuousOn (fun x => log ((b + x * (a - b)) * (b + (1 - x) * (a - b))))
      (Set.Icc 0 1) := ContinuousOn.log (by fun_prop) fun x hx => (hposA x hx).ne'
  have hcB : ContinuousOn (fun x => log ((d + x * (c - d)) * (d + (1 - x) * (c - d))))
      (Set.Icc 0 1) := ContinuousOn.log (by fun_prop) fun x hx => (hposB x hx).ne'
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hcA' : ContinuousOn (fun x => log ((b + x * (a - b)) * (b + (1 - x) * (a - b))))
      (Set.uIcc 0 1) := by rw [Set.uIcc_of_le zero_le_one]; exact hcA
  have hcB' : ContinuousOn (fun x => log ((d + x * (c - d)) * (d + (1 - x) * (c - d))))
      (Set.uIcc 0 1) := by rw [Set.uIcc_of_le zero_le_one]; exact hcB
  rw [intervalIntegral.integral_sub hcB'.intervalIntegrable hcA'.intervalIntegrable] at hG
  refine ⟨fun hlt => ?_, fun hlt => ?_, fun heq => ?_⟩
  · have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one hcA hcB
      (fun x hx => log_le_log (hposA x (Set.Ioc_subset_Icc_self hx))
        (by nlinarith [hdiff x, sq_nonneg (x - 1 / 2)]))
      ⟨0, h0, log_lt_log (hposA 0 h0) (by nlinarith [hdiff 0])⟩
    linarith
  · have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one hcB hcA
      (fun x hx => log_le_log (hposB x (Set.Ioc_subset_Icc_self hx))
        (by nlinarith [hdiff x, sq_nonneg (x - 1 / 2)]))
      ⟨0, h0, log_lt_log (hposB 0 h0) (by nlinarith [hdiff 0])⟩
    linarith
  · have hzero : ∫ x in (0 : ℝ)..1, log ((d + x * (c - d)) * (d + (1 - x) * (c - d))) =
        ∫ x in (0 : ℝ)..1, log ((b + x * (a - b)) * (b + (1 - x) * (a - b))) :=
      intervalIntegral.integral_congr fun x _ => by
        have := hdiff x
        rw [heq, sub_self, zero_mul, sub_eq_zero] at this
        simp only [this]
    linarith

/-! ### The Nw limit -/

-- For `w > 0`, the weak-selection payoffs `1 + w x` keep the order of the payoffs.
private theorem weak_lt_iff {w x y : ℝ} (hw : 0 < w) : 1 + w * x < 1 + w * y ↔ x < y := by
  constructor <;> intro h <;> nlinarith

private theorem weak_le_iff {w x y : ℝ} (hw : 0 < w) : 1 + w * x ≤ 1 + w * y ↔ x ≤ y := by
  constructor <;> intro h <;> nlinarith

private theorem weak_eq_iff {w x y : ℝ} (hw : 0 < w) : 1 + w * x = 1 + w * y ↔ x = y := by
  constructor
  · intro h
    have : w * x = w * y := by linarith
    exact mul_left_cancel₀ hw.ne' this
  · rintro rfl
    rfl

-- For `a + b = c + d`, the sign of `I(w)` is that of `(a - c) (c - b)`, for every `w > 0` with
-- positive weak-selection payoffs.
private theorem G_weak_sign_of_add_eq {a b c d w : ℝ} (hw : 0 < w)
    (hp : 0 < 1 + w * a ∧ 0 < 1 + w * b ∧ 0 < 1 + w * c ∧ 0 < 1 + w * d)
    (hsum : a + b = c + d) :
    (0 < (a - c) * (c - b) → 0 < G (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1) ∧
      ((a - c) * (c - b) < 0 → G (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 < 0) ∧
      ((a - c) * (c - b) = 0 → G (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 = 0) := by
  have hsum' : (1 + w * a) + (1 + w * b) = (1 + w * c) + (1 + w * d) := by
    linear_combination w * hsum
  obtain ⟨h1, h2, h3⟩ := G_one_sign_of_add_eq hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hsum'
  have key : ((1 + w * a) - (1 + w * b)) ^ 2 - ((1 + w * c) - (1 + w * d)) ^ 2 =
      4 * w ^ 2 * ((a - c) * (c - b)) := by
    have hd : d = a + b - c := by linarith
    subst hd
    ring
  have hw2 : 0 < 4 * w ^ 2 := by positivity
  refine ⟨fun h => h1 (by nlinarith), fun h => h2 (by nlinarith), fun h => h3 (by nlinarith)⟩

-- An Nw expansion from the limits `L₀ w` of `ρ_A(N, w)` as `N → ∞`, for all small `w > 0`.
private theorem asympNW_of_tendsto {a b c d : ℝ} {g L₀ : ℝ → ℝ}
    (hlim : ∀ᶠ w in 𝓝[>] (0 : ℝ), Tendsto
      (fun N => fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1) atTop
      (𝓝 (L₀ w)))
    (hL : Tendsto (fun w => (L₀ w - g w) / w) (𝓝[>] 0) (𝓝 0)) :
    AsympNW (fun N w => fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1)
      (fun _ w => g w) := by
  refine ⟨fun N w => (fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1 - g w) / w,
    fun N w hw => ?_, fun w => (L₀ w - g w) / w, ?_, hL⟩
  · field_simp
    ring
  · filter_upwards [hlim] with w hw
    exact (hw.sub_const (g w)).div_const w

private theorem eventually_weak (a b c d : ℝ) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), 0 < w ∧
      (0 < 1 + w * a ∧ 0 < 1 + w * b ∧ 0 < 1 + w * c ∧ 0 < 1 + w * d) := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_weak_pos a b c d)] with w hw0 hw
  exact ⟨hw0, hw⟩

-- `r / (1 + w b) → r` as `w → 0⁺`.
private theorem tendsto_div_one_add (r b : ℝ) :
    Tendsto (fun w : ℝ => r / (1 + w * b)) (𝓝[>] 0) (𝓝 r) := by
  have : Tendsto (fun w : ℝ => r / (1 + w * b)) (𝓝 0) (𝓝 (r / (1 + 0 * b))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_id.mul_const b)) (by simp)
  simp only [zero_mul, add_zero, div_one] at this
  exact this.mono_left nhdsWithin_le_nhds

-- **Corollary 5, first case.** `ρ_A ∼ (b - d) w + o(w)` in the Nw limit when `b > d` and either
-- `a + b > c + d`, or `a + b = c + d` and `c > b`.
private theorem asympNW_first (a b c d : ℝ) (hbd : d < b)
    (h : c + d < a + b ∨ (a + b = c + d ∧ b < c)) :
    AsympNW (fun N w => fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1)
      (fun _ w => (b - d) * w) := by
  have hGneg : ∀ᶠ w in 𝓝[>] (0 : ℝ), G (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 < 0 := by
    rcases h with h | ⟨hsum, hbc⟩
    · exact eventually_G_weak_neg a b c d h
    · filter_upwards [eventually_weak a b c d] with w ⟨hw0, hw⟩
      exact (G_weak_sign_of_add_eq hw0 hw hsum).2.1 (mul_neg_of_neg_of_pos (by linarith)
        (by linarith))
  refine asympNW_of_tendsto (L₀ := fun w => (b - d) * w / (1 + w * b)) ?_ ?_
  · filter_upwards [hGneg, eventually_weak a b c d] with w hG ⟨hw0, hw⟩
    have := (largePopulation_G hw.1 hw.2.1 hw.2.2.1 hw.2.2.2).2.2
      ((weak_lt_iff hw0).2 hbd) (Or.inr hG)
    convert this using 2
    ring
  · have hlim := (tendsto_div_one_add (b - d) b).sub_const (b - d)
    rw [sub_self] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_weak a b c d] with w ⟨hw0, hw⟩
    field_simp

-- **Corollary 5, second case.** `ρ_A ∼ (b - d)/2 · w + o(w)` in the Nw limit when `b > d`,
-- `a + b = c + d` and `b = c`.
private theorem asympNW_second (a b c d : ℝ) (hbd : d < b) (hsum : a + b = c + d) (hbc : b = c) :
    AsympNW (fun N w => fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1)
      (fun _ w => (b - d) / 2 * w) := by
  subst c
  have hda : d = a := by linarith
  subst d
  refine asympNW_of_tendsto (L₀ := fun w => (b - a) * w / (2 * (1 + w * b))) ?_ ?_
  · filter_upwards [eventually_weak a b b a] with w ⟨hw0, hw⟩
    have hG : G (1 + w * a) (1 + w * b) (1 + w * b) (1 + w * a) 1 = 0 :=
      (G_weak_sign_of_add_eq hw0 hw (by ring)).2.2 (by ring)
    have hab : a < b := hbd
    have := (largePopulation_G hw.1 hw.2.1 hw.2.2.1 hw.2.2.2).2.1
      ((weak_lt_iff hw0).2 hab) ((weak_lt_iff hw0).2 hab) hG
    convert this using 2
    have hsq : √((1 + w * a) * (1 + w * b) / ((1 + w * b) * (1 + w * a))) = 1 := by
      rw [mul_comm (1 + w * b) (1 + w * a), div_self (mul_pos hw.1 hw.2.1).ne']
      exact sqrt_one
    rw [hsq]
    have h1 : (0 : ℝ) < b - a := by linarith
    have h2 : 0 < w * (b - a) := mul_pos hw0 h1
    field_simp
    ring
  · have hlim := (tendsto_div_one_add ((b - a) / 2) b).sub_const ((b - a) / 2)
    rw [sub_self] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_weak a b b a] with w ⟨hw0, hw⟩
    field_simp

-- **Corollary 5, third case.** `ρ_A = o(w)` in the Nw limit when `b ≤ d`, or `a + b < c + d`,
-- or `a + b = c + d` and `c < b`.
private theorem asympNW_third (a b c d : ℝ)
    (h : b ≤ d ∨ a + b < c + d ∨ (a + b = c + d ∧ c < b)) :
    AsympNW (fun N w => fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1)
      (fun _ _ => 0) := by
  have hcase : ∀ᶠ w in 𝓝[>] (0 : ℝ), 1 + w * b ≤ 1 + w * d ∨
      (1 + w * d < 1 + w * b ∧ 1 + w * a < 1 + w * c ∧
        0 < G (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1) := by
    rcases le_or_gt b d with hbd | hbd
    · filter_upwards [eventually_weak a b c d] with w ⟨hw0, hw⟩
      exact Or.inl ((weak_le_iff hw0).2 hbd)
    · rcases h with h | h | ⟨hsum, hcb⟩
      · exact absurd h (not_le.2 hbd)
      · filter_upwards [eventually_G_weak_pos a b c d h, eventually_weak a b c d]
          with w hG ⟨hw0, hw⟩
        exact Or.inr ⟨(weak_lt_iff hw0).2 hbd, (weak_lt_iff hw0).2 (by linarith), hG⟩
      · filter_upwards [eventually_weak a b c d] with w ⟨hw0, hw⟩
        exact Or.inr ⟨(weak_lt_iff hw0).2 hbd, (weak_lt_iff hw0).2 (by linarith),
          (G_weak_sign_of_add_eq hw0 hw hsum).1 (mul_pos_of_neg_of_neg (by linarith)
            (by linarith))⟩
  refine asympNW_of_tendsto (g := fun _ => 0) (L₀ := fun _ => 0) ?_ (by simp)
  filter_upwards [hcase, eventually_weak a b c d] with w hc ⟨hw0, hw⟩
  exact (largePopulation_G hw.1 hw.2.1 hw.2.2.1 hw.2.2.2).1 hc

private theorem not_holdsNW_of' {S : ℕ → ℝ → Prop}
    (h : ∀ᶠ w in 𝓝[>] (0 : ℝ), ¬ ∀ᶠ N in atTop, S N w) : ¬ HoldsNW S := by
  rw [holdsNW_iff]
  intro hS
  obtain ⟨w, h1, h2⟩ := (hS.and h).exists
  exact h2 h1

-- **Corollary 7, corrected.** `ρ_A > 1/N` in the Nw limit iff `b > d` and either `a + b > c + d`
-- or `a + b = c + d` with `b ≤ c`; or `b = d` and `a > c`; or `b = d`, `a = c` and `b > c`.
private theorem holdsNW_inv_lt_iff (a b c d : ℝ) :
    HoldsNW (fun N w => 1 / (N : ℝ) <
        fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1) ↔
      ((d < b ∧ (c + d < a + b ∨ (a + b = c + d ∧ b ≤ c))) ∨ (b = d ∧ c < a) ∨
        (b = d ∧ a = c ∧ c < b)) := by
  -- Theorem 6 at the weak-selection payoffs
  have hT6 : ∀ w : ℝ, 0 < w → (0 < 1 + w * a ∧ 0 < 1 + w * b ∧ 0 < 1 + w * c ∧ 0 < 1 + w * d) →
      ((∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) <
          fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1) ↔
        ((d < b ∧ c ≤ a) ∨
          (d < b ∧ a < c ∧ G (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 ≤ 0) ∨
          (b = d ∧ c < a) ∨ (b = d ∧ a = c ∧ c < b))) := fun w hw0 hw => by
    rw [eventually_inv_lt_fixation_iff hw.1 hw.2.1 hw.2.2.1 hw.2.2.2]
    simp only [weak_lt_iff hw0, weak_le_iff hw0, weak_eq_iff hw0]
  constructor
  · intro hS
    by_contra hnot
    refine not_holdsNW_of' ?_ hS
    push Not at hnot
    obtain ⟨n1, n2, n3⟩ := hnot
    rcases lt_trichotomy (a + b) (c + d) with hlt | heq | hgt
    · filter_upwards [eventually_G_weak_pos a b c d hlt, eventually_weak a b c d]
        with w hG ⟨hw0, hw⟩
      rw [hT6 w hw0 hw]
      rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · linarith
      · linarith
      · exact absurd h2 (not_lt.2 (n2 h1))
      · exact absurd h3 (not_lt.2 (n3 h1 h2))
    · filter_upwards [eventually_weak a b c d] with w ⟨hw0, hw⟩
      rw [hT6 w hw0 hw]
      rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · linarith
      · have hcb : c < b := (n1 h1).2 heq
        have := (G_weak_sign_of_add_eq hw0 hw heq).1 (mul_pos_of_neg_of_neg (by linarith)
          (by linarith))
        linarith
      · exact absurd h2 (not_lt.2 (n2 h1))
      · exact absurd h3 (not_lt.2 (n3 h1 h2))
    · filter_upwards [eventually_weak a b c d] with w ⟨hw0, hw⟩
      rw [hT6 w hw0 hw]
      rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact absurd (n1 h1).1 (not_le.2 hgt)
      · exact absurd (n1 h1).1 (not_le.2 hgt)
      · exact absurd h2 (not_lt.2 (n2 h1))
      · exact absurd h3 (not_lt.2 (n3 h1 h2))
  · intro hP
    rw [holdsNW_iff]
    rcases hP with ⟨hbd, hgt | ⟨heq, hbc⟩⟩ | ⟨hbd, hca⟩ | ⟨hbd, hac, hcb⟩
    · filter_upwards [eventually_G_weak_neg a b c d hgt, eventually_weak a b c d]
        with w hG ⟨hw0, hw⟩
      rw [hT6 w hw0 hw]
      rcases le_or_gt c a with hca | hac
      · exact Or.inl ⟨hbd, hca⟩
      · exact Or.inr (Or.inl ⟨hbd, hac, hG.le⟩)
    · filter_upwards [eventually_weak a b c d] with w ⟨hw0, hw⟩
      rw [hT6 w hw0 hw]
      have hac : a < c := by linarith
      refine Or.inr (Or.inl ⟨hbd, hac, ?_⟩)
      rcases hbc.lt_or_eq with hbc | hbc
      · exact ((G_weak_sign_of_add_eq hw0 hw heq).2.1
          (mul_neg_of_neg_of_pos (by linarith) (by linarith))).le
      · exact ((G_weak_sign_of_add_eq hw0 hw heq).2.2 (by rw [hbc]; ring)).le
    · filter_upwards [eventually_weak a b c d] with w ⟨hw0, hw⟩
      rw [hT6 w hw0 hw]
      exact Or.inr (Or.inr (Or.inl ⟨hbd, hca⟩))
    · filter_upwards [eventually_weak a b c d] with w ⟨hw0, hw⟩
      rw [hT6 w hw0 hw]
      exact Or.inr (Or.inr (Or.inr ⟨hbd, hac, hcb⟩))

-- **Corollary 9, corrected.** `ρ_A > ρ_B` in the Nw limit iff `a + b > c + d`, or
-- `a + b = c + d` and either `(c - a) (c - b) > 0` or `a = c < b`.
private theorem holdsNW_rhoB_lt_iff (a b c d : ℝ) :
    HoldsNW (fun N w =>
        1 - fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 (N - 1) <
          fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1) ↔
      (c + d < a + b ∨ (a + b = c + d ∧ (0 < (c - a) * (c - b) ∨ (a = c ∧ c < b)))) := by
  have hT8 : ∀ w : ℝ, 0 < w →
      (0 < 1 + w * a ∧ 0 < 1 + w * b ∧ 0 < 1 + w * c ∧ 0 < 1 + w * d) →
      ((∀ᶠ N : ℕ in atTop,
          1 - fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 (N - 1) <
            fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1) ↔
        (G (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 < 0 ∨
          (G (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 = 0 ∧
            (1 + w * a) * (1 + w * c) < (1 + w * b) * (1 + w * d)))) :=
    fun w _ hw => eventually_rhoB_lt_rhoA_iff hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
  have hflip : ∀ x y : ℝ, (a - c) * (c - b) = -((c - a) * (c - b)) := fun _ _ => by ring
  constructor
  · intro hS
    by_contra hnot
    refine not_holdsNW_of' ?_ hS
    push Not at hnot
    obtain ⟨n1, n2⟩ := hnot
    rcases n1.lt_or_eq with hlt | heq
    · filter_upwards [eventually_G_weak_pos a b c d hlt, eventually_weak a b c d]
        with w hG ⟨hw0, hw⟩
      rw [hT8 w hw0 hw]
      rintro (h | ⟨h, -⟩) <;> linarith
    · obtain ⟨n2a, n2b⟩ := n2 heq
      filter_upwards [eventually_weak a b c d] with w ⟨hw0, hw⟩
      rw [hT8 w hw0 hw]
      rcases n2a.lt_or_eq with hneg | hzero
      · have hG := (G_weak_sign_of_add_eq hw0 hw heq).1 (by linarith [hflip 0 0])
        rintro (h | ⟨h, -⟩) <;> linarith
      · rcases mul_eq_zero.1 hzero with hca | hcb
        · have hac : a = c := by linarith
          have hbc : b ≤ c := n2b hac
          have hbd : b = d := by linarith
          rintro (h | ⟨-, h⟩)
          · have := (G_weak_sign_of_add_eq hw0 hw heq).2.2 (by rw [hac]; ring)
            linarith
          · rw [← hac, ← hbd] at h
            have hle : 1 + w * b ≤ 1 + w * a := (weak_le_iff hw0).2 (by linarith)
            nlinarith [mul_le_mul hle hle hw.2.1.le hw.1.le]
        · have hcb' : c = b := by linarith
          have had : a = d := by linarith
          rintro (h | ⟨-, h⟩)
          · have := (G_weak_sign_of_add_eq hw0 hw heq).2.2 (by rw [hcb']; ring)
            linarith
          · rw [hcb', ← had] at h
            linarith [mul_comm (1 + w * a) (1 + w * b)]
  · rintro (hgt | ⟨heq, hpos | ⟨hac, hcb⟩⟩)
    · rw [holdsNW_iff]
      filter_upwards [eventually_G_weak_neg a b c d hgt, eventually_weak a b c d]
        with w hG ⟨hw0, hw⟩
      exact (hT8 w hw0 hw).2 (Or.inl hG)
    · rw [holdsNW_iff]
      filter_upwards [eventually_weak a b c d] with w ⟨hw0, hw⟩
      exact (hT8 w hw0 hw).2
        (Or.inl ((G_weak_sign_of_add_eq hw0 hw heq).2.1 (by linarith [hflip 0 0])))
    · rw [holdsNW_iff]
      have hbd : b = d := by linarith
      filter_upwards [eventually_weak a b c d] with w ⟨hw0, hw⟩
      refine (hT8 w hw0 hw).2 (Or.inr ⟨(G_weak_sign_of_add_eq hw0 hw heq).2.2
        (by rw [hac]; ring), ?_⟩)
      rw [← hac, ← hbd]
      have h1 : 1 + w * a < 1 + w * b := (weak_lt_iff hw0).2 (by linarith)
      nlinarith [hw.1]

/-! ### The page -/

/-- **Weak-selection and large-population limits in the two-strategy Moran game.** In the Moran
process with `N` individuals of types `A` and `B` and payoff matrix `!![a, b; c, d]`, the fitnesses
with `i` individuals of type `A` are `f_A(i) = (a (i-1) + b (N-i)) / (N-1)` and
`f_B(i) = (c i + d (N-i-1)) / (N-1)` (`MoranGameGraphShapes.fitA` and `fitB` with selection
parameter `1`). Write `ρ_A = fixation N a b c d 1 1` and `ρ_B = 1 - fixation N a b c d 1 (N - 1)`;
for `N ≥ 2` and positive payoffs these are the fixation probabilities of a single `A` and of a
single `B` (`MoranGameGraphShapes.moranGame_fixation_graph_shapes`). Under weak selection each
payoff `x` is replaced by `1 + w x`, giving `ρ_A(N, w)` and `ρ_B(N, w)`. Write `HoldsWN` and
`HoldsNW` for statements true in the wN and in the Nw limit, and `AsympWN f g` and `AsympNW f g`
for `f ∼ g + o(w)` in the wN and in the Nw limit, with `w → 0` through `w > 0`. Then, in the
order of the conjuncts:

1. For all real payoffs, in the wN limit: `ρ_A ∼ 1/N + (w/6)(a + 2b - c - 2d) + o(w)`;
   `ρ_A > 1/N` iff `a + 2b > c + 2d`, or `a + 2b = c + 2d` and `b > c`; and `ρ_A > ρ_B` iff
   `a + b > c + d`, or `a + b = c + d` and `b > c`.
2. For positive payoffs, with `I = ∫_0^1 log ((d + x (c - d)) / (b + x (a - b))) dx`, as
   `N → ∞`: `ρ_A → 0` if `b ≤ d`, or `b > d`, `a < c` and `I > 0`;
   `ρ_A → (b - d)(c - a) / (b (c - a) + c (b - d) √(a c / (b d)))` if `b > d`, `a < c` and `I = 0`;
   and `ρ_A → (b - d) / b` if `b > d` and either `a ≥ c` or `I < 0`.
3. For all real payoffs, in the Nw limit: `ρ_A ∼ (b - d) w + o(w)` if `b > d` and either
   `a + b > c + d`, or `a + b = c + d` and `c > b`; `ρ_A ∼ ((b - d)/2) w + o(w)` if `b > d`,
   `a + b = c + d` and `b = c`; `ρ_A ∼ 0 + o(w)` if `b ≤ d`, or `a + b < c + d`, or
   `a + b = c + d` and `c < b`; `ρ_A > 1/N` iff `b > d` and either `a + b > c + d` or
   `a + b = c + d` with `b ≤ c`, or `b = d` and `a > c`, or `b = d`, `a = c` and `b > c`; and
   `ρ_A > ρ_B` iff `a + b > c + d`, or `a + b = c + d` and either `(c - a)(c - b) > 0` or
   `a = c < b`.

Source: C. Sample and B. Allen, "The limits of weak selection and large population size in
evolutionary game theory", arXiv:1610.07081v1 (2016), Definitions 1–4, Theorems 1–4, 6 and 8 and
Corollaries 5, 7 and 9. Item 1 is Theorems 1–3 and item 2 is Theorem 4. Outside the case
`a + b = c + d`, item 3 is Corollaries 5, 7 and 9. In that case those corollaries take the integral
`I` of the payoffs `1 + w x` to be `0`; for `w > 0` it is `0` only when `a = c` or `b = c`, and
otherwise has the sign of `(a - c)(c - b)`. Item 3 states the conditions that follow, derived here
from Theorems 4, 6 and 8. -/
theorem moranGame_weakSelection_largePopulation (a b c d : ℝ) :
    AsympWN (fun N w => fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1)
        (fun N w => 1 / N + w / 6 * (a + 2 * b - c - 2 * d)) ∧
      (HoldsWN (fun N w => 1 / (N : ℝ) <
          fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1) ↔
        c + 2 * d < a + 2 * b ∨ (a + 2 * b = c + 2 * d ∧ c < b)) ∧
      (HoldsWN (fun N w =>
          1 - fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 (N - 1) <
            fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1) ↔
        c + d < a + b ∨ (a + b = c + d ∧ c < b)) ∧
      (0 < a → 0 < b → 0 < c → 0 < d →
        ((b ≤ d ∨ (d < b ∧ a < c ∧
            0 < ∫ x in (0 : ℝ)..1, log ((d + x * (c - d)) / (b + x * (a - b))))) →
          Tendsto (fun N => fixation N a b c d 1 1) atTop (𝓝 0)) ∧
        (d < b → a < c → ∫ x in (0 : ℝ)..1, log ((d + x * (c - d)) / (b + x * (a - b))) = 0 →
          Tendsto (fun N => fixation N a b c d 1 1) atTop
            (𝓝 ((b - d) * (c - a) / (b * (c - a) + c * (b - d) * √(a * c / (b * d)))))) ∧
        (d < b → (c ≤ a ∨ ∫ x in (0 : ℝ)..1, log ((d + x * (c - d)) / (b + x * (a - b))) < 0) →
          Tendsto (fun N => fixation N a b c d 1 1) atTop (𝓝 ((b - d) / b)))) ∧
      (d < b → (c + d < a + b ∨ (a + b = c + d ∧ b < c)) →
        AsympNW (fun N w => fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1)
          (fun _ w => (b - d) * w)) ∧
      (d < b → a + b = c + d → b = c →
        AsympNW (fun N w => fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1)
          (fun _ w => (b - d) / 2 * w)) ∧
      ((b ≤ d ∨ a + b < c + d ∨ (a + b = c + d ∧ c < b)) →
        AsympNW (fun N w => fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1)
          (fun _ _ => 0)) ∧
      (HoldsNW (fun N w => 1 / (N : ℝ) <
          fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1) ↔
        (d < b ∧ (c + d < a + b ∨ (a + b = c + d ∧ b ≤ c))) ∨ (b = d ∧ c < a) ∨
          (b = d ∧ a = c ∧ c < b)) ∧
      (HoldsNW (fun N w =>
          1 - fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 (N - 1) <
            fixation N (1 + w * a) (1 + w * b) (1 + w * c) (1 + w * d) 1 1) ↔
        c + d < a + b ∨ (a + b = c + d ∧ (0 < (c - a) * (c - b) ∨ (a = c ∧ c < b)))) := by
  refine ⟨asympWN_fixation a b c d, holdsWN_inv_lt_iff a b c d, holdsWN_rhoB_lt_iff a b c d,
    fun ha hb hc hd => ?_, fun hbd h => asympNW_first a b c d hbd h,
    fun hbd hsum hbc => asympNW_second a b c d hbd hsum hbc, asympNW_third a b c d,
    holdsNW_inv_lt_iff a b c d, holdsNW_rhoB_lt_iff a b c d⟩
  rw [integral_log_div_eq_G ha hb hc hd]
  exact largePopulation_G ha hb hc hd

end Domains.Biology.Ecology.MoranGameOrderOfLimits
