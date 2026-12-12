/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import MathlibExt.Analysis.Calculus.DerivSignNearPoint
import MathlibExt.Probability.FiniteMarkovChainConvergence
import MathlibExt.Probability.StationaryDistributionDerivative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The sigma rule for strategy selection under weak selection

Two strategies `A` and `B` play a game with payoffs `R` (`A` against `A`), `S` (`A` against
`B`), `T` (`B` against `A`) and `P` (`B` against `B`) in a population with a finite set `Ω` of
states. In state `i` the frequency of `A` is `x i`, and a bijection `ρ` of the states relabels the
two strategies: `x (ρ i) = 1 - x i`. Payoffs are linear in `R, S, T, P` with no constant term and
fitness is `1 + w · payoff`, so the transition matrix at selection intensity `w` is
`Q (wR, wS, wT, wP)` for a map `Q` from `ℝ⁴` to the square matrices indexed by `Ω`. The average
frequency of `A` in a stationary distribution `κ_w` of that matrix is `⟨x⟩ = κ_w ⬝ᵥ x`.

## Main results

* `Domains.Biology.Ecology.StructuredPopulationSigmaRule.exists_sigma_rule`: if `Q` is row
  stochastic near `0`, its entries are differentiable at `0`, relabelling together with
  `R ↔ P`, `S ↔ T` is a symmetry of `Q`, the neutral matrix `Q 0` has exactly one stationary
  distribution, and in the game `R = T = P = 0`, `S = 1` the derivative of `⟨x⟩` at `w = 0` is
  nonnegative, then there are `k` and `k' ≥ 0`, independent of `R, S, T, P`, such that the
  derivative of `⟨x⟩` at `w = 0` is `k (R - P) + k' (S - T)` for every game; a structure
  coefficient `σ ∈ ℝ ∪ {∞}` with "derivative positive `↔ σ R + S > T + σ P`" exists if and only if
  `k > 0` or `k' > 0`.

## Implementation notes

* "`A` is favoured under weak selection" is read, as in Tarnita et al. (Eq. (12)), as a positive
  derivative of `⟨x⟩` at `w = 0`; the theorem also gives `⟨x⟩ > 1/2` for small `w > 0` when the
  derivative is positive and `⟨x⟩ < 1/2` when it is negative. When the derivative vanishes,
  higher orders decide, so "`⟨x⟩ > 1/2` for all small `w > 0`" is not a linear condition in
  general. Hypothesis (iii), "`A` is not disfavoured in the game `R = T = P = 0`, `S = 1`", is
  read in the same first-order sense.
* Tarnita et al. assume that the transition probabilities, as functions `P_ij(wa, wb, wc, wd)`,
  are infinitely differentiable at `w = 0`, with Taylor expansions in the four arguments; the
  theorem asks only that each entry of `Q` be differentiable at `0` as a function on `ℝ⁴`.
  Differentiability in `w` for each fixed game would not make the first-order term linear in
  the payoffs. Tarnita et al. assume the chain primitive (mutation); the theorem asks only that
  the neutral chain have exactly one stationary distribution.
* Tarnita et al. conclude that `A` is favoured if and only if `σ a + b > c + σ d`, with `σ = ∞`
  meaning `a > d`, from `k' ≥ 0`. When `k' = 0` the condition is `k (a - d) > 0`, which is
  `a > d` only for `k > 0`: for `k < 0` it is `a < d`, and for `k = 0` `A` is favoured in no game.
  The theorem's last clause states exactly when a structure coefficient exists.
* The proof follows Tarnita et al.'s structure with an explicit first-order term. The neutral
  chain has a unique stationary distribution `κ₀`; a solution `h` of the Poisson equation
  `h - Q 0 h = x - κ₀ ⬝ᵥ x` gives the derivative of `⟨x⟩` along every family of stationary
  distributions as `κ₀ ⬝ᵥ (Q' h)`, where `Q'` is the derivative of the transition matrix in `w`
  (`MathlibExt.Probability.hasDerivAt_dotProduct_stationary`). This is linear in `(R, S, T, P)`.
  Relabelling a family of stationary distributions gives one for the game `(P, T, S, R)` and
  replaces `⟨x⟩` by `1 - ⟨x⟩`, so the coefficients of `P` and `T` are minus those of `R` and `S`.

## References

* C. E. Tarnita, H. Ohtsuki, T. Antal, F. Fu and M. A. Nowak, *Strategy selection in structured
  populations*, J. Theor. Biol. 259 (2009) 570–581, numbering of the PubMed Central author
  manuscript PMC2710410 (the version read): Section 2 (the model, Assumptions (i)–(iii), the
  Theorem and Eq. (5)), Section 3 (Eqs. (6)–(16)) and Appendix B.
* M. A. Nowak, C. E. Tarnita and T. Antal, *Evolutionary dynamics in structured populations*,
  Philos. Trans. R. Soc. B 365 (2010) 19–30, read in the PubMed Central full text
  (PMC2842709): §3, Eq. (3.1).
-/

@[expose] public section

open Filter Topology Matrix

namespace Domains.Biology.Ecology.StructuredPopulationSigmaRule

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

private theorem smul_vec_four (w R S T P : ℝ) :
    (w • ![R, S, T, P] : Fin 4 → ℝ) = ![w * R, w * S, w * T, w * P] := by
  ext m
  fin_cases m <;> simp

/-- **Structure coefficient of a two-strategy game under weak selection.** Let `Ω` be a finite set
of states, `x i` the frequency of strategy `A` in state `i`, and `ρ` a bijection of `Ω` with
`x (ρ i) = 1 - x i`. For payoffs `R, S, T, P` and selection intensity `w`, the transition matrix
is `Q (wR, wS, wT, wP)`, where `Q` maps `ℝ⁴` to the square matrices indexed by `Ω`. Assume that
`Q v` is row stochastic for `v` near `0`, that each entry of `Q` is differentiable at `0`, that
`Q (P, T, S, R) (ρ i) (ρ j) = Q (R, S, T, P) i j` for all reals `R, S, T, P` and states `i, j`,
that `Q 0` has exactly one stationary distribution, and that for every family `κ_w` of
stationary distributions of `Q (0, w, 0, 0)` near `w = 0`, every derivative of `κ_w ⬝ᵥ x` at
`w = 0` is nonnegative. Then there are reals `k` and `k' ≥ 0` such that:
1. for all `R, S, T, P` and every family `κ_w` of stationary distributions of
   `Q (wR, wS, wT, wP)` near `w = 0`, `w ↦ κ_w ⬝ᵥ x` has derivative `k (R - P) + k' (S - T)` at
   `w = 0`; if this derivative is positive, then `κ_w ⬝ᵥ x > 1/2` for all small `w > 0`, and if it
   is negative, then `κ_w ⬝ᵥ x < 1/2` for all small `w > 0`;
2. there is `σ ∈ ℝ` with `k (R - P) + k' (S - T) > 0 ↔ σ R + S > T + σ P` for all `R, S, T, P`,
   or `k (R - P) + k' (S - T) > 0 ↔ R > P` for all `R, S, T, P`, if and only if `k > 0` or
   `k' > 0`.

Tarnita et al. take the transition probabilities `P_ij(wa, wb, wc, wd)` infinitely
differentiable at `w = 0` and the chain primitive, call `A` favoured over `B` under weak
selection when `⟨x⟩` has a positive derivative at `w = 0`, and state that `A` is then favoured
if and only if `σ a + b > c + σ d` for some `σ ∈ ℝ ∪ {∞}` that does not depend on `a, b, c, d`,
where `σ = ∞` means `a > d`. Clause 2 limits this claim to the case `k > 0` or `k' > 0`.

Source: C. E. Tarnita, H. Ohtsuki, T. Antal, F. Fu and M. A. Nowak, J. Theor. Biol. 259 (2009)
570–581, numbering of the PubMed Central author manuscript PMC2710410 (the version read):
Section 2, the Theorem and Eq. (5), Section 3, Eqs. (6)–(16), and Appendix B. -/
theorem exists_sigma_rule (x : Ω → ℝ) (ρ : Ω ≃ Ω) (hρ : ∀ i, x (ρ i) = 1 - x i)
    (Q : (Fin 4 → ℝ) → Matrix Ω Ω ℝ) (hQ : ∀ᶠ v in 𝓝 0, Q v ∈ rowStochastic ℝ Ω)
    (hdiff : ∀ i j, DifferentiableAt ℝ (fun v => Q v i j) 0)
    (hsymm : ∀ (R S T P : ℝ) (i j : Ω), Q ![P, T, S, R] (ρ i) (ρ j) = Q ![R, S, T, P] i j)
    (hmut : ∃! κ₀ : Ω → ℝ, (∀ i, 0 ≤ κ₀ i) ∧ ∑ i, κ₀ i = 1 ∧ κ₀ ᵥ* Q 0 = κ₀)
    (hiii : ∀ κ : ℝ → Ω → ℝ, (∀ᶠ w in 𝓝 0, (∀ i, 0 ≤ κ w i) ∧ ∑ i, κ w i = 1 ∧
        κ w ᵥ* Q ![0, w, 0, 0] = κ w) → ∀ D, HasDerivAt (fun w => κ w ⬝ᵥ x) D 0 → 0 ≤ D) :
    ∃ k k' : ℝ, 0 ≤ k' ∧
      (∀ (R S T P : ℝ) (κ : ℝ → Ω → ℝ), (∀ᶠ w in 𝓝 0, (∀ i, 0 ≤ κ w i) ∧ ∑ i, κ w i = 1 ∧
          κ w ᵥ* Q ![w * R, w * S, w * T, w * P] = κ w) →
        HasDerivAt (fun w => κ w ⬝ᵥ x) (k * (R - P) + k' * (S - T)) 0 ∧
        (0 < k * (R - P) + k' * (S - T) → ∃ w₀ > 0, ∀ w, 0 < w → w < w₀ → 1 / 2 < κ w ⬝ᵥ x) ∧
        (k * (R - P) + k' * (S - T) < 0 → ∃ w₀ > 0, ∀ w, 0 < w → w < w₀ → κ w ⬝ᵥ x < 1 / 2)) ∧
      (((∃ σ : ℝ, ∀ R S T P : ℝ, (0 < k * (R - P) + k' * (S - T) ↔ T + σ * P < σ * R + S)) ∨
          ∀ R S T P : ℝ, (0 < k * (R - P) + k' * (S - T) ↔ P < R)) ↔ 0 < k ∨ 0 < k') := by
  classical
  obtain ⟨κ₀, ⟨hκ₀0, hκ₀1, hκ₀P⟩, hκ₀u⟩ := hmut
  have huniq0 : ∀ v : Ω → ℝ, (∀ i, 0 ≤ v i) → ∑ i, v i = 1 → v ᵥ* Q 0 = v → v = κ₀ :=
    fun v h0 h1 hP => hκ₀u v ⟨h0, h1, hP⟩
  have hQ0 : Q 0 ∈ rowStochastic ℝ Ω := hQ.self_of_nhds
  have : Nonempty Ω := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp at hκ₀1
  -- A solution of the Poisson equation of the neutral chain.
  obtain ⟨h, hh⟩ := MathlibExt.Probability.exists_sub_mulVec_eq hQ0 ⟨hκ₀1, hκ₀P⟩ huniq0
    (f := x - fun _ => κ₀ ⬝ᵥ x) (by
      rw [dotProduct_sub]
      simp only [dotProduct, ← Finset.sum_mul, hκ₀1, one_mul, sub_self])
  -- The first-order term `κ₀ ⬝ᵥ (Q' h)` of the game `g`.
  let L : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => κ₀ ⬝ᵥ ((Matrix.of fun i j => fderiv ℝ (fun v => Q v i j) 0 g) *ᵥ h)
      map_add' := fun g₁ g₂ => by
        simp only [dotProduct, mulVec, Matrix.of_apply, map_add, add_mul,
          Finset.sum_add_distrib, mul_add]
      map_smul' := fun c g => by
        simp only [dotProduct, mulVec, Matrix.of_apply, map_smul, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring }
  -- Every game has a family of stationary distributions near `w = 0`.
  have hfam : ∀ g : Fin 4 → ℝ, ∃ κ : ℝ → Ω → ℝ, ∀ᶠ w in 𝓝 0,
      (∀ i, 0 ≤ κ w i) ∧ ∑ i, κ w i = 1 ∧ κ w ᵥ* Q (w • g) = κ w := by
    intro g
    have hev : ∀ᶠ w in 𝓝 (0 : ℝ), Q (w • g) ∈ rowStochastic ℝ Ω := by
      have ht : Tendsto (fun w : ℝ => w • g) (𝓝 0) (𝓝 0) :=
        Continuous.tendsto' (continuous_id.smul continuous_const) 0 0 (by simp)
      exact ht.eventually hQ
    refine ⟨fun w => if hw : Q (w • g) ∈ rowStochastic ℝ Ω then
      (MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary hw).choose
      else κ₀, ?_⟩
    filter_upwards [hev] with w hw
    simp only [hw, ↓reduceDIte]
    exact (MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary hw).choose_spec
  -- Along every family of stationary distributions, `⟨x⟩` has derivative `L g` at `w = 0`.
  have hderiv : ∀ (g : Fin 4 → ℝ) (κ : ℝ → Ω → ℝ), (∀ᶠ w in 𝓝 0,
      (∀ i, 0 ≤ κ w i) ∧ ∑ i, κ w i = 1 ∧ κ w ᵥ* Q (w • g) = κ w) →
      κ 0 = κ₀ ∧ HasDerivAt (fun w => κ w ⬝ᵥ x) (L g) 0 := by
    intro g κ hκ
    have hκ0 : κ 0 = κ₀ := by
      obtain ⟨h0, h1, hP⟩ := hκ.self_of_nhds
      exact huniq0 _ h0 h1 (by simpa using hP)
    refine ⟨hκ0, ?_⟩
    have hPd : ∀ i j, HasDerivAt (fun w : ℝ => Q (w • g) i j)
        (fderiv ℝ (fun v => Q v i j) 0 g) (0 : ℝ) := by
      intro i j
      have h1 : HasDerivAt (fun w : ℝ => w • g) g 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const g
      have h2 : HasFDerivAt (fun v => Q v i j) (fderiv ℝ (fun v => Q v i j) 0) ((0 : ℝ) • g) := by
        rw [zero_smul]
        exact (hdiff i j).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) h2 h1
    have hd := MathlibExt.Probability.hasDerivAt_dotProduct_stationary
      (P := fun w : ℝ => Q (w • g)) (P' := Matrix.of fun i j => fderiv ℝ (fun v => Q v i j) 0 g)
      hPd hκ
      (fun v h0 h1 hP => by
        rw [hκ0]
        exact huniq0 v h0 h1 (by simpa using hP))
      (by simpa [hκ0] using hh)
    rw [hκ0] at hd
    exact hd
  -- Relabelling: `L (P, T, S, R) = - L (R, S, T, P)`.
  have hsw : ∀ R S T P : ℝ, L ![P, T, S, R] = -L ![R, S, T, P] := by
    intro R S T P
    obtain ⟨κ, hκ⟩ := hfam ![R, S, T, P]
    set κ' : ℝ → Ω → ℝ := fun w j => κ w (ρ.symm j) with hκ'def
    have hκ' : ∀ᶠ w in 𝓝 0, (∀ i, 0 ≤ κ' w i) ∧ ∑ i, κ' w i = 1 ∧
        κ' w ᵥ* Q (w • ![P, T, S, R]) = κ' w := by
      filter_upwards [hκ] with w ⟨h0, h1, hP⟩
      refine ⟨fun i => h0 _, ?_, ?_⟩
      · rw [← h1]
        exact Equiv.sum_comp ρ.symm (κ w)
      · funext j
        have hj := congrFun hP (ρ.symm j)
        simp only [vecMul, dotProduct, hκ'def] at hj ⊢
        rw [← Equiv.sum_comp ρ]
        simp only [Equiv.symm_apply_apply]
        rw [← hj]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        have hs := hsymm (w * R) (w * S) (w * T) (w * P) i (ρ.symm j)
        rw [Equiv.apply_symm_apply] at hs
        rw [smul_vec_four, smul_vec_four, hs]
    have hd' := (hderiv _ κ' hκ').2
    have hd := (hderiv _ κ hκ).2
    have heq : (fun w => κ' w ⬝ᵥ x) =ᶠ[𝓝 0] fun w => 1 - κ w ⬝ᵥ x := by
      filter_upwards [hκ] with w ⟨h0, h1, hP⟩
      simp only [dotProduct, hκ'def]
      rw [← Equiv.sum_comp ρ]
      simp only [Equiv.symm_apply_apply, hρ, mul_sub, mul_one, Finset.sum_sub_distrib, h1]
    exact hd'.unique ((hd.const_sub 1).congr_of_eventuallyEq heq)
  -- The coefficients.
  set k := L ![1, 0, 0, 0] with hk
  set k' := L ![0, 1, 0, 0] with hk'
  have hk3 : L ![0, 0, 0, 1] = -k := by simpa using hsw 1 0 0 0
  have hk2 : L ![0, 0, 1, 0] = -k' := by simpa using hsw 0 1 0 0
  have hform : ∀ R S T P : ℝ, L ![R, S, T, P] = k * (R - P) + k' * (S - T) := by
    intro R S T P
    have hvec : (![R, S, T, P] : Fin 4 → ℝ) =
        R • ![1, 0, 0, 0] + S • ![0, 1, 0, 0] + T • ![0, 0, 1, 0] + P • ![0, 0, 0, 1] := by
      ext m
      fin_cases m <;> simp
    rw [hvec, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hk2, hk3]
    simp only [smul_eq_mul]
    ring
  -- Hypothesis (iii) gives `k' ≥ 0`.
  have hk'0 : 0 ≤ k' := by
    obtain ⟨κ, hκ⟩ := hfam ![0, 1, 0, 0]
    refine hiii κ ?_ k' (hderiv _ κ hκ).2
    filter_upwards [hκ] with w hw
    have hv : (w • ![0, 1, 0, 0] : Fin 4 → ℝ) = ![0, w, 0, 0] := by
      ext m
      fin_cases m <;> simp
    rwa [hv] at hw
  -- At `w = 0` the average frequency of `A` is `1/2`.
  have hhalf : κ₀ ⬝ᵥ x = 1 / 2 := by
    have hz : (![0, 0, 0, 0] : Fin 4 → ℝ) = 0 := by
      ext m
      fin_cases m <;> rfl
    have hsym0 : (fun j => κ₀ (ρ.symm j)) = κ₀ := by
      refine huniq0 _ (fun i => hκ₀0 _) ?_ ?_
      · rw [← hκ₀1]
        exact Equiv.sum_comp ρ.symm κ₀
      · funext j
        simp only [vecMul, dotProduct]
        rw [← Equiv.sum_comp ρ]
        simp only [Equiv.symm_apply_apply]
        have hj := congrFun hκ₀P (ρ.symm j)
        simp only [vecMul, dotProduct] at hj
        rw [← hj]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hs := hsymm 0 0 0 0 i (ρ.symm j)
        rw [Equiv.apply_symm_apply, hz] at hs
        rw [hs]
    have hx : κ₀ ⬝ᵥ x = 1 - κ₀ ⬝ᵥ x := by
      conv_lhs => rw [← hsym0]
      simp only [dotProduct]
      rw [← Equiv.sum_comp ρ]
      simp only [Equiv.symm_apply_apply, hρ, mul_sub, mul_one, Finset.sum_sub_distrib, hκ₀1]
    linarith
  refine ⟨k, k', hk'0, fun R S T P κ hκ => ?_, ?_⟩
  · have hκg : ∀ᶠ w in 𝓝 0, (∀ i, 0 ≤ κ w i) ∧ ∑ i, κ w i = 1 ∧
        κ w ᵥ* Q (w • ![R, S, T, P]) = κ w := by
      filter_upwards [hκ] with w hw
      rwa [smul_vec_four]
    obtain ⟨hκ0, hd⟩ := hderiv _ κ hκg
    rw [hform] at hd
    have h0 : κ 0 ⬝ᵥ x = 1 / 2 := by rw [hκ0, hhalf]
    refine ⟨hd, fun hpos => ?_, fun hneg => ?_⟩
    · obtain ⟨w₀, hw₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
        (MathlibExt.Analysis.Calculus.eventually_lt_of_hasDerivAt_pos hd hpos).1
      refine ⟨w₀, hw₀, fun w hw hw' => ?_⟩
      have := hsub ⟨hw, hw'⟩
      rw [Set.mem_ofPred_eq, h0] at this
      exact this
    · obtain ⟨w₀, hw₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
        (MathlibExt.Analysis.Calculus.eventually_lt_of_hasDerivAt_neg hd hneg).1
      refine ⟨w₀, hw₀, fun w hw hw' => ?_⟩
      have := hsub ⟨hw, hw'⟩
      rw [Set.mem_ofPred_eq, h0] at this
      exact this
  · constructor
    · rintro (⟨σ, hσ⟩ | hinf)
      · by_contra hcon
        push Not at hcon
        have hz : k' = 0 := le_antisymm hcon.2 hk'0
        have := (hσ 0 1 0 0).mpr (by norm_num)
        rw [hz] at this
        norm_num at this
      · by_contra hcon
        push Not at hcon
        have hz : k' = 0 := le_antisymm hcon.2 hk'0
        have := (hinf 1 0 0 0).mpr (by norm_num)
        rw [hz] at this
        norm_num at this
        linarith
    · intro hpos
      rcases hk'0.lt_or_eq with hk'pos | hk'z
      · left
        refine ⟨k / k', fun R S T P => ?_⟩
        have hid : k / k' * R + S - (T + k / k' * P) = (k * (R - P) + k' * (S - T)) / k' := by
          field_simp
          ring
        rw [← sub_pos (a := k / k' * R + S), hid, div_pos_iff_of_pos_right hk'pos]
      · right
        have hkpos : 0 < k := by
          rcases hpos with h | h
          · exact h
          · exact absurd h (by rw [← hk'z]; exact lt_irrefl 0)
        intro R S T P
        rw [← hk'z, zero_mul, add_zero, mul_pos_iff_of_pos_left hkpos, sub_pos]

end Domains.Biology.Ecology.StructuredPopulationSigmaRule
