/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.MetronomicChemotherapy.TumourGrowth
public import Domains.Biology.Biophysics.MetronomicChemotherapy.BolusEffect
public import Domains.Biology.Biophysics.MetronomicChemotherapy.DoseOptimization
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Optimality of equal fractionated doses under Emax pharmacodynamics and the Norton–Simon hypothesis

A tumour of volume `L(t)` grows by the Gompertz law and a cytotoxic drug slows it by the
Norton–Simon hypothesis, `L' = ξ L log (θ / L) (1 - ρ)`, `L(0) = L₀ ∈ (0, θ)`
(`TumourGrowth`). The effect is the Emax response `ρ = k₁ c / (k₂ + c)` to the concentration of a
drug given as boluses into one compartment (`BolusEffect`). Under fast clearance the problems of
minimizing the final volume with a fixed total dose (curative) and of minimizing the total dose
with a bound on the final volume (palliative) become problems about the product
`∏ (1 + d_i / k̃₂)` (`DoseOptimization`), both solved by equal doses.

`equal_dose_optimality` collects the results.

## References

* L. A. Fernández, C. Pola, J. Sáinz-Pardo, "A mathematical justification for metronomic
  chemotherapy in oncology", Math. Model. Nat. Phenom. 17 (2022), 12; arXiv:2110.07250.
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology

namespace Domains.Biology.Biophysics.MetronomicChemotherapy

open MathlibExt.Biology.Biophysics.Pharmacodynamics (response)

/-- **Equal-dose optimality under Emax pharmacodynamics and the Norton–Simon hypothesis.** Let
`ξ, θ, L₀, T, λ, σ, k₁, k₂ > 0` with `L₀ < θ`, `k̃₂ = k₂ / σ` and `0 < d_min < d_max` (in Lean `λ`
is `lam`, `k̃₂` is `kt`, `T̃` is `TR` and `L_*` is `Lstar`). Write
`L_ρ = tumourVolume ξ θ L₀ ρ`, that is `L_ρ(t) = θ exp (log (L₀ / θ) exp (-ξ ∫₀ᵗ (1 - ρ)))`, and
call a schedule `N` doses `d_i ∈ [d_min, d_max]` at times `0 ≤ t_1 < ⋯ < t_N < T`, with
`t_{N+1} = T`. A bolus solution is a function `c` integrable on `[0, T]` with
`c(s) = σ ∑_{t_i ≤ s} d_i - λ ∫₀ˢ c` for almost every `s ∈ [0, T]`: the bolus equation
`c' = -λ c + ∑ σ d_i δ(t - t_i)` integrated from before the first dose, where `c = 0`. Let
`A = effectLogArgument λ k̃₂ T t d`, the quotient
`∏ (∑_{j<i} d_j e^{λ(t_j - t_i)} + d_i + k̃₂) / ∏ (∑_{j≤i} d_j e^{λ(t_j - t_{i+1})} + k̃₂)`,
and `f̂₁(N, d) = ∏ (1 + d_i / k̃₂)` (`fastClearanceObjective k̃₂ d`). For a real `T̃`, let
`N_min = ⌈T̃ / log (1 + d_max / k̃₂)⌉`, `N_max = ⌈T̃ / log (1 + d_min / k̃₂)⌉` and
`d* = k̃₂ (e^{T̃ / (N_max - 1)} - 1)`, and call doses `d : Fin N → ℝ` feasible when
`f̂₁(N, d) ≥ e^{T̃}` and `d_i ∈ [d_min, d_max]`. Then:

1. For `ρ ∈ L^∞(0, T)` (`MemLp ρ ⊤` for Lebesgue measure on `(0, T)`), `L_ρ` is Lipschitz on
   `[0, T]`, `L_ρ(0) = L₀`, and `L_ρ' = ξ L_ρ log (θ / L_ρ) (1 - ρ)` at almost every
   `t ∈ (0, T)`; every Lipschitz `L` on `[0, T]` with `L(0) = L₀` satisfying the equation almost
   everywhere on `(0, T)` equals `L_ρ` on `[0, T]`.
2. There is a strictly decreasing `Φ` with `L_ρ(T) = Φ (∫₀ᵀ ρ)` for every `ρ ∈ L^∞(0, T)`.
3. For each schedule, `bolusConcentration λ σ t d` is integrable on `[0, T]` and satisfies the
   integrated bolus equation at every `s ∈ [0, T]`, so it is a bolus solution; every bolus solution
   `c` agrees with it almost everywhere on `[0, T]`, and its Emax effect
   `ρ = response 0 k₁ k₂ 1 ∘ c`, `ρ = k₁ c / (k₂ + c)`, has `∫₀ᵀ ρ = (k₁ / λ) log A`.
4. For any doses `d`, along any filter on which eventually the rate `λ` is positive and the times
   increase, and on which every `λ (t_{i+1} - t_i)` tends to `+∞` (`T` fixed), `A → f̂₁(N, d)`.
5. If `D / d_max ≤ N ≤ D / d_min`, the doses `D / N` have total `D` and lie in
   `[d_min, d_max]`, and every `d` with `∑ d_i = D` and `d_i ∈ [d_min, d_max]` has
   `f̂₁(N, d) ≤ f̂₁(N, D / N)`, with equality only for `d = D / N`.
6. If some `n ∈ ℕ` has `D / d_max ≤ n ≤ D / d_min`, then so does `N̂ = ⌊D / d_min⌋₊`, and every
   `(N, d)` with `∑ d_i = D` and `d_i ∈ [d_min, d_max]` has `f̂₁(N, d) ≤ f̂₁(N̂, D / N̂)`, with
   equality only for `N = N̂` and `d = D / N̂`.
7. For `0 < L_* < θ`, each schedule and each bolus solution `c`, with `ρ = response 0 k₁ k₂ 1 ∘ c`:
   `L_ρ(T) ≤ L_*` if and only if `e^{T̃_R} ≤ A`, where
   `T̃_R = (λ / k₁) (T + (1 / ξ) log (log (L_* / θ) / log (L₀ / θ)))`.
8. For every real `T̃` and every `N` with `N_min ≤ N ≤ N_max - 1`, the doses `k̃₂ (e^{T̃ / N} - 1)`
   are feasible, and every feasible `d` has total dose at least theirs, with equality only for
   these doses.
9. `T̃ > log (1 + d_min / k̃₂)` if and only if `N_max ≥ 2`. In that case, if `N_min ≤ N_max - 1`
   and `(N_max - 1) d* ≤ N_max d_min`, then `N_max - 1` doses `d*` are feasible and every feasible
   `(N, d)` has total dose at least theirs; otherwise `N_max` doses `d_min` satisfy
   `f̂₁ ≥ e^{T̃}` and every feasible `(N, d)` has total dose at least `N_max d_min`.
10. If `0 < T̃ ≤ log (1 + d_min / k̃₂)`, then `N_max = 1`, one dose `d_min` satisfies
   `f̂₁ ≥ e^{T̃}`, and every feasible `(N, d)` has total dose at least `d_min`, with equality only
   for one dose `d_min`.
11. If `T̃ ≤ 0`, every `d` with `d_i ≥ 0` has `f̂₁(N, d) ≥ e^{T̃}`, and `N_max ≤ 0`. If
   `N_max ≥ 2` and `N_max - 1 < N_min`, then `d* > d_max`. For `k̃₂ = 1`, `d_min = 1`,
   `d_max = 1.1` and `T̃ = 1`: `N_min = N_max = 2`, `d* = e - 1 > d_max`,
   `(N_max - 1) d* < N_max d_min = 2`, two doses `1` satisfy `f̂₁ ≥ e`, and every feasible `(N, d)`
   has total dose at least `2`.

Source: Fernández, Pola and Sáinz-Pardo, Math. Model. Nat. Phenom. 17 (2022), 12;
arXiv:2110.07250: Theorem 1 and (8) (items 1–2); (5)–(6), Proposition 1 and Lemma 1 (item 3);
the approximation (16) under (15), stated here as a limit (item 4); Theorem 2 and Corollary 1
(items 5–6); (10), (22) and Lemma 1 (item 7); Theorem 3 (item 8); and Corollary 2 (item 9), to
which item 9 adds `N_max ≥ 2` and, in case a), `N_min ≤ N_max - 1`. Items 10–11 are not in the
source, whose Remark 2 ii) treats only the limit `e^{T̃_R} → 0`. -/
theorem equal_dose_optimality {ξ θ L₀ T lam σ k₁ k₂ kt dmin dmax : ℝ}
    (hξ : 0 < ξ) (hθ : 0 < θ) (hL₀ : 0 < L₀) (hL₀θ : L₀ < θ) (hT : 0 < T)
    (hlam : 0 < lam) (hσ : 0 < σ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hkt : kt = k₂ / σ)
    (hdmin : 0 < dmin) (hdminmax : dmin < dmax) :
    -- 1. the tumour equation: existence and uniqueness of the Lipschitz solution
    (∀ ρ : ℝ → ℝ, MemLp ρ ⊤ (volume.restrict (Ioo 0 T)) →
      ((∃ K, LipschitzOnWith K (tumourVolume ξ θ L₀ ρ) (Icc 0 T)) ∧
        tumourVolume ξ θ L₀ ρ 0 = L₀ ∧
        ∀ᵐ s, s ∈ Ioo 0 T → HasDerivAt (tumourVolume ξ θ L₀ ρ)
          (ξ * tumourVolume ξ θ L₀ ρ s * log (θ / tumourVolume ξ θ L₀ ρ s) * (1 - ρ s)) s) ∧
      ∀ L : ℝ → ℝ, (∃ K, LipschitzOnWith K L (Icc 0 T)) → L 0 = L₀ →
        (∀ᵐ s, s ∈ Ioo 0 T → HasDerivAt L (ξ * L s * log (θ / L s) * (1 - ρ s)) s) →
        ∀ s ∈ Icc 0 T, L s = tumourVolume ξ θ L₀ ρ s) ∧
    -- 2. the final volume is a strictly decreasing function of the cumulative effect
    (∃ Φ : ℝ → ℝ, StrictAnti Φ ∧ ∀ ρ : ℝ → ℝ, MemLp ρ ⊤ (volume.restrict (Ioo 0 T)) →
      tumourVolume ξ θ L₀ ρ T = Φ (∫ s in (0)..T, ρ s)) ∧
    -- 3. bolus kinetics and the cumulative Emax effect
    (∀ (N : ℕ) (t d : Fin N → ℝ), StrictMono t → (∀ i, 0 ≤ t i) → (∀ i, t i < T) →
      (∀ i, dmin ≤ d i ∧ d i ≤ dmax) →
      (IntervalIntegrable (bolusConcentration lam σ t d) volume 0 T ∧
        ∀ s ∈ Icc 0 T, bolusConcentration lam σ t d s =
          σ * ∑ i, (if t i ≤ s then d i else 0) -
            lam * ∫ u in (0)..s, bolusConcentration lam σ t d u) ∧
      ∀ c : ℝ → ℝ, IntervalIntegrable c volume 0 T →
        (∀ᵐ s, s ∈ Icc 0 T →
          c s = σ * ∑ i, (if t i ≤ s then d i else 0) - lam * ∫ u in (0)..s, c u) →
        (∀ᵐ s, s ∈ Icc 0 T → c s = bolusConcentration lam σ t d s) ∧
        ∫ s in (0)..T, response 0 k₁ k₂ 1 (c s) =
          k₁ / lam * log (effectLogArgument lam kt T t d)) ∧
    -- 4. fast clearance
    (∀ (N : ℕ) (d : Fin N → ℝ) {ι : Type} (l : Filter ι) (lam' : ι → ℝ) (t : ι → Fin N → ℝ),
      (∀ᶠ n in l, 0 < lam' n ∧ StrictMono (t n)) →
      (∀ i : Fin N, Tendsto
        (fun n => lam' n * (Fin.snoc (α := fun _ => ℝ) (t n) T i.succ - t n i)) l atTop) →
      Tendsto (fun n => effectLogArgument (lam' n) kt T (t n) d) l
        (𝓝 (fastClearanceObjective kt d))) ∧
    -- 5. the curative problem for a fixed number of doses
    (∀ (D : ℝ) (N : ℕ), D / dmax ≤ N → (N : ℝ) ≤ D / dmin →
      (∑ _i : Fin N, D / N = D ∧ ∀ _i : Fin N, dmin ≤ D / N ∧ D / N ≤ dmax) ∧
      ∀ d : Fin N → ℝ, ∑ i, d i = D → (∀ i, dmin ≤ d i ∧ d i ≤ dmax) →
        fastClearanceObjective kt d ≤ fastClearanceObjective kt (fun _ : Fin N => D / N) ∧
        (fastClearanceObjective kt d = fastClearanceObjective kt (fun _ : Fin N => D / N) →
          d = fun _ => D / N)) ∧
    -- 6. the curative problem over all numbers of doses
    (∀ D : ℝ, (∃ n : ℕ, D / dmax ≤ n ∧ (n : ℝ) ≤ D / dmin) →
      D / dmax ≤ ⌊D / dmin⌋₊ ∧ (⌊D / dmin⌋₊ : ℝ) ≤ D / dmin ∧
      ∀ (N : ℕ) (d : Fin N → ℝ), ∑ i, d i = D → (∀ i, dmin ≤ d i ∧ d i ≤ dmax) →
        fastClearanceObjective kt d ≤
          fastClearanceObjective kt (fun _ : Fin ⌊D / dmin⌋₊ => D / ⌊D / dmin⌋₊) ∧
        (fastClearanceObjective kt d =
            fastClearanceObjective kt (fun _ : Fin ⌊D / dmin⌋₊ => D / ⌊D / dmin⌋₊) →
          N = ⌊D / dmin⌋₊ ∧ ∀ i, d i = D / ⌊D / dmin⌋₊)) ∧
    -- 7. the final-size bound of the palliative problem
    (∀ Lstar : ℝ, 0 < Lstar → Lstar < θ →
      ∀ (N : ℕ) (t d : Fin N → ℝ), StrictMono t → (∀ i, 0 ≤ t i) → (∀ i, t i < T) →
      (∀ i, dmin ≤ d i ∧ d i ≤ dmax) →
      ∀ c : ℝ → ℝ, IntervalIntegrable c volume 0 T →
        (∀ᵐ s, s ∈ Icc 0 T →
          c s = σ * ∑ i, (if t i ≤ s then d i else 0) - lam * ∫ u in (0)..s, c u) →
        (tumourVolume ξ θ L₀ (fun s => response 0 k₁ k₂ 1 (c s)) T ≤ Lstar ↔
          exp (lam / k₁ * (T + log (log (Lstar / θ) / log (L₀ / θ)) / ξ)) ≤
            effectLogArgument lam kt T t d)) ∧
    -- 8. the palliative problem for a fixed number of doses
    (∀ (TR : ℝ) (N : ℕ), ⌈TR / log (1 + dmax / kt)⌉ ≤ (N : ℤ) →
      (N : ℤ) ≤ ⌈TR / log (1 + dmin / kt)⌉ - 1 →
      (exp TR ≤ fastClearanceObjective kt (fun _ : Fin N => kt * (exp (TR / N) - 1)) ∧
        ∀ _i : Fin N, dmin ≤ kt * (exp (TR / N) - 1) ∧ kt * (exp (TR / N) - 1) ≤ dmax) ∧
      ∀ d : Fin N → ℝ, exp TR ≤ fastClearanceObjective kt d → (∀ i, dmin ≤ d i ∧ d i ≤ dmax) →
        ∑ _i : Fin N, kt * (exp (TR / N) - 1) ≤ ∑ i, d i ∧
        (∑ i, d i = ∑ _i : Fin N, kt * (exp (TR / N) - 1) →
          d = fun _ => kt * (exp (TR / N) - 1))) ∧
    -- 9. the palliative problem over all numbers of doses
    (∀ TR : ℝ, log (1 + dmin / kt) < TR ↔ 2 ≤ ⌈TR / log (1 + dmin / kt)⌉) ∧
    (∀ TR : ℝ, log (1 + dmin / kt) < TR →
      (⌈TR / log (1 + dmax / kt)⌉ ≤ ⌈TR / log (1 + dmin / kt)⌉ - 1 ∧
          ((⌈TR / log (1 + dmin / kt)⌉ : ℝ) - 1) *
              (kt * (exp (TR / ((⌈TR / log (1 + dmin / kt)⌉ : ℝ) - 1)) - 1)) ≤
            ⌈TR / log (1 + dmin / kt)⌉ * dmin →
        (exp TR ≤ fastClearanceObjective kt
              (fun _ : Fin (⌈TR / log (1 + dmin / kt)⌉ - 1).toNat =>
                kt * (exp (TR / ((⌈TR / log (1 + dmin / kt)⌉ : ℝ) - 1)) - 1)) ∧
            dmin ≤ kt * (exp (TR / ((⌈TR / log (1 + dmin / kt)⌉ : ℝ) - 1)) - 1) ∧
            kt * (exp (TR / ((⌈TR / log (1 + dmin / kt)⌉ : ℝ) - 1)) - 1) ≤ dmax) ∧
          ∀ (N : ℕ) (d : Fin N → ℝ), exp TR ≤ fastClearanceObjective kt d →
            (∀ i, dmin ≤ d i ∧ d i ≤ dmax) →
            ∑ _i : Fin (⌈TR / log (1 + dmin / kt)⌉ - 1).toNat,
                kt * (exp (TR / ((⌈TR / log (1 + dmin / kt)⌉ : ℝ) - 1)) - 1) ≤ ∑ i, d i) ∧
      (¬ (⌈TR / log (1 + dmax / kt)⌉ ≤ ⌈TR / log (1 + dmin / kt)⌉ - 1 ∧
          ((⌈TR / log (1 + dmin / kt)⌉ : ℝ) - 1) *
              (kt * (exp (TR / ((⌈TR / log (1 + dmin / kt)⌉ : ℝ) - 1)) - 1)) ≤
            ⌈TR / log (1 + dmin / kt)⌉ * dmin) →
        exp TR ≤ fastClearanceObjective kt
            (fun _ : Fin (⌈TR / log (1 + dmin / kt)⌉).toNat => dmin) ∧
          ∀ (N : ℕ) (d : Fin N → ℝ), exp TR ≤ fastClearanceObjective kt d →
            (∀ i, dmin ≤ d i ∧ d i ≤ dmax) →
            ∑ _i : Fin (⌈TR / log (1 + dmin / kt)⌉).toNat, dmin ≤ ∑ i, d i)) ∧
    -- 10. a single dose when `N_max = 1`
    (∀ TR : ℝ, 0 < TR → TR ≤ log (1 + dmin / kt) →
      ⌈TR / log (1 + dmin / kt)⌉ = 1 ∧
      exp TR ≤ fastClearanceObjective kt (fun _ : Fin 1 => dmin) ∧
      ∀ (N : ℕ) (d : Fin N → ℝ), exp TR ≤ fastClearanceObjective kt d →
        (∀ i, dmin ≤ d i ∧ d i ≤ dmax) → dmin ≤ ∑ i, d i ∧
          (∑ i, d i = dmin → N = 1 ∧ ∀ i, d i = dmin)) ∧
    -- 11. the conditions added to the source's Corollary 2, and its example
    (∀ TR : ℝ, TR ≤ 0 →
      (∀ (N : ℕ) (d : Fin N → ℝ), (∀ i, 0 ≤ d i) → exp TR ≤ fastClearanceObjective kt d) ∧
        ⌈TR / log (1 + dmin / kt)⌉ ≤ 0) ∧
    (∀ TR : ℝ, 2 ≤ ⌈TR / log (1 + dmin / kt)⌉ →
      ⌈TR / log (1 + dmin / kt)⌉ - 1 < ⌈TR / log (1 + dmax / kt)⌉ →
      dmax < kt * (exp (TR / ((⌈TR / log (1 + dmin / kt)⌉ : ℝ) - 1)) - 1)) ∧
    (⌈(1 : ℝ) / log (1 + 11 / 10 / 1)⌉ = 2 ∧ ⌈(1 : ℝ) / log (1 + 1 / 1)⌉ = 2 ∧
      (11 / 10 : ℝ) < 1 * (exp (1 / ((2 : ℝ) - 1)) - 1) ∧
      ((2 : ℝ) - 1) * (1 * (exp (1 / ((2 : ℝ) - 1)) - 1)) < 2 * 1 ∧
      exp 1 ≤ fastClearanceObjective 1 (fun _ : Fin 2 => (1 : ℝ)) ∧
      ∀ (N : ℕ) (d : Fin N → ℝ), exp 1 ≤ fastClearanceObjective 1 d →
        (∀ i, 1 ≤ d i ∧ d i ≤ 11 / 10) → ∑ _i : Fin 2, (1 : ℝ) ≤ ∑ i, d i) := by
  have hkt0 : 0 < kt := hkt ▸ div_pos hk₂ hσ
  have hdmax : 0 < dmax := hdmin.trans hdminmax
  have hT0 : 0 ≤ T := hT.le
  -- the cumulative effect of a bolus solution
  have hbolus : ∀ (N : ℕ) (t d : Fin N → ℝ), StrictMono t → (∀ i, 0 ≤ t i) → (∀ i, t i < T) →
      (∀ i, dmin ≤ d i ∧ d i ≤ dmax) → ∀ c : ℝ → ℝ, IntervalIntegrable c volume 0 T →
      (∀ᵐ s, s ∈ Icc 0 T →
        c s = σ * ∑ i, (if t i ≤ s then d i else 0) - lam * ∫ u in (0)..s, c u) →
      (∀ᵐ s, s ∈ Icc 0 T → c s = bolusConcentration lam σ t d s) ∧
      ∫ s in (0)..T, response 0 k₁ k₂ 1 (c s) = k₁ / lam * log (effectLogArgument lam kt T t d) :=
    fun N t d ht ht0 htT hd c hc hsol => by
      have hd0 : ∀ i, 0 ≤ d i := fun i => hdmin.le.trans (hd i).1
      refine ⟨ae_eq_bolusConcentration hlam hσ.le hT0 ht0 hd0 hc hsol, ?_⟩
      rw [hkt]
      exact integral_response_of_isBolusSolution hlam hσ hk₂ k₁ hT0 ht ht0
        (fun i => (htT i).le) hd0 hc hsol
  refine ⟨fun ρ hρ => ⟨⟨exists_lipschitzOnWith_tumourVolume hT0 hρ, tumourVolume_zero hθ hL₀,
      ae_hasDerivAt_tumourVolume hθ hT0 hρ⟩, fun L ⟨K, hK⟩ hL0 hode =>
        eq_tumourVolume_of_isSolution hθ hL₀ hL₀θ hT0 hρ hK hL0 hode⟩,
    ⟨fun I => θ * exp (log (L₀ / θ) * exp (-(ξ * (T - I)))), strictAnti_finalVolume hξ hθ hL₀ hL₀θ,
      fun ρ hρ => tumourVolume_final_eq
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT0).2 (hρ.integrable le_top))⟩,
    fun N t d ht ht0 htT hd => ⟨⟨intervalIntegrable_bolusConcentration hlam.le hσ.le
        (fun i => hdmin.le.trans (hd i).1) 0 T,
      fun s hs => bolusConcentration_eq_sub_integral hlam ht0 hs.1⟩, hbolus N t d ht ht0 htT hd⟩,
    fun N d ι l lam' t hpos hgap => tendsto_effectLogArgument hkt0 d hpos hgap,
    fun D N hN₁ hN₂ => curative_optimum_fixed hkt0 hdmin hN₁ hN₂ hdmax,
    fun D hfeas => curative_optimum hkt0 hdmin hdmax hfeas,
    fun Lstar hL hLθ N t d ht ht0 htT hd c hc hsol => ?_,
    fun TR N hN₁ hN₂ => palliative_optimum_fixed hkt0 hdmin hdmax hN₁ hN₂,
    fun TR => lt_TR_iff_two_le_Nmax hkt0 hdmin,
    fun TR hTR => palliative_optimum hkt0 hdmin hdminmax hTR,
    fun TR hTR₀ hTR => palliative_single_dose hkt0 hdmin hTR₀ hTR,
    fun TR hTR => palliative_nonpos hkt0 hdmin hTR,
    fun TR h2 hlt => dmax_lt_dstar hkt0 hdmax h2 hlt,
    palliative_example⟩
  -- the final-size bound: `L(T) ≤ L_*` iff `∫₀ᵀ ρ ≥ T + T_R` iff `A ≥ e^{T̃_R}`
  obtain ⟨hae, hint⟩ := hbolus N t d ht ht0 htT hd c hc hsol
  have hd0 : ∀ i, 0 ≤ d i := fun i => hdmin.le.trans (hd i).1
  have hρint : IntervalIntegrable (fun s => response 0 k₁ k₂ 1 (c s)) volume 0 T := by
    refine (intervalIntegrable_response_bolusConcentration hσ.le hk₂ hd0 (lam := lam) (t := t)
      (k₁ := k₁) 0 T).congr_ae ?_
    rw [uIoc_of_le hT0]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (μ := volume) (s := Ioc 0 T) hae] with s hs hs'
    rw [hs' ⟨hs.1.le, hs.2⟩]
  have hA := effectLogArgument_pos (lam := lam) (T := T) (t := t) hkt0 hd0
  rw [tumourVolume_final_le_iff hξ hθ hL₀ hL₀θ hL hLθ hρint, hint, ← le_log_iff_exp_le hA]
  constructor <;> intro h
  · have := mul_le_mul_of_nonneg_left h (div_pos hlam hk₁).le
    rwa [← mul_assoc, div_mul_div_cancel₀ hk₁.ne', div_self hlam.ne', one_mul] at this
  · have := mul_le_mul_of_nonneg_left h (div_pos hk₁ hlam).le
    rwa [← mul_assoc, div_mul_div_cancel₀ hlam.ne', div_self hk₁.ne', one_mul] at this

end Domains.Biology.Biophysics.MetronomicChemotherapy
