/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineNewtonStep
public import CSLibExt.MachineLearning.OnlineToBatch
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.MeanInequalities

/-!
# Online Newton step batch guarantees

An Online Newton Step run on measurable, independent examples sharing a common law
produces iterates whose average generalizes. With `γ = min (1 / (G * D)) α / 2` and
`ε = 1 / (γ ^ 2 * D ^ 2)`, horizon `4 ≤ T`, compact decision set `K` of diameter at most
`D`, exp-concave losses with parameter `0 < α`, subgradients bounded by `G`, and a fixed
comparator `u ∈ K`, the expected risk of the average iterate is at most `risk ℓ ν u +
2 * (1 / α + G * D) * d * log T / T` where `d = Fintype.card ι`. In high probability,
with loss range `Set.Icc a b` on the set and `0 < δ`, the risk exceeds the comparator risk
plus the expectation term plus `(b - a) * √(8 * log (1 / δ) / T)` with `μ.real`-measure at
most `δ`; for `[0, 1]` losses the deviation is `√(8 * log (2 / δ) / T)`.

The Online Newton Step recursion maintains `(x, A)` with `A 0 = ε • 1`,
`A (t + 1) = A t + gt * gtᵀ` and `x (t + 1) = genProj K A' (x t - γ⁻¹ • A'⁻¹ *ᵥ gt)`.
The Gram component equals the elliptical Gram matrix, the iterate component forms an
`IsONSRun` run when `IsCompact K`, `0 < ε` and `x0 ∈ K`, stays in `K` when `IsCompact K`,
`0 < ε` and `x0 ∈ K`, is the unique `IsONSRun` run from `x 0 = x0` when `IsCompact K`,
`Convex ℝ K` and `0 < ε`, and is past-measurable when `Convex ℝ K` and the update map is
jointly measurable.

## Main definitions

* `onsState`: the joint `(iterate, Gram)` recursion from `(x0, ε • 1)`.
* `onsIter`: the iterate component `(onsState K g γ ε x0 t).1`.
* `onsGram`: the Gram component `(onsState K g γ ε x0 t).2`.

## Main results

* `onsGram_eq_ellipticalGram`: `onsGram` equals `ellipticalGram (ε • 1)` on the played
directions, with no hypotheses.
* `isONSRun_onsIter`: `onsIter` forms `IsONSRun` when `IsCompact K`, `0 < ε`, `x0 ∈ K`.
* `onsIter_mem`: `onsIter K g γ ε x0 t ∈ K` when `IsCompact K`, `0 < ε`, `x0 ∈ K`.
* `eq_onsIter_of_isONSRun`: any `IsONSRun` run from `x 0 = x0` equals `onsIter` when
`IsCompact K`, `Convex ℝ K`, `0 < ε`.
* `measurable_onsGram_past`: past-measurability of `onsGram` when `Convex ℝ K` and
`Measurable (Function.uncurry g)`.
* `measurable_onsIter_past`: past-measurability of `onsIter` when `Convex ℝ K` and
`Measurable (Function.uncurry g)`.
* `integral_risk_ons_average_le`: expected risk bound with `IsCompact K`, `0 < α`,
`0 < G`, `0 < D`, exp-concavity, `diam K ≤ D`, `|ℓ| ≤ M`, jointly measurable loss,
measurable independent examples with common law, jointly measurable subgradients with
`ℓ w z + ⟪g w z, v - w⟫ ≤ ℓ v z` and `‖g‖ ≤ G` on `K`, `x0 ∈ K`, `u ∈ K`, `4 ≤ T`.
* `measureReal_risk_ons_average_gt_le`: high-probability bound with `IsCompact K`, `0 < α`,
`0 < G`, `0 < D`, exp-concavity, `diam K ≤ D`, `ℓ ∈ Set.Icc a b` on `K`, jointly measurable
loss, measurable independent examples with common law, jointly measurable subgradients with
`ℓ w z + ⟪g w z, v - w⟫ ≤ ℓ v z` and `‖g‖ ≤ G` on `K`, `x0 ∈ K`, `u ∈ K`, `4 ≤ T`, `0 < δ`.
* `measureReal_risk_ons_average_gt_le_zero_one`: the `[0, 1]` high-probability bound with
`IsCompact K`, `0 < α`, `0 < G`, `0 < D`, exp-concavity, `diam K ≤ D`, `ℓ ∈ Set.Icc 0 1` on
`K`, jointly measurable loss, measurable independent examples with common law, jointly
measurable subgradients with `ℓ w z + ⟪g w z, v - w⟫ ≤ ℓ v z` and `‖g‖ ≤ G` on `K`,
`x0 ∈ K`, `u ∈ K`, `4 ≤ T`, `0 < δ`.

Elad Hazan, *Introduction to Online Convex Optimization*, second edition, Chapter 4 and
Chapter 9.
-/

@[expose] public section

namespace CSLibExt.MachineLearning.OnlineNewtonToBatch

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators InnerProductSpace Matrix MeasureTheory
open Cslib.MachineLearning.LinearBandit
open Cslib.MachineLearning.OnlineNewtonStep
open CSLibExt.MachineLearning.GeneralizationBounds
open CSLibExt.MachineLearning.OnlineToBatch
open MathlibExt.Analysis.Convex.GeneralizedProjection
open MathlibExt.Analysis.Matrix.Measurable

/-- The joint Online Newton Step recursion: `onsState K g γ ε x0 0 = (x0, ε • 1)` and
`onsState K g γ ε x0 (t + 1) = (genProj K A' y, A')` with `A' = A + vecMulVec gt gt` and
`y = x - γ⁻¹ • A'⁻¹ *ᵥ gt` for `gt = g t x`. Elad Hazan,
*Introduction to Online Convex Optimization*, second edition, Chapter 4 and Chapter 9. -/
noncomputable def onsState (K : Set (EuclideanSpace ℝ ι))
    (g : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ ε : ℝ)
    (x0 : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι × Matrix ι ι ℝ
  | 0 => (x0, ε • (1 : Matrix ι ι ℝ))
  | t + 1 =>
    let st := onsState K g γ ε x0 t
    let gt := g t st.1
    let A' := st.2 + Matrix.vecMulVec (WithLp.ofLp gt) (WithLp.ofLp gt)
    let y := st.1 - γ⁻¹ • WithLp.toLp 2 (A'⁻¹ *ᵥ WithLp.ofLp gt)
    (genProj K A' y, A')

/-- The Online Newton Step iterate: `onsIter K g γ ε x0 t = (onsState K g γ ε x0 t).1`,
the first component of the joint recursion from `(x0, ε • 1)`. Elad Hazan,
*Introduction to Online Convex Optimization*, second edition, Chapter 4 and Chapter 9. -/
noncomputable def onsIter (K : Set (EuclideanSpace ℝ ι))
    (g : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ ε : ℝ)
    (x0 : EuclideanSpace ℝ ι) (t : ℕ) : EuclideanSpace ℝ ι :=
  (onsState K g γ ε x0 t).1

/-- The Online Newton Step Gram matrix: `onsGram K g γ ε x0 t = (onsState K g γ ε x0 t).2`,
the second component of the joint recursion from `(x0, ε • 1)`. Elad Hazan,
*Introduction to Online Convex Optimization*, second edition, Chapter 4 and Chapter 9. -/
noncomputable def onsGram (K : Set (EuclideanSpace ℝ ι))
    (g : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ ε : ℝ)
    (x0 : EuclideanSpace ℝ ι) (t : ℕ) : Matrix ι ι ℝ :=
  (onsState K g γ ε x0 t).2

/-- The Gram component equals the elliptical Gram matrix:
`onsGram K g γ ε x0 t = ellipticalGram (ε • 1) (fun s => g s (onsIter …)) t` with
`fun s => WithLp.ofLp (g s (onsIter K g γ ε x0 s))`, and no hypotheses. Elad Hazan,
*Introduction to Online Convex Optimization*, second edition, Chapter 4 and Chapter 9. -/
theorem onsGram_eq_ellipticalGram (K : Set (EuclideanSpace ℝ ι))
    (g : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ ε : ℝ)
    (x0 : EuclideanSpace ℝ ι) (t : ℕ) :
    onsGram K g γ ε x0 t =
      ellipticalGram (ε • (1 : Matrix ι ι ℝ))
        (fun s => WithLp.ofLp (g s (onsIter K g γ ε x0 s))) t
  := by
  induction t with
  | zero =>
    simp only [onsGram, onsState, ellipticalGram_zero]
  | succ t ih =>
    have hsucc : onsGram K g γ ε x0 (t + 1) =
        onsGram K g γ ε x0 t +
          Matrix.vecMulVec
            (WithLp.ofLp (g t (onsIter K g γ ε x0 t)))
            (WithLp.ofLp (g t (onsIter K g γ ε x0 t))) := by
      simp only [onsGram, onsIter, onsState]
    rw [hsucc, ih, ellipticalGram_succ]

/-- The played iterates form an Online Newton Step run:
`IsONSRun K γ ε (fun t => g t (onsIter K g γ ε x0 t)) (onsIter K g γ ε x0)` when
`IsCompact K`, `0 < ε` and `x0 ∈ K`. Elad Hazan,
*Introduction to Online Convex Optimization*, second edition, Chapter 4 and Chapter 9. -/
theorem isONSRun_onsIter {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) (g : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ : ℝ) {x0 : EuclideanSpace ℝ ι} (hx0 : x0 ∈ K) :
    IsONSRun K γ ε (fun t => g t (onsIter K g γ ε x0 t))
      (onsIter K g γ ε x0)
  := by
  have hseed : (ε • (1 : Matrix ι ι ℝ)).PosDef :=
    Matrix.PosDef.one.smul hε
  have hpos : ∀ t, (ellipticalGram (ε • (1 : Matrix ι ι ℝ))
      (fun s => WithLp.ofLp ((fun t => g t (onsIter K g γ ε x0 t)) s))
      t).PosDef :=
    fun t => ellipticalGram_posDef hseed _ t
  have hne : K.Nonempty := ⟨x0, hx0⟩
  have h0 : onsIter K g γ ε x0 0 ∈ K := by
    have hzero : onsIter K g γ ε x0 0 = x0 := rfl
    rw [hzero]
    exact hx0
  refine ⟨h0, fun t => ?_⟩
  have hGram : onsGram K g γ ε x0 t +
      Matrix.vecMulVec
        (WithLp.ofLp (g t (onsIter K g γ ε x0 t)))
        (WithLp.ofLp (g t (onsIter K g γ ε x0 t))) =
      ellipticalGram (ε • (1 : Matrix ι ι ℝ))
        (fun s => WithLp.ofLp ((fun t => g t (onsIter K g γ ε x0 t)) s))
        (t + 1) := by
    have h1 := onsGram_eq_ellipticalGram K g γ ε x0 t
    rw [h1, ellipticalGram_succ]
  have hIter : onsIter K g γ ε x0 (t + 1) =
      genProj K
        (ellipticalGram (ε • (1 : Matrix ι ι ℝ))
          (fun s => WithLp.ofLp ((fun t => g t (onsIter K g γ ε x0 t)) s))
          (t + 1))
        (onsIter K g γ ε x0 t - γ⁻¹ •
          WithLp.toLp 2
            ((ellipticalGram (ε • (1 : Matrix ι ι ℝ))
              (fun s => WithLp.ofLp ((fun t => g t (onsIter K g γ ε x0 t)) s))
              (t + 1))⁻¹ *ᵥ WithLp.ofLp (g t (onsIter K g γ ε x0 t)))) := by
    have hunfolding : onsIter K g γ ε x0 (t + 1) =
        genProj K
          (onsGram K g γ ε x0 t +
            Matrix.vecMulVec
              (WithLp.ofLp (g t (onsIter K g γ ε x0 t)))
              (WithLp.ofLp (g t (onsIter K g γ ε x0 t))))
          (onsIter K g γ ε x0 t - γ⁻¹ •
            WithLp.toLp 2
              ((onsGram K g γ ε x0 t +
                Matrix.vecMulVec
                  (WithLp.ofLp (g t (onsIter K g γ ε x0 t)))
                  (WithLp.ofLp (g t (onsIter K g γ ε x0 t))))⁻¹ *ᵥ
                WithLp.ofLp (g t (onsIter K g γ ε x0 t)))) := by
      simp only [onsGram, onsIter, onsState]
    rw [hunfolding, hGram]
  rw [hIter]
  exact genProj_spec (hpos (t + 1)) hK hne _

/-- The Online Newton Step iterates stay feasible: `onsIter K g γ ε x0 t ∈ K` for all `t`
when `IsCompact K`, `0 < ε` and `x0 ∈ K`. Elad Hazan,
*Introduction to Online Convex Optimization*, second edition, Chapter 4 and Chapter 9. -/
theorem onsIter_mem {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) (g : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ : ℝ) {x0 : EuclideanSpace ℝ ι} (hx0 : x0 ∈ K) (t : ℕ) :
    onsIter K g γ ε x0 t ∈ K
  := by
  have hrun := isONSRun_onsIter hK hε g γ hx0
  cases t with
  | zero =>
    exact hrun.1
  | succ n =>
    exact (hrun.2 n).1

/-- Uniqueness of the Online Newton Step run: `x t = onsIter K g γ ε x0 t` for all `t` when
`IsCompact K`, `Convex ℝ K`, `0 < ε`, `x 0 = x0` and
`IsONSRun K γ ε (fun t => g t (x t)) x`. Elad Hazan,
*Introduction to Online Convex Optimization*, second edition, Chapter 4 and Chapter 9. -/
theorem eq_onsIter_of_isONSRun {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    (hKcvx : Convex ℝ K) {ε : ℝ} (hε : 0 < ε)
    (g : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ)
    {x0 : EuclideanSpace ℝ ι} {x : ℕ → EuclideanSpace ℝ ι}
    (hx0 : x 0 = x0) (hrun : IsONSRun K γ ε (fun t => g t (x t)) x) (t : ℕ) :
    x t = onsIter K g γ ε x0 t
  := by
  have hseed : (ε • (1 : Matrix ι ι ℝ)).PosDef :=
    Matrix.PosDef.one.smul hε
  have hprefix : ∀ t, ∀ s, s ≤ t → x s = onsIter K g γ ε x0 s := by
    intro t
    induction t with
    | zero =>
      intro s hs
      have hs0 : s = 0 := Nat.le_zero.mp hs
      subst hs0
      rw [hx0]
      rfl
    | succ t ih =>
      intro s hs
      by_cases hle : s ≤ t
      · exact ih s hle
      · have hseq : s = t + 1 := by omega
        subst hseq
        have hxt : x t = onsIter K g γ ε x0 t := ih t le_rfl
        have hgram_eq : ellipticalGram (ε • (1 : Matrix ι ι ℝ))
            (fun s => WithLp.ofLp (g s (x s))) (t + 1) =
            ellipticalGram (ε • (1 : Matrix ι ι ℝ))
              (fun s => WithLp.ofLp (g s (onsIter K g γ ε x0 s)))
              (t + 1) := by
          unfold ellipticalGram
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_range] at hk
          have hk_le : k ≤ t := Nat.lt_succ_iff.mp hk
          have hxkeq : x k = onsIter K g γ ε x0 k := ih k hk_le
          change Matrix.vecMulVec (WithLp.ofLp (g k (x k)))
              (WithLp.ofLp (g k (x k))) =
            Matrix.vecMulVec (WithLp.ofLp (g k (onsIter K g γ ε x0 k)))
              (WithLp.ofLp (g k (onsIter K g γ ε x0 k)))
          rw [hxkeq]
        have hpos : (ellipticalGram (ε • (1 : Matrix ι ι ℝ))
            (fun s => WithLp.ofLp (g s (onsIter K g γ ε x0 s)))
            (t + 1)).PosDef :=
          ellipticalGram_posDef hseed _ _
        have hrun_t : IsGenProj K
            (ellipticalGram (ε • (1 : Matrix ι ι ℝ))
              (fun s => WithLp.ofLp (g s (x s))) (t + 1))
            (x t - γ⁻¹ •
              WithLp.toLp 2
                ((ellipticalGram (ε • (1 : Matrix ι ι ℝ))
                  (fun s => WithLp.ofLp (g s (x s))) (t + 1))⁻¹ *ᵥ
                  WithLp.ofLp (g t (x t))))
            (x (t + 1)) := hrun.2 t
        rw [hgram_eq, hxt] at hrun_t
        have hgen : genProj K
            (ellipticalGram (ε • (1 : Matrix ι ι ℝ))
              (fun s => WithLp.ofLp (g s (onsIter K g γ ε x0 s)))
              (t + 1))
            (onsIter K g γ ε x0 t - γ⁻¹ •
              WithLp.toLp 2
                ((ellipticalGram (ε • (1 : Matrix ι ι ℝ))
                  (fun s => WithLp.ofLp (g s (onsIter K g γ ε x0 s)))
                  (t + 1))⁻¹ *ᵥ
                  WithLp.ofLp (g t (onsIter K g γ ε x0 t)))) =
            x (t + 1) :=
          genProj_eq_of_isGenProj hpos hK hKcvx hrun_t
        have hGram : onsGram K g γ ε x0 t +
            Matrix.vecMulVec
              (WithLp.ofLp (g t (onsIter K g γ ε x0 t)))
              (WithLp.ofLp (g t (onsIter K g γ ε x0 t))) =
            ellipticalGram (ε • (1 : Matrix ι ι ℝ))
              (fun s => WithLp.ofLp (g s (onsIter K g γ ε x0 s)))
              (t + 1) := by
          have h1 := onsGram_eq_ellipticalGram K g γ ε x0 t
          rw [h1, ellipticalGram_succ]
        have hIter : onsIter K g γ ε x0 (t + 1) =
            genProj K
              (ellipticalGram (ε • (1 : Matrix ι ι ℝ))
                (fun s => WithLp.ofLp (g s (onsIter K g γ ε x0 s)))
                (t + 1))
              (onsIter K g γ ε x0 t - γ⁻¹ •
                WithLp.toLp 2
                  ((ellipticalGram (ε • (1 : Matrix ι ι ℝ))
                    (fun s => WithLp.ofLp (g s (onsIter K g γ ε x0 s)))
                    (t + 1))⁻¹ *ᵥ
                    WithLp.ofLp (g t (onsIter K g γ ε x0 t)))) := by
          have hunfolding : onsIter K g γ ε x0 (t + 1) =
              genProj K
                (onsGram K g γ ε x0 t +
                  Matrix.vecMulVec
                    (WithLp.ofLp (g t (onsIter K g γ ε x0 t)))
                    (WithLp.ofLp (g t (onsIter K g γ ε x0 t))))
                (onsIter K g γ ε x0 t - γ⁻¹ •
                  WithLp.toLp 2
                    ((onsGram K g γ ε x0 t +
                      Matrix.vecMulVec
                        (WithLp.ofLp (g t (onsIter K g γ ε x0 t)))
                        (WithLp.ofLp (g t (onsIter K g γ ε x0 t))))⁻¹ *ᵥ
                      WithLp.ofLp (g t (onsIter K g γ ε x0 t)))) := by
            simp only [onsGram, onsIter, onsState]
          rw [hunfolding, hGram]
        rw [hIter, hgen]
  exact hprefix t t le_rfl

private theorem continuous_vecMulVec_pair {ι : Type*} :
    Continuous fun p : (ι → ℝ) × (ι → ℝ) => Matrix.vecMulVec p.1 p.2 := by
  apply continuous_matrix
  intro i j
  have heq : (fun p : (ι → ℝ) × (ι → ℝ) => Matrix.vecMulVec p.1 p.2 i j) =
      (fun p => p.1 i * p.2 j) := by
    funext p
    exact Matrix.vecMulVec_apply _ _ _ _
  rw [heq]
  exact ((continuous_apply i).comp continuous_fst).mul
    ((continuous_apply j).comp continuous_snd)

private theorem measurable_vecMulVec_pair {ι : Type*} [Finite ι] :
    Measurable fun p : (ι → ℝ) × (ι → ℝ) => Matrix.vecMulVec p.1 p.2 :=
  continuous_vecMulVec_pair.measurable

private theorem measurable_vecMulVec_comp {ι : Type*} [Finite ι]
    {Ω : Type*} {m : MeasurableSpace Ω}
    {u v : Ω → ι → ℝ} (hu : Measurable[m] u) (hv : Measurable[m] v) :
    Measurable[m] fun ω => Matrix.vecMulVec (u ω) (v ω) :=
  measurable_vecMulVec_pair.comp (hu.prodMk hv)

private theorem continuous_mulVec_pair {ι : Type*} [Fintype ι] :
    Continuous fun p : Matrix ι ι ℝ × (ι → ℝ) => p.1 *ᵥ p.2 :=
  continuous_fst.matrix_mulVec continuous_snd

private theorem measurable_mulVec_pair {ι : Type*} [Fintype ι] :
    Measurable fun p : Matrix ι ι ℝ × (ι → ℝ) => p.1 *ᵥ p.2 :=
  continuous_mulVec_pair.measurable

private theorem measurable_mulVec_comp {ι : Type*} [Fintype ι]
    {Ω : Type*} {m : MeasurableSpace Ω}
    {A : Ω → Matrix ι ι ℝ} (hA : Measurable[m] A)
    {v : Ω → ι → ℝ} (hv : Measurable[m] v) :
    Measurable[m] fun ω => (A ω) *ᵥ (v ω) :=
  measurable_mulVec_pair.comp (hA.prodMk hv)

private theorem measurable_add_pair {ι : Type*} :
    Measurable fun p : Matrix ι ι ℝ × Matrix ι ι ℝ => p.1 + p.2 := by
  rw [Matrix.measurable_iff]
  intro i j
  have heq : (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ => (p.1 + p.2) i j) =
      (fun p => p.1 i j + p.2 i j) := by
    funext p
    rfl
  rw [heq]
  exact (Matrix.measurable_apply.comp measurable_fst).add
    (Matrix.measurable_apply.comp measurable_snd)

private theorem measurable_add_comp {ι : Type*} {Ω : Type*}
    {m : MeasurableSpace Ω}
    {A B : Ω → Matrix ι ι ℝ} (hA : Measurable[m] A) (hB : Measurable[m] B) :
    Measurable[m] fun ω => A ω + B ω :=
  measurable_add_pair.comp (hA.prodMk hB)

private theorem measurable_onsJoint_past {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Ω 𝒵 : Type*} [MeasurableSpace 𝒵]
    {K : Set (EuclideanSpace ℝ ι)} (hKcvx : Convex ℝ K)
    {Z : ℕ → Ω → 𝒵} {g : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι}
    (hg : Measurable (Function.uncurry g)) (γ ε : ℝ)
    (x0 : EuclideanSpace ℝ ι) (t : ℕ) :
    Measurable[pastSigma Z t]
        (fun ω => onsGram K (fun s x => g x (Z s ω)) γ ε x0 t) ∧
      Measurable[pastSigma Z t]
        (fun ω => onsIter K (fun s x => g x (Z s ω)) γ ε x0 t) := by
  induction t with
  | zero =>
    constructor
    · have heq : (fun ω => onsGram K (fun s x => g x (Z s ω)) γ ε x0 0) =
          fun _ => ε • (1 : Matrix ι ι ℝ) := by
        funext ω
        rfl
      rw [heq]
      exact measurable_const
    · have heq : (fun ω => onsIter K (fun s x => g x (Z s ω)) γ ε x0 0) =
          fun _ => x0 := by
        funext ω
        rfl
      rw [heq]
      exact measurable_const
  | succ t ih =>
    obtain ⟨ih_gram, ih_iter⟩ := ih
    have hgram_t : Measurable[pastSigma Z (t + 1)]
        (fun ω => onsGram K (fun s x => g x (Z s ω)) γ ε x0 t) :=
      ih_gram.mono (pastSigma_mono (Nat.le_succ t)) le_rfl
    have hiter_t : Measurable[pastSigma Z (t + 1)]
        (fun ω => onsIter K (fun s x => g x (Z s ω)) γ ε x0 t) :=
      ih_iter.mono (pastSigma_mono (Nat.le_succ t)) le_rfl
    have hZt : Measurable[pastSigma Z (t + 1)] (Z t) :=
      measurable_past_of_lt (Nat.lt_succ_self t)
    have hgt : Measurable[pastSigma Z (t + 1)]
        (fun ω => g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
          (Z t ω)) :=
      hg.comp (hiter_t.prodMk hZt)
    have hgt_ofLp : Measurable[pastSigma Z (t + 1)]
        (fun ω => WithLp.ofLp
          (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t) (Z t ω))) :=
      (WithLp.measurable_ofLp 2 (ι → ℝ)).comp hgt
    have hvec : Measurable[pastSigma Z (t + 1)]
        (fun ω => Matrix.vecMulVec
          (WithLp.ofLp
            (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t) (Z t ω)))
          (WithLp.ofLp
            (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
              (Z t ω)))) :=
      measurable_vecMulVec_comp hgt_ofLp hgt_ofLp
    have hA : Measurable[pastSigma Z (t + 1)]
        (fun ω => onsGram K (fun s x => g x (Z s ω)) γ ε x0 t +
          Matrix.vecMulVec
            (WithLp.ofLp
              (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                (Z t ω)))
            (WithLp.ofLp
              (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                (Z t ω)))) :=
      measurable_add_comp hgram_t hvec
    have hgram_succ : Measurable[pastSigma Z (t + 1)]
        (fun ω => onsGram K (fun s x => g x (Z s ω)) γ ε x0 (t + 1)) := by
      have heq : (fun ω => onsGram K (fun s x => g x (Z s ω)) γ ε x0
          (t + 1)) =
          (fun ω => onsGram K (fun s x => g x (Z s ω)) γ ε x0 t +
            Matrix.vecMulVec
              (WithLp.ofLp
                (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                  (Z t ω)))
              (WithLp.ofLp
                (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                  (Z t ω)))) := by
        funext ω
        simp only [onsGram, onsIter, onsState]
      rw [heq]
      exact hA
    have hAinv : Measurable[pastSigma Z (t + 1)]
        (fun ω => (onsGram K (fun s x => g x (Z s ω)) γ ε x0 t +
          Matrix.vecMulVec
            (WithLp.ofLp
              (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                (Z t ω)))
            (WithLp.ofLp
              (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                (Z t ω))))⁻¹) :=
      measurable_matrix_inv.comp hA
    have hmul : Measurable[pastSigma Z (t + 1)]
        (fun ω => (onsGram K (fun s x => g x (Z s ω)) γ ε x0 t +
          Matrix.vecMulVec
            (WithLp.ofLp
              (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                (Z t ω)))
            (WithLp.ofLp
              (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                (Z t ω))))⁻¹ *ᵥ
          WithLp.ofLp
            (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
              (Z t ω))) :=
      measurable_mulVec_comp hAinv hgt_ofLp
    have htoLp : Measurable[pastSigma Z (t + 1)]
        (fun ω => WithLp.toLp 2
          ((onsGram K (fun s x => g x (Z s ω)) γ ε x0 t +
            Matrix.vecMulVec
              (WithLp.ofLp
                (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                  (Z t ω)))
              (WithLp.ofLp
                (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                  (Z t ω))))⁻¹ *ᵥ
            WithLp.ofLp
              (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                (Z t ω)))) :=
      (WithLp.measurable_toLp 2 (ι → ℝ)).comp hmul
    have hsmul : Measurable[pastSigma Z (t + 1)]
        (fun ω => γ⁻¹ • WithLp.toLp 2
          ((onsGram K (fun s x => g x (Z s ω)) γ ε x0 t +
            Matrix.vecMulVec
              (WithLp.ofLp
                (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                  (Z t ω)))
              (WithLp.ofLp
                (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                  (Z t ω))))⁻¹ *ᵥ
            WithLp.ofLp
              (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                (Z t ω)))) :=
      htoLp.const_smul γ⁻¹
    have hy : Measurable[pastSigma Z (t + 1)]
        (fun ω => onsIter K (fun s x => g x (Z s ω)) γ ε x0 t - γ⁻¹ •
          WithLp.toLp 2
            ((onsGram K (fun s x => g x (Z s ω)) γ ε x0 t +
              Matrix.vecMulVec
                (WithLp.ofLp
                  (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                    (Z t ω)))
                (WithLp.ofLp
                  (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                    (Z t ω))))⁻¹ *ᵥ
              WithLp.ofLp
                (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                  (Z t ω)))) :=
      hiter_t.sub hsmul
    have hgen : Measurable[pastSigma Z (t + 1)]
        (fun ω => genProj K
          (onsGram K (fun s x => g x (Z s ω)) γ ε x0 t +
            Matrix.vecMulVec
              (WithLp.ofLp
                (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                  (Z t ω)))
              (WithLp.ofLp
                (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                  (Z t ω))))
          (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t - γ⁻¹ •
            WithLp.toLp 2
              ((onsGram K (fun s x => g x (Z s ω)) γ ε x0 t +
                Matrix.vecMulVec
                  (WithLp.ofLp
                    (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                      (Z t ω)))
                  (WithLp.ofLp
                    (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                      (Z t ω))))⁻¹ *ᵥ
                WithLp.ofLp
                  (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                    (Z t ω))))) :=
      measurable_genProj_comp hKcvx hA hy
    have hiter_succ : Measurable[pastSigma Z (t + 1)]
        (fun ω => onsIter K (fun s x => g x (Z s ω)) γ ε x0 (t + 1)) := by
      have heq : (fun ω => onsIter K (fun s x => g x (Z s ω)) γ ε x0
          (t + 1)) =
          (fun ω => genProj K
            (onsGram K (fun s x => g x (Z s ω)) γ ε x0 t +
              Matrix.vecMulVec
                (WithLp.ofLp
                  (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                    (Z t ω)))
                (WithLp.ofLp
                  (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                    (Z t ω))))
            (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t - γ⁻¹ •
              WithLp.toLp 2
                ((onsGram K (fun s x => g x (Z s ω)) γ ε x0 t +
                  Matrix.vecMulVec
                    (WithLp.ofLp
                      (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                        (Z t ω)))
                    (WithLp.ofLp
                      (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                        (Z t ω))))⁻¹ *ᵥ
                  WithLp.ofLp
                    (g (onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
                      (Z t ω))))) := by
        funext ω
        simp only [onsGram, onsIter, onsState]
      rw [heq]
      exact hgen
    exact ⟨hgram_succ, hiter_succ⟩

/-- The Gram process is past-measurable:
`Measurable[pastSigma Z t] fun ω => onsGram K (fun s x => g x (Z s ω)) γ ε x0 t` when
`Convex ℝ K` and `Measurable (Function.uncurry g)`. Elad Hazan,
*Introduction to Online Convex Optimization*, second edition, Chapter 4 and Chapter 9. -/
theorem measurable_onsGram_past {Ω 𝒵 : Type*} [MeasurableSpace 𝒵]
    {K : Set (EuclideanSpace ℝ ι)} (hKcvx : Convex ℝ K)
    {Z : ℕ → Ω → 𝒵} {g : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι}
    (hg : Measurable (Function.uncurry g)) (γ ε : ℝ)
    (x0 : EuclideanSpace ℝ ι) (t : ℕ) :
    Measurable[pastSigma Z t]
      (fun ω => onsGram K (fun s x => g x (Z s ω)) γ ε x0 t)
  := by
  exact (measurable_onsJoint_past hKcvx hg γ ε x0 t).1

/-- The iterate process is past-measurable:
`Measurable[pastSigma Z t] fun ω => onsIter K (fun s x => g x (Z s ω)) γ ε x0 t` when
`Convex ℝ K` and `Measurable (Function.uncurry g)`. Elad Hazan,
*Introduction to Online Convex Optimization*, second edition, Chapter 4 and Chapter 9. -/
theorem measurable_onsIter_past {Ω 𝒵 : Type*} [MeasurableSpace 𝒵]
    {K : Set (EuclideanSpace ℝ ι)} (hKcvx : Convex ℝ K)
    {Z : ℕ → Ω → 𝒵} {g : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι}
    (hg : Measurable (Function.uncurry g)) (γ ε : ℝ)
    (x0 : EuclideanSpace ℝ ι) (t : ℕ) :
    Measurable[pastSigma Z t]
      (fun ω => onsIter K (fun s x => g x (Z s ω)) γ ε x0 t)
  := by
  exact (measurable_onsJoint_past hKcvx hg γ ε x0 t).2

private theorem convexOn_of_expConcave {E : Type*} [AddCommGroup E]
    [Module ℝ E] {K : Set E} {f : E → ℝ} {α : ℝ} (hα : 0 < α)
    (h : ConcaveOn ℝ K fun z => Real.exp (-(α * f z))) :
    ConvexOn ℝ K f := by
  refine ⟨h.1, fun x hx y hy a b ha hb hab => ?_⟩
  have h2 := h.2 hx hy ha hb hab
  have hgm := geom_mean_le_arith_mean2_weighted ha hb
    (Real.exp_pos (-(α * f x))).le (Real.exp_pos (-(α * f y))).le hab
  simp only [smul_eq_mul] at h2 ⊢
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at hgm
  have hexp := Real.exp_le_exp.1 (hgm.trans h2)
  nlinarith

/-- Expected risk of the averaged Online Newton Step iterates:
`∫ ω, risk ℓ ν (T⁻¹ • ∑ t ∈ range T, onsIter …) ∂μ ≤ risk ℓ ν u + 2 * (1 / α + G * D) *
d * log T / T` with `d = Fintype.card ι`, `γ = min (1 / (G * D)) α / 2` and
`ε = 1 / (γ ^ 2 * D ^ 2)`, when `IsCompact K`, `Measurable (Function.uncurry ℓ)`,
`0 < α`, `0 < G`, `0 < D`, `∀ z, ConcaveOn ℝ K fun w => exp (-(α * ℓ w z))`,
`Metric.diam K ≤ D`, `∀ w ∈ K, ∀ z, |ℓ w z| ≤ M`, measurable independent `Z` with
`μ.map (Z t) = ν`, `Measurable (Function.uncurry g)`,
`∀ w ∈ K, ∀ z, ∀ v ∈ K, ℓ w z + ⟪g w z, v - w⟫ ≤ ℓ v z`, `‖g w z‖ ≤ G` on `K`,
`x0 ∈ K`, `u ∈ K` and `4 ≤ T`. Elad Hazan,
*Introduction to Online Convex Optimization*, second edition, Chapter 4 and Chapter 9. -/
theorem integral_risk_ons_average_le {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure 𝒵} [IsProbabilityMeasure ν]
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    {ℓ : EuclideanSpace ℝ ι → 𝒵 → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    {α G D M : ℝ} (hα : 0 < α) (hG0 : 0 < G) (hD0 : 0 < D)
    (hexp : ∀ z, ConcaveOn ℝ K fun w => Real.exp (-(α * ℓ w z)))
    (hD : Metric.diam K ≤ D)
    (hbd : ∀ w ∈ K, ∀ z, |ℓ w z| ≤ M)
    {Z : ℕ → Ω → 𝒵} (hZ : ∀ t, Measurable (Z t)) (hind : iIndepFun Z μ)
    (hlaw : ∀ t, μ.map (Z t) = ν)
    {g : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι}
    (hg : Measurable (Function.uncurry g))
    (hsub : ∀ w ∈ K, ∀ z, ∀ v ∈ K, ℓ w z + ⟪g w z, v - w⟫_ℝ ≤ ℓ v z)
    (hgb : ∀ w ∈ K, ∀ z, ‖g w z‖ ≤ G)
    {x0 u : EuclideanSpace ℝ ι} (hx0 : x0 ∈ K) (hu : u ∈ K)
    {T : ℕ} (hT : 4 ≤ T) :
    ∫ ω, risk ℓ ν ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T,
        onsIter K (fun s x => g x (Z s ω))
          (min (1 / (G * D)) α / 2)
          (1 / ((min (1 / (G * D)) α / 2) ^ 2 * D ^ 2)) x0 t) ∂μ
      ≤ risk ℓ ν u + 2 * (1 / α + G * D) * Fintype.card ι * Real.log T / T
  := by
  obtain ⟨z0⟩ := nonempty_of_isProbabilityMeasure ν
  have hKcvx : Convex ℝ K := (hexp z0).1
  have hconv : ∀ z, ConvexOn ℝ K fun w => ℓ w z :=
    fun z => convexOn_of_expConcave hα (hexp z)
  have hεpos : 0 < 1 / ((min (1 / (G * D)) α / 2) ^ 2 * D ^ 2) := by
    apply one_div_pos.mpr
    positivity
  have hTpos : 0 < T := by omega
  have hwK : ∀ t ω, onsIter K (fun s x => g x (Z s ω))
      (min (1 / (G * D)) α / 2)
      (1 / ((min (1 / (G * D)) α / 2) ^ 2 * D ^ 2)) x0 t ∈ K :=
    fun t ω => onsIter_mem hK hεpos _ _ hx0 t
  have hwpast : ∀ t, Measurable[pastSigma Z t]
      (fun ω => onsIter K (fun s x => g x (Z s ω))
        (min (1 / (G * D)) α / 2)
        (1 / ((min (1 / (G * D)) α / 2) ^ 2 * D ^ 2)) x0 t) :=
    fun t => measurable_onsIter_past hKcvx hg _ _ x0 t
  have hreg : ∀ ω, ∑ t ∈ Finset.range T,
      (ℓ (onsIter K (fun s x => g x (Z s ω))
        (min (1 / (G * D)) α / 2)
        (1 / ((min (1 / (G * D)) α / 2) ^ 2 * D ^ 2)) x0 t) (Z t ω) -
        ℓ u (Z t ω)) ≤
      2 * (1 / α + G * D) * Fintype.card ι * Real.log T := by
    intro ω
    have hrun_ω := isONSRun_onsIter hK hεpos
      (fun s x => g x (Z s ω)) (min (1 / (G * D)) α / 2) hx0
    have hmem_ω : ∀ t, onsIter K (fun s x => g x (Z s ω))
        (min (1 / (G * D)) α / 2)
        (1 / ((min (1 / (G * D)) α / 2) ^ 2 * D ^ 2)) x0 t ∈ K :=
      fun t => onsIter_mem hK hεpos _ _ hx0 t
    exact ons_regret_le_hazan hα hG0 hD0
      (fun t => hexp (Z t ω)) hK.isBounded hD
      (fun t z hz => hsub _ (hmem_ω t) (Z t ω) z hz)
      (fun t => hgb _ (hmem_ω t) (Z t ω))
      hrun_ω hu hT
  exact integral_risk_average_le hKcvx hℓ hconv hbd hZ hind hlaw hwK hwpast
    hu hTpos hreg

/-- High-probability risk of the averaged Online Newton Step iterates:
`μ.real {ω | risk ℓ ν u + 2 * (1 / α + G * D) * d * log T / T +
(b - a) * √(8 * log (1 / δ) / T) < risk ℓ ν (T⁻¹ • ∑ t ∈ range T, onsIter …)} ≤ δ`
with `d = Fintype.card ι`, `γ = min (1 / (G * D)) α / 2` and `ε = 1 / (γ ^ 2 * D ^ 2)`,
when `IsCompact K`, `Measurable (Function.uncurry ℓ)`, `0 < α`, `0 < G`, `0 < D`,
`∀ z, ConcaveOn ℝ K fun w => exp (-(α * ℓ w z))`, `Metric.diam K ≤ D`,
`∀ w ∈ K, ∀ z, ℓ w z ∈ Set.Icc a b`, measurable independent `Z` with `μ.map (Z t) = ν`,
`Measurable (Function.uncurry g)`, `ℓ w z + ⟪g w z, v - w⟫ ≤ ℓ v z` and `‖g‖ ≤ G` on `K`,
`x0 ∈ K`, `u ∈ K`, `4 ≤ T` and `0 < δ`. Elad Hazan,
*Introduction to Online Convex Optimization*, second edition, Chapter 4 and Chapter 9. -/
theorem measureReal_risk_ons_average_gt_le {Ω 𝒵 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒵]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure 𝒵} [IsProbabilityMeasure ν]
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    {ℓ : EuclideanSpace ℝ ι → 𝒵 → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    {α G D a b : ℝ} (hα : 0 < α) (hG0 : 0 < G) (hD0 : 0 < D)
    (hexp : ∀ z, ConcaveOn ℝ K fun w => Real.exp (-(α * ℓ w z)))
    (hD : Metric.diam K ≤ D)
    (hIcc : ∀ w ∈ K, ∀ z, ℓ w z ∈ Set.Icc a b)
    {Z : ℕ → Ω → 𝒵} (hZ : ∀ t, Measurable (Z t)) (hind : iIndepFun Z μ)
    (hlaw : ∀ t, μ.map (Z t) = ν)
    {g : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι}
    (hg : Measurable (Function.uncurry g))
    (hsub : ∀ w ∈ K, ∀ z, ∀ v ∈ K, ℓ w z + ⟪g w z, v - w⟫_ℝ ≤ ℓ v z)
    (hgb : ∀ w ∈ K, ∀ z, ‖g w z‖ ≤ G)
    {x0 u : EuclideanSpace ℝ ι} (hx0 : x0 ∈ K) (hu : u ∈ K)
    {T : ℕ} (hT : 4 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) :
    μ.real {ω | risk ℓ ν u +
        2 * (1 / α + G * D) * Fintype.card ι * Real.log T / T +
        (b - a) * √(8 * Real.log (1 / δ) / T)
      < risk ℓ ν ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T,
        onsIter K (fun s x => g x (Z s ω))
          (min (1 / (G * D)) α / 2)
          (1 / ((min (1 / (G * D)) α / 2) ^ 2 * D ^ 2)) x0 t)} ≤ δ
  := by
  obtain ⟨z0⟩ := nonempty_of_isProbabilityMeasure ν
  have hKcvx : Convex ℝ K := (hexp z0).1
  have hconv : ∀ z, ConvexOn ℝ K fun w => ℓ w z :=
    fun z => convexOn_of_expConcave hα (hexp z)
  have hεpos : 0 < 1 / ((min (1 / (G * D)) α / 2) ^ 2 * D ^ 2) := by
    apply one_div_pos.mpr
    positivity
  have hTpos : 0 < T := by omega
  have hwK : ∀ t ω, onsIter K (fun s x => g x (Z s ω))
      (min (1 / (G * D)) α / 2)
      (1 / ((min (1 / (G * D)) α / 2) ^ 2 * D ^ 2)) x0 t ∈ K :=
    fun t ω => onsIter_mem hK hεpos _ _ hx0 t
  have hwpast : ∀ t, Measurable[pastSigma Z t]
      (fun ω => onsIter K (fun s x => g x (Z s ω))
        (min (1 / (G * D)) α / 2)
        (1 / ((min (1 / (G * D)) α / 2) ^ 2 * D ^ 2)) x0 t) :=
    fun t => measurable_onsIter_past hKcvx hg _ _ x0 t
  have hreg : ∀ ω, ∑ t ∈ Finset.range T,
      (ℓ (onsIter K (fun s x => g x (Z s ω))
        (min (1 / (G * D)) α / 2)
        (1 / ((min (1 / (G * D)) α / 2) ^ 2 * D ^ 2)) x0 t) (Z t ω) -
        ℓ u (Z t ω)) ≤
      2 * (1 / α + G * D) * Fintype.card ι * Real.log T := by
    intro ω
    have hrun_ω := isONSRun_onsIter hK hεpos
      (fun s x => g x (Z s ω)) (min (1 / (G * D)) α / 2) hx0
    have hmem_ω : ∀ t, onsIter K (fun s x => g x (Z s ω))
        (min (1 / (G * D)) α / 2)
        (1 / ((min (1 / (G * D)) α / 2) ^ 2 * D ^ 2)) x0 t ∈ K :=
      fun t => onsIter_mem hK hεpos _ _ hx0 t
    exact ons_regret_le_hazan hα hG0 hD0
      (fun t => hexp (Z t ω)) hK.isBounded hD
      (fun t z hz => hsub _ (hmem_ω t) (Z t ω) z hz)
      (fun t => hgb _ (hmem_ω t) (Z t ω))
      hrun_ω hu hT
  exact measureReal_risk_average_gt_le hKcvx hℓ hconv hIcc hZ hind hlaw hwK
    hwpast hu hTpos hreg hδ0

/-- High-probability risk for `[0, 1]` losses:
`μ.real {ω | risk ℓ ν u + 2 * (1 / α + G * D) * d * log T / T +
√(8 * log (2 / δ) / T) < risk ℓ ν (T⁻¹ • ∑ t ∈ range T, onsIter …)} ≤ δ` with
`d = Fintype.card ι`, `γ = min (1 / (G * D)) α / 2` and `ε = 1 / (γ ^ 2 * D ^ 2)`, when
`IsCompact K`, `Measurable (Function.uncurry ℓ)`, `0 < α`, `0 < G`, `0 < D`,
`∀ z, ConcaveOn ℝ K fun w => exp (-(α * ℓ w z))`, `Metric.diam K ≤ D`,
`∀ w ∈ K, ∀ z, ℓ w z ∈ Set.Icc (0 : ℝ) 1`, measurable independent `Z` with
`μ.map (Z t) = ν`, `Measurable (Function.uncurry g)`,
`ℓ w z + ⟪g w z, v - w⟫ ≤ ℓ v z` and `‖g‖ ≤ G` on `K`, `x0 ∈ K`, `u ∈ K`, `4 ≤ T`
and `0 < δ`. Elad Hazan,
*Introduction to Online Convex Optimization*, second edition, Chapter 4 and Chapter 9. -/
theorem measureReal_risk_ons_average_gt_le_zero_one {Ω 𝒵 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒵]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure 𝒵} [IsProbabilityMeasure ν]
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    {ℓ : EuclideanSpace ℝ ι → 𝒵 → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    {α G D : ℝ} (hα : 0 < α) (hG0 : 0 < G) (hD0 : 0 < D)
    (hexp : ∀ z, ConcaveOn ℝ K fun w => Real.exp (-(α * ℓ w z)))
    (hD : Metric.diam K ≤ D)
    (h01 : ∀ w ∈ K, ∀ z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    {Z : ℕ → Ω → 𝒵} (hZ : ∀ t, Measurable (Z t)) (hind : iIndepFun Z μ)
    (hlaw : ∀ t, μ.map (Z t) = ν)
    {g : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι}
    (hg : Measurable (Function.uncurry g))
    (hsub : ∀ w ∈ K, ∀ z, ∀ v ∈ K, ℓ w z + ⟪g w z, v - w⟫_ℝ ≤ ℓ v z)
    (hgb : ∀ w ∈ K, ∀ z, ‖g w z‖ ≤ G)
    {x0 u : EuclideanSpace ℝ ι} (hx0 : x0 ∈ K) (hu : u ∈ K)
    {T : ℕ} (hT : 4 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) :
    μ.real {ω | risk ℓ ν u +
        2 * (1 / α + G * D) * Fintype.card ι * Real.log T / T +
        √(8 * Real.log (2 / δ) / T)
      < risk ℓ ν ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T,
        onsIter K (fun s x => g x (Z s ω))
          (min (1 / (G * D)) α / 2)
          (1 / ((min (1 / (G * D)) α / 2) ^ 2 * D ^ 2)) x0 t)} ≤ δ
  := by
  obtain ⟨z0⟩ := nonempty_of_isProbabilityMeasure ν
  have hKcvx : Convex ℝ K := (hexp z0).1
  have hconv : ∀ z, ConvexOn ℝ K fun w => ℓ w z :=
    fun z => convexOn_of_expConcave hα (hexp z)
  have hεpos : 0 < 1 / ((min (1 / (G * D)) α / 2) ^ 2 * D ^ 2) := by
    apply one_div_pos.mpr
    positivity
  have hTpos : 0 < T := by omega
  have hwK : ∀ t ω, onsIter K (fun s x => g x (Z s ω))
      (min (1 / (G * D)) α / 2)
      (1 / ((min (1 / (G * D)) α / 2) ^ 2 * D ^ 2)) x0 t ∈ K :=
    fun t ω => onsIter_mem hK hεpos _ _ hx0 t
  have hwpast : ∀ t, Measurable[pastSigma Z t]
      (fun ω => onsIter K (fun s x => g x (Z s ω))
        (min (1 / (G * D)) α / 2)
        (1 / ((min (1 / (G * D)) α / 2) ^ 2 * D ^ 2)) x0 t) :=
    fun t => measurable_onsIter_past hKcvx hg _ _ x0 t
  have hreg : ∀ ω, ∑ t ∈ Finset.range T,
      (ℓ (onsIter K (fun s x => g x (Z s ω))
        (min (1 / (G * D)) α / 2)
        (1 / ((min (1 / (G * D)) α / 2) ^ 2 * D ^ 2)) x0 t) (Z t ω) -
        ℓ u (Z t ω)) ≤
      2 * (1 / α + G * D) * Fintype.card ι * Real.log T := by
    intro ω
    have hrun_ω := isONSRun_onsIter hK hεpos
      (fun s x => g x (Z s ω)) (min (1 / (G * D)) α / 2) hx0
    have hmem_ω : ∀ t, onsIter K (fun s x => g x (Z s ω))
        (min (1 / (G * D)) α / 2)
        (1 / ((min (1 / (G * D)) α / 2) ^ 2 * D ^ 2)) x0 t ∈ K :=
      fun t => onsIter_mem hK hεpos _ _ hx0 t
    exact ons_regret_le_hazan hα hG0 hD0
      (fun t => hexp (Z t ω)) hK.isBounded hD
      (fun t z hz => hsub _ (hmem_ω t) (Z t ω) z hz)
      (fun t => hgb _ (hmem_ω t) (Z t ω))
      hrun_ω hu hT
  exact measureReal_risk_average_gt_le_zero_one hKcvx hℓ hconv h01 hZ hind
    hlaw hwK hwpast hu hTpos hreg hδ0

end CSLibExt.MachineLearning.OnlineNewtonToBatch
