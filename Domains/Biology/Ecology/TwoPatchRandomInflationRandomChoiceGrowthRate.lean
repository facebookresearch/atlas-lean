/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Domains.Biology.Ecology.TwoPatchRandomInflation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import MathlibExt.Analysis.Asymptotics.BoundedDeviationRatio

/-!
# Inflation of the two-patch model under random choices of the growth rates

In the two-patch model of `Domains.Biology.Ecology.TwoPatchPeriodicInflation`, with symmetric
dispersal rate `m`, every `T > 0` units of time each patch independently draws its growth rate,
`1 - ε` with probability `pᵢ` and `-(1 + ε)` otherwise. The module proves the result of Benaïm,
Lobry, Sari and Strickler on this model (their Lemma 2.14 and Propositions 2.15 and 2.16), for
`0 < ε < 1` and `p₁, p₂ ∈ (0, 1)`.

## Main statements

* `randomChoice_growthRate`: the almost sure growth rate `Λ(m, T)` of both densities exists for
  all `m, T > 0`, for positive initial densities; with
  `χ = p₁ (1 - p₂) + p₂ (1 - p₁) + p₁ + p₂ - 1 - ε`, it is negative for all `m, T > 0` when
  `χ < 0`, and when `χ > 0` there is `m* > 0` such that it is positive for every `m ∈ (0, m*)`
  and all large `T`.

## Implementation notes

Over one period the model is linear with constant rates, and its explicit flow has positive
coefficients. Hence the densities at the switching times are products of i.i.d. positive
matrices applied to the initial value. For blocks of `K` periods, the logarithm of the total
density grows by a quantity within a constant (independent of `K`) of the growth of the block
started from `(1, 1)`; these block growths are i.i.d., so the strong law of large numbers shows
that the growth rate along the block starts is within `C / K` of its mean divided by `K`. Letting
`K → ∞` gives the almost sure growth rate. The sign statements follow from the upper bound
`e^{(max r) T}` and, for `m ≤ 1` and `m T ≥ 1`, the lower bound `e^{(max r - m) T} m / 8` for the
growth factor of the total density over one period with growth rates `r = (r₁, r₂)`, and from
the strong law for `max (z₁ⁿ, z₂ⁿ)`, whose mean is `χ + ε`.

## References

* M. Benaïm, C. Lobry, T. Sari and E. Strickler, *Untangling the role of temporal and spatial
  variations in persistence of populations*, Theoretical Population Biology 154 (2023), 1–26,
  https://doi.org/10.1016/j.tpb.2023.07.003; numbering of arXiv:2111.12633v2: Section 2.4,
  Lemma 2.14 and Propositions 2.15 and 2.16.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.TwoPatchRandomInflationWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open Domains.Biology.Ecology.TwoPatchPeriodicInflation (IsTwoPatchSolution)

/-! ### The flow with constant growth rates -/

-- The frequency `√(((a - b) / 2)² + m²)` of the flow with constant growth rates `a`, `b`.
private noncomputable def omg (a b m : ℝ) : ℝ := √(((a - b) / 2) ^ 2 + m ^ 2)

-- The coefficients of the flow over a time `s`.
private noncomputable def cA (a b m s : ℝ) : ℝ :=
  Real.exp (((a + b) / 2 - m) * s) *
    (Real.cosh (omg a b m * s) + Real.sinh (omg a b m * s) / omg a b m * ((a - b) / 2))

private noncomputable def cB (a b m s : ℝ) : ℝ :=
  Real.exp (((a + b) / 2 - m) * s) * (Real.sinh (omg a b m * s) / omg a b m * m)

private noncomputable def cD (a b m s : ℝ) : ℝ :=
  Real.exp (((a + b) / 2 - m) * s) *
    (Real.cosh (omg a b m * s) - Real.sinh (omg a b m * s) / omg a b m * ((a - b) / 2))

-- The flow over a time `s` of the two-patch model with constant growth rates `a`, `b`.
private noncomputable def flow (a b m s : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (cA a b m s * x.1 + cB a b m s * x.2, cB a b m s * x.1 + cD a b m s * x.2)

private def field (a b m : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (a * x.1 + m * (x.2 - x.1), b * x.2 + m * (x.1 - x.2))

private lemma omg_pos {m : ℝ} (hm : 0 < m) (a b : ℝ) : 0 < omg a b m :=
  Real.sqrt_pos.2 (by positivity)

private lemma omg_sq (a b m : ℝ) : omg a b m ^ 2 = ((a - b) / 2) ^ 2 + m ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma abs_le_omg (a b m : ℝ) : |(a - b) / 2| ≤ omg a b m :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg m])

private lemma le_omg (a b m : ℝ) : m ≤ omg a b m :=
  (le_abs_self m).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg ((a - b) / 2)]))

private lemma flow_zero (a b m : ℝ) (x : ℝ × ℝ) : flow a b m 0 x = x := by
  simp [flow, cA, cB, cD]

private lemma hasDerivAt_flow {m : ℝ} (hm : 0 < m) (a b : ℝ) (x : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun s => flow a b m s x) (field a b m (flow a b m s x)) s := by
  have hω := omg_pos hm a b
  have hω2 := omg_sq a b m
  have he : HasDerivAt (fun s => Real.exp (((a + b) / 2 - m) * s))
      (Real.exp (((a + b) / 2 - m) * s) * ((a + b) / 2 - m)) s := by
    simpa using ((hasDerivAt_id s).const_mul ((a + b) / 2 - m)).exp
  have hc : HasDerivAt (fun s => Real.cosh (omg a b m * s))
      (Real.sinh (omg a b m * s) / omg a b m * (((a - b) / 2) ^ 2 + m ^ 2)) s := by
    refine (((hasDerivAt_id s).const_mul (omg a b m)).cosh).congr_deriv ?_
    rw [← hω2]
    simp only [id, mul_one]
    field_simp
  have hq : HasDerivAt (fun s => Real.sinh (omg a b m * s) / omg a b m)
      (Real.cosh (omg a b m * s)) s := by
    refine ((((hasDerivAt_id s).const_mul (omg a b m)).sinh).div_const (omg a b m)).congr_deriv ?_
    simp only [id, mul_one]
    field_simp
  have hA := he.mul (hc.add (hq.mul_const ((a - b) / 2)))
  have hB := he.mul (hq.mul_const m)
  have hD := he.mul (hc.sub (hq.mul_const ((a - b) / 2)))
  have h1 := (hA.mul_const x.1).add (hB.mul_const x.2)
  have h2 := (hB.mul_const x.1).add (hD.mul_const x.2)
  refine (h1.prodMk h2).congr_deriv ?_
  simp only [field, flow, cA, cB, cD, Prod.mk.injEq, Pi.add_apply, Pi.sub_apply]
  constructor <;> ring

/-! ### Uniqueness on one period -/

private lemma lipschitzWith_field (a b m : ℝ) : ∃ K, LipschitzWith K (field a b m) := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((a - m) • ContinuousLinearMap.fst ℝ ℝ ℝ + m • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (m • ContinuousLinearMap.fst ℝ ℝ ℝ + (b - m) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : field a b m = L := by
    funext x
    ext <;> simp [field, L] <;> ring
  exact ⟨‖L‖₊, hL ▸ L.lipschitzWith⟩

-- A solution with constant growth rates on `[c, d]` is the explicit flow from its value at `c`.
private lemma eqOn_flow {a b m c d : ℝ} (hm : 0 < m) {x : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn x (Icc c d))
    (hderiv : ∀ t ∈ Ico c d, HasDerivWithinAt x (field a b m (x t)) (Ici t) t) :
    ∀ t ∈ Icc c d, x t = flow a b m (t - c) (x c) := by
  obtain ⟨K, hK⟩ := lipschitzWith_field a b m
  have hg : ∀ t, HasDerivAt (fun t => flow a b m (t - c) (x c))
      (field a b m (flow a b m (t - c) (x c))) t := fun t =>
    (hasDerivAt_flow hm a b (x c) (t - c)).comp_sub_const t c
  intro t ht
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => field a b m) (s := fun _ => univ)
    (K := K) (fun _ _ => hK.lipschitzOnWith) hcont hderiv (fun _ _ => mem_univ _)
    (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => (hg t).hasDerivWithinAt)
    (fun _ _ => mem_univ _) (by simp [flow_zero]) ht

/-! ### Bounds for the flow -/

private lemma coef_bounds {a b m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) :
    Real.exp (((a + b) / 2 - m - omg a b m) * s) ≤ cA a b m s ∧
      Real.exp (((a + b) / 2 - m - omg a b m) * s) ≤ cD a b m s ∧ 0 ≤ cB a b m s ∧
      cA a b m s ≤ Real.exp (((a + b) / 2 - m + omg a b m) * s) ∧
      cB a b m s ≤ Real.exp (((a + b) / 2 - m + omg a b m) * s) ∧
      cD a b m s ≤ Real.exp (((a + b) / 2 - m + omg a b m) * s) := by
  have hω := omg_pos hm a b
  have hδ := abs_le_omg a b m
  have hmω := le_omg a b m
  set ω := omg a b m
  set E := Real.exp (((a + b) / 2 - m) * s)
  have hE : 0 < E := Real.exp_pos _
  have hS : 0 ≤ Real.sinh (ω * s) := Real.sinh_nonneg_iff.2 (by positivity)
  set q := Real.sinh (ω * s) / ω
  have hq : 0 ≤ q := div_nonneg hS hω.le
  have hqω : q * ω = Real.sinh (ω * s) := div_mul_cancel₀ _ hω.ne'
  have hqδ : |q * ((a - b) / 2)| ≤ Real.sinh (ω * s) := by
    rw [abs_mul, abs_of_nonneg hq, ← hqω]
    exact mul_le_mul_of_nonneg_left hδ hq
  have hqm : q * m ≤ Real.sinh (ω * s) := by
    rw [← hqω]
    exact mul_le_mul_of_nonneg_left hmω hq
  have hlo : Real.exp (((a + b) / 2 - m - ω) * s) =
      E * (Real.cosh (ω * s) - Real.sinh (ω * s)) := by
    rw [Real.cosh_sub_sinh, ← Real.exp_add]
    ring_nf
  have hhi : Real.exp (((a + b) / 2 - m + ω) * s) =
      E * (Real.cosh (ω * s) + Real.sinh (ω * s)) := by
    rw [Real.cosh_add_sinh, ← Real.exp_add]
    ring_nf
  obtain ⟨h1, h2⟩ := abs_le.1 hqδ
  have hcs : 0 ≤ Real.cosh (ω * s) := (Real.cosh_pos _).le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlo]
    change E * (Real.cosh (ω * s) - Real.sinh (ω * s)) ≤ E * (Real.cosh (ω * s) + q * ((a - b) / 2))
    exact mul_le_mul_of_nonneg_left (by linarith) hE.le
  · rw [hlo]
    change E * (Real.cosh (ω * s) - Real.sinh (ω * s)) ≤ E * (Real.cosh (ω * s) - q * ((a - b) / 2))
    exact mul_le_mul_of_nonneg_left (by linarith) hE.le
  · change 0 ≤ E * (q * m)
    exact mul_nonneg hE.le (mul_nonneg hq hm.le)
  · rw [hhi]
    change E * (Real.cosh (ω * s) + q * ((a - b) / 2)) ≤ E * (Real.cosh (ω * s) + Real.sinh (ω * s))
    exact mul_le_mul_of_nonneg_left (by linarith) hE.le
  · rw [hhi]
    change E * (q * m) ≤ E * (Real.cosh (ω * s) + Real.sinh (ω * s))
    exact mul_le_mul_of_nonneg_left (by linarith) hE.le
  · rw [hhi]
    change E * (Real.cosh (ω * s) - q * ((a - b) / 2)) ≤ E * (Real.cosh (ω * s) + Real.sinh (ω * s))
    exact mul_le_mul_of_nonneg_left (by linarith) hE.le

private lemma flow_mono {a b m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) {x y : ℝ × ℝ} (hxy : x ≤ y) :
    flow a b m s x ≤ flow a b m s y := by
  obtain ⟨hA, hD, hB, -⟩ := coef_bounds (a := a) (b := b) hm hs
  have hA0 := (Real.exp_pos _).le.trans hA
  have hD0 := (Real.exp_pos _).le.trans hD
  obtain ⟨h1, h2⟩ := Prod.le_def.1 hxy
  exact Prod.le_def.2 ⟨add_le_add (mul_le_mul_of_nonneg_left h1 hA0)
    (mul_le_mul_of_nonneg_left h2 hB), add_le_add (mul_le_mul_of_nonneg_left h1 hB)
    (mul_le_mul_of_nonneg_left h2 hD0)⟩

private lemma flow_nonneg {a b m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) {x : ℝ × ℝ} (hx : 0 ≤ x) :
    0 ≤ flow a b m s x := by
  have h := flow_mono (a := a) (b := b) hm hs hx
  have h0 : flow a b m s 0 = 0 := by ext <;> simp [flow]
  rwa [h0] at h

private lemma flow_smul (a b m s c : ℝ) (x : ℝ × ℝ) :
    flow a b m s (c • x) = c • flow a b m s x := by
  ext <;> simp [flow] <;> ring

-- The total density grows at most at the larger growth rate.
private lemma sum_flow_le {a b m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) {y : ℝ × ℝ} (hy : 0 ≤ y) :
    (flow a b m s y).1 + (flow a b m s y).2 ≤ Real.exp (max a b * s) * (y.1 + y.2) := by
  set R := max a b
  have hd : ∀ r, HasDerivAt
      (fun r => Real.exp (-(R * r)) * ((flow a b m r y).1 + (flow a b m r y).2))
      (Real.exp (-(R * r)) * (-R) * ((flow a b m r y).1 + (flow a b m r y).2) +
        Real.exp (-(R * r)) * ((field a b m (flow a b m r y)).1 +
          (field a b m (flow a b m r y)).2)) r := by
    intro r
    have hf := hasDerivAt_flow hm a b y r
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := flow a b m r y)).comp_hasDerivAt r hf
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := flow a b m r y)).comp_hasDerivAt r hf
    have he : HasDerivAt (fun r => Real.exp (-(R * r))) (Real.exp (-(R * r)) * (-R)) r := by
      simpa using ((hasDerivAt_id r).const_mul R).neg.exp
    exact he.mul (h1.add h2)
  have hanti : AntitoneOn
      (fun r => Real.exp (-(R * r)) * ((flow a b m r y).1 + (flow a b m r y).2)) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun r _ => (hd r).continuousAt.continuousWithinAt
    · exact fun r _ => (hd r).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro r hr
      rw [(hd r).deriv]
      obtain ⟨p1, p2⟩ := Prod.le_def.1 (flow_nonneg (a := a) (b := b) hm (le_of_lt hr) hy)
      simp only [Prod.fst_zero, Prod.snd_zero] at p1 p2
      simp only [field]
      have hR1 : a ≤ R := le_max_left a b
      have hR2 : b ≤ R := le_max_right a b
      have he := Real.exp_pos (-(R * r))
      nlinarith [mul_nonneg he.le (mul_nonneg (sub_nonneg.2 hR1) p1),
        mul_nonneg he.le (mul_nonneg (sub_nonneg.2 hR2) p2)]
  have h := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hs) hs
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul, flow_zero] at h
  have he : Real.exp (R * s) * Real.exp (-(R * s)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hpos := Real.exp_pos (R * s)
  calc (flow a b m s y).1 + (flow a b m s y).2
      = Real.exp (R * s) * (Real.exp (-(R * s)) * ((flow a b m s y).1 + (flow a b m s y).2)) := by
        rw [← mul_assoc, he, one_mul]
    _ ≤ Real.exp (R * s) * (y.1 + y.2) := mul_le_mul_of_nonneg_left h hpos.le

private lemma exp_div_four_le_sinh {x : ℝ} (hx : 1 ≤ x) : Real.exp x / 4 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have h2 : 2 ≤ Real.exp x * Real.exp x := by
    rw [← Real.exp_add]
    linarith [Real.add_one_le_exp (x + x)]
  have h1 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]
    simp
  have hp := Real.exp_pos x
  nlinarith

private lemma exp_div_two_le_cosh (x : ℝ) : Real.exp x / 2 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-x)]

-- Over a long period, the total density grows at least at the larger growth rate minus `m`,
-- up to the factor `m / 8`.
private lemma le_sum_flow {a b m T : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hab : |a - b| ≤ 2)
    (hmT : 1 ≤ m * T) {y : ℝ × ℝ} (hy : 0 ≤ y) :
    m / 8 * Real.exp ((max a b - m) * T) * (y.1 + y.2) ≤
      (flow a b m T y).1 + (flow a b m T y).2 := by
  have hω := omg_pos hm a b
  have hω2 := omg_sq a b m
  have hmω := le_omg a b m
  have hδω := abs_le_omg a b m
  have hT : 0 < T := by
    by_contra h
    nlinarith [not_lt.1 h]
  have hδ2 : ((a - b) / 2) ^ 2 ≤ 1 := by
    have := sq_abs (a - b)
    nlinarith [abs_nonneg (a - b)]
  have hω2le : omg a b m ≤ 2 := by nlinarith
  have hωT : 1 ≤ omg a b m * T := hmT.trans (mul_le_mul_of_nonneg_right hmω hT.le)
  obtain ⟨y1, y2⟩ := Prod.le_def.1 hy
  simp only [Prod.fst_zero, Prod.snd_zero] at y1 y2
  obtain ⟨p1, p2⟩ := Prod.le_def.1 (flow_nonneg (a := a) (b := b) hm hT.le hy)
  simp only [Prod.fst_zero, Prod.snd_zero] at p1 p2
  set ω := omg a b m
  set E := Real.exp (((a + b) / 2 - m) * T)
  set X := Real.exp (ω * T)
  set G := Real.exp ((max a b - m) * T)
  have hE : 0 < E := Real.exp_pos _
  have hX : 0 < X := Real.exp_pos _
  have hEX : 0 ≤ E * X := (mul_pos hE hX).le
  have hC : X / 2 ≤ Real.cosh (ω * T) := exp_div_two_le_cosh (ω * T)
  have hS : X / 4 ≤ Real.sinh (ω * T) := exp_div_four_le_sinh hωT
  have hS0 : 0 ≤ Real.sinh (ω * T) := Real.sinh_nonneg_iff.2 (by positivity)
  have hq0 : 0 ≤ Real.sinh (ω * T) / ω := div_nonneg hS0 hω.le
  have hq : X / 8 ≤ Real.sinh (ω * T) / ω := by
    rw [le_div_iff₀ hω]
    have := mul_le_mul_of_nonneg_left hω2le (by positivity : (0 : ℝ) ≤ X / 8)
    linarith
  have hcB : E * (X / 8 * m) ≤ cB a b m T :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq hm.le) hE.le
  have hEexp : E * X = Real.exp (((a + b) / 2 - m + ω) * T) := by
    rw [← Real.exp_add]
    ring_nf
  have hG : ∀ c, c - m ≤ (a + b) / 2 - m + ω → max a b = c → G ≤ E * X := by
    intro c hc hmax
    rw [hEexp]
    exact Real.exp_le_exp.2 (by rw [hmax]; exact mul_le_mul_of_nonneg_right hc hT.le)
  have k2 : ∀ c, c - m ≤ (a + b) / 2 - m + ω → max a b = c → m / 8 * G ≤ cB a b m T := by
    intro c hc hmax
    calc m / 8 * G ≤ m / 8 * (E * X) :=
          mul_le_mul_of_nonneg_left (hG c hc hmax) (by positivity)
      _ = E * (X / 8 * m) := by ring
      _ ≤ cB a b m T := hcB
  have k1 : ∀ c, c - m ≤ (a + b) / 2 - m + ω → max a b = c → ∀ K, E * (X / 2) ≤ K →
      m / 8 * G ≤ K := by
    intro c hc hmax K hK
    calc m / 8 * G ≤ m / 8 * (E * X) :=
          mul_le_mul_of_nonneg_left (hG c hc hmax) (by positivity)
      _ ≤ E * (X / 2) := by nlinarith [mul_le_mul_of_nonneg_right hm1 hEX]
      _ ≤ K := hK
  rcases le_total b a with h | h
  · have hδ : 0 ≤ (a - b) / 2 := by linarith
    have hc : a - m ≤ (a + b) / 2 - m + ω := by
      rw [abs_of_nonneg hδ] at hδω
      linarith
    have hcA : E * (X / 2) ≤ cA a b m T :=
      mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hq0 hδ]) hE.le
    have hfirst : m / 8 * G * (y.1 + y.2) ≤ (flow a b m T y).1 := by
      change _ ≤ cA a b m T * y.1 + cB a b m T * y.2
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (k1 a hc (max_eq_left h) _ hcA) y1)
        (mul_le_mul_of_nonneg_right (k2 a hc (max_eq_left h)) y2)
    linarith
  · have hδ : (a - b) / 2 ≤ 0 := by linarith
    have hc : b - m ≤ (a + b) / 2 - m + ω := by
      rw [abs_of_nonpos hδ] at hδω
      linarith
    have hcD : E * (X / 2) ≤ cD a b m T :=
      mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hq0 (neg_nonneg.2 hδ)]) hE.le
    have hsecond : m / 8 * G * (y.1 + y.2) ≤ (flow a b m T y).2 := by
      change _ ≤ cB a b m T * y.1 + cD a b m T * y.2
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (k2 b hc (max_eq_right h)) y1)
        (mul_le_mul_of_nonneg_right (k1 b hc (max_eq_right h) _ hcD) y2)
    linarith

/-! ### Uniform bounds for the growth rates `±1 - ε` -/

private noncomputable def lo (m T : ℝ) : ℝ :=
  min (Real.exp (-(4 + 2 * m) * T)) (Real.exp (-(2 + m) * T) * (Real.sinh (m * T) / (2 + m) * m))

private lemma lo_pos {m T : ℝ} (hm : 0 < m) (hT : 0 < T) : 0 < lo m T := by
  have : 0 < Real.sinh (m * T) := Real.sinh_pos_iff.2 (by positivity)
  exact lt_min (Real.exp_pos _) (by positivity)

private lemma omg_le {m a b : ℝ} (hm : 0 < m) (ha : a ∈ Icc (-2 : ℝ) 1)
    (hb : b ∈ Icc (-2 : ℝ) 1) : omg a b m ≤ 2 + m := by
  have h1 : a - b ≤ 3 := by linarith [ha.2, hb.1]
  have h2 : -3 ≤ a - b := by linarith [ha.1, hb.2]
  have h : ((a - b) / 2) ^ 2 + m ^ 2 ≤ (2 + m) ^ 2 := by nlinarith
  calc omg a b m = √(((a - b) / 2) ^ 2 + m ^ 2) := rfl
    _ ≤ √((2 + m) ^ 2) := Real.sqrt_le_sqrt h
    _ = 2 + m := Real.sqrt_sq (by positivity)

private lemma unif_bounds {m T a b s : ℝ} (hm : 0 < m) (ha : a ∈ Icc (-2 : ℝ) 1)
    (hb : b ∈ Icc (-2 : ℝ) 1) (hs : s ∈ Icc 0 T) :
    lo m T ≤ cA a b m s ∧ lo m T ≤ cD a b m s ∧ 0 ≤ cB a b m s ∧
      cA a b m s ≤ Real.exp (3 * T) ∧ cB a b m s ≤ Real.exp (3 * T) ∧
      cD a b m s ≤ Real.exp (3 * T) := by
  obtain ⟨hA, hD, hB0, hA', hB', hD'⟩ := coef_bounds (a := a) (b := b) hm hs.1
  have hωle := omg_le hm ha hb
  have hω := omg_pos hm a b
  have e1 : -(4 + 2 * m) * T ≤ ((a + b) / 2 - m - omg a b m) * s := by
    have k1 : -(4 + 2 * m) * s ≤ ((a + b) / 2 - m - omg a b m) * s :=
      mul_le_mul_of_nonneg_right (by linarith [ha.1, hb.1]) hs.1
    nlinarith [hs.2]
  have e2 : ((a + b) / 2 - m + omg a b m) * s ≤ 3 * T := by
    have k1 : ((a + b) / 2 - m + omg a b m) * s ≤ 3 * s :=
      mul_le_mul_of_nonneg_right (by linarith [ha.2, hb.2]) hs.1
    linarith [hs.2]
  have hlo : lo m T ≤ Real.exp (((a + b) / 2 - m - omg a b m) * s) :=
    (min_le_left _ _).trans (Real.exp_le_exp.2 e1)
  have hhi : Real.exp (((a + b) / 2 - m + omg a b m) * s) ≤ Real.exp (3 * T) :=
    Real.exp_le_exp.2 e2
  exact ⟨hlo.trans hA, hlo.trans hD, hB0, hA'.trans hhi, hB'.trans hhi, hD'.trans hhi⟩

private lemma lo_le_cB {m T a b : ℝ} (hm : 0 < m) (hT : 0 < T) (ha : a ∈ Icc (-2 : ℝ) 1)
    (hb : b ∈ Icc (-2 : ℝ) 1) : lo m T ≤ cB a b m T := by
  refine (min_le_right _ _).trans ?_
  have hω := omg_pos hm a b
  have hωle := omg_le hm ha hb
  have hmω := le_omg a b m
  have hS0 : 0 ≤ Real.sinh (m * T) := Real.sinh_nonneg_iff.2 (by positivity)
  have hS : Real.sinh (m * T) ≤ Real.sinh (omg a b m * T) :=
    Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_right hmω hT.le)
  have hE : Real.exp (-(2 + m) * T) ≤ Real.exp (((a + b) / 2 - m) * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [ha.1, hb.1]) hT.le)
  have hq : Real.sinh (m * T) / (2 + m) ≤ Real.sinh (omg a b m * T) / omg a b m :=
    div_le_div₀ (hS0.trans hS) hS hω hωle
  exact mul_le_mul hE (mul_le_mul_of_nonneg_right hq hm.le) (by positivity) (Real.exp_pos _).le

-- Bounds for one full period.
private lemma flow_step {m T a b : ℝ} (hm : 0 < m) (hT : 0 < T) (ha : a ∈ Icc (-2 : ℝ) 1)
    (hb : b ∈ Icc (-2 : ℝ) 1) {y : ℝ × ℝ} (hy : 0 ≤ y) :
    2 * lo m T * (y.1 + y.2) ≤ (flow a b m T y).1 + (flow a b m T y).2 ∧
      (flow a b m T y).1 + (flow a b m T y).2 ≤ 2 * Real.exp (3 * T) * (y.1 + y.2) ∧
      lo m T * (y.1 + y.2) ≤ (flow a b m T y).1 ∧ lo m T * (y.1 + y.2) ≤ (flow a b m T y).2 := by
  obtain ⟨hA, hD, -, hA', hB', hD'⟩ := unif_bounds hm ha hb ⟨hT.le, le_rfl⟩
  have hB := lo_le_cB hm hT ha hb
  obtain ⟨y1, y2⟩ := Prod.le_def.1 hy
  simp only [Prod.fst_zero, Prod.snd_zero] at y1 y2
  simp only [flow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 hA) y1, mul_nonneg (sub_nonneg.2 hB) y2,
      mul_nonneg (sub_nonneg.2 hB) y1, mul_nonneg (sub_nonneg.2 hD) y2]
  · nlinarith [mul_nonneg (sub_nonneg.2 hA') y1, mul_nonneg (sub_nonneg.2 hB') y2,
      mul_nonneg (sub_nonneg.2 hB') y1, mul_nonneg (sub_nonneg.2 hD') y2]
  · nlinarith [mul_nonneg (sub_nonneg.2 hA) y1, mul_nonneg (sub_nonneg.2 hB) y2]
  · nlinarith [mul_nonneg (sub_nonneg.2 hB) y1, mul_nonneg (sub_nonneg.2 hD) y2]

-- Bounds within one period.
private lemma flow_inner {m T a b s : ℝ} (hm : 0 < m) (ha : a ∈ Icc (-2 : ℝ) 1)
    (hb : b ∈ Icc (-2 : ℝ) 1) (hs : s ∈ Icc 0 T) {y : ℝ × ℝ} (hy : 0 ≤ y) :
    lo m T * y.1 ≤ (flow a b m s y).1 ∧ lo m T * y.2 ≤ (flow a b m s y).2 ∧
      (flow a b m s y).1 + (flow a b m s y).2 ≤ 2 * Real.exp (3 * T) * (y.1 + y.2) := by
  obtain ⟨hA, hD, hB0, hA', hB', hD'⟩ := unif_bounds hm ha hb hs
  obtain ⟨y1, y2⟩ := Prod.le_def.1 hy
  simp only [Prod.fst_zero, Prod.snd_zero] at y1 y2
  simp only [flow]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 hA) y1, mul_nonneg hB0 y2]
  · nlinarith [mul_nonneg hB0 y1, mul_nonneg (sub_nonneg.2 hD) y2]
  · nlinarith [mul_nonneg (sub_nonneg.2 hA') y1, mul_nonneg (sub_nonneg.2 hB') y2,
      mul_nonneg (sub_nonneg.2 hB') y1, mul_nonneg (sub_nonneg.2 hD') y2]

/-! ### The densities at the switching times -/

-- The densities at the times `n T`, for the growth rates `u n - ε` and `v n - ε` on the `n`-th
-- period.
private noncomputable def states (ε m T : ℝ) (u v : ℕ → ℝ) (x₀ : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => x₀
  | n + 1 => flow (u n - ε) (v n - ε) m T (states ε m T u v x₀ n)

private lemma states_add (ε m T : ℝ) (u v : ℕ → ℝ) (x₀ : ℝ × ℝ) (n k : ℕ) :
    states ε m T u v x₀ (n + k) =
      states ε m T (fun i => u (n + i)) (fun i => v (n + i)) (states ε m T u v x₀ n) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← add_assoc, states, states, ih]

private lemma states_congr {ε m T : ℝ} {u v u' v' : ℕ → ℝ} (x₀ : ℝ × ℝ) {K : ℕ}
    (hu : ∀ i < K, u i = u' i) (hv : ∀ i < K, v i = v' i) :
    ∀ n ≤ K, states ε m T u v x₀ n = states ε m T u' v' x₀ n := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih => simp only [states, ih (by omega), hu n (by omega), hv n (by omega)]

private lemma states_mono {ε m T : ℝ} (hm : 0 < m) (hT : 0 ≤ T) (u v : ℕ → ℝ) {x y : ℝ × ℝ}
    (hxy : x ≤ y) (n : ℕ) : states ε m T u v x n ≤ states ε m T u v y n := by
  induction n with
  | zero => exact hxy
  | succ n ih => exact flow_mono hm hT ih

private lemma states_smul (ε m T : ℝ) (u v : ℕ → ℝ) (c : ℝ) (x : ℝ × ℝ) (n : ℕ) :
    states ε m T u v (c • x) n = c • states ε m T u v x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [states, states, ih, flow_smul]

private lemma mem_rates {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {z : ℝ} (hz : z = 1 ∨ z = -1) :
    z - ε ∈ Icc (-2 : ℝ) 1 := by
  rcases hz with rfl | rfl <;> constructor <;> linarith

section Deterministic

variable {ε m T : ℝ} {u v : ℕ → ℝ}

private lemma states_pos (hε : 0 < ε) (hε1 : ε < 1) (hm : 0 < m) (hT : 0 < T)
    (hu : ∀ n, u n = 1 ∨ u n = -1) (hv : ∀ n, v n = 1 ∨ v n = -1) {x₀ : ℝ × ℝ} (hx₀ : 0 ≤ x₀)
    (hx : 0 < x₀.1 + x₀.2) (n : ℕ) :
    0 ≤ states ε m T u v x₀ n ∧
      0 < (states ε m T u v x₀ n).1 + (states ε m T u v x₀ n).2 := by
  induction n with
  | zero => exact ⟨hx₀, hx⟩
  | succ n ih =>
    have h := (flow_step hm hT (mem_rates hε hε1 (hu n)) (mem_rates hε hε1 (hv n)) ih.1).1
    have hlo := lo_pos hm hT
    refine ⟨flow_nonneg hm hT.le ih.1, ?_⟩
    simp only [states]
    nlinarith [ih.2]

-- A lower bound for the proportion of each density.
private noncomputable def ratioBound (m T : ℝ) (x₀ : ℝ × ℝ) : ℝ :=
  min (lo m T / (2 * Real.exp (3 * T))) (min x₀.1 x₀.2 / (x₀.1 + x₀.2))

private lemma ratioBound_pos (hm : 0 < m) (hT : 0 < T) {x₀ : ℝ × ℝ} (h1 : 0 < x₀.1)
    (h2 : 0 < x₀.2) : 0 < ratioBound m T x₀ := by
  have := lo_pos hm hT
  exact lt_min (by positivity) (div_pos (lt_min h1 h2) (by linarith))

private lemma states_ratio (hε : 0 < ε) (hε1 : ε < 1) (hm : 0 < m) (hT : 0 < T)
    (hu : ∀ n, u n = 1 ∨ u n = -1) (hv : ∀ n, v n = 1 ∨ v n = -1) {x₀ : ℝ × ℝ}
    (h1 : 0 < x₀.1) (h2 : 0 < x₀.2) (n : ℕ) :
    ratioBound m T x₀ * ((states ε m T u v x₀ n).1 + (states ε m T u v x₀ n).2) ≤
        (states ε m T u v x₀ n).1 ∧
      ratioBound m T x₀ * ((states ε m T u v x₀ n).1 + (states ε m T u v x₀ n).2) ≤
        (states ε m T u v x₀ n).2 := by
  cases n with
  | zero =>
    have hs : 0 < x₀.1 + x₀.2 := by linarith
    have k : ratioBound m T x₀ * (x₀.1 + x₀.2) ≤ min x₀.1 x₀.2 := by
      calc ratioBound m T x₀ * (x₀.1 + x₀.2)
          ≤ min x₀.1 x₀.2 / (x₀.1 + x₀.2) * (x₀.1 + x₀.2) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le
        _ = min x₀.1 x₀.2 := div_mul_cancel₀ _ hs.ne'
    exact ⟨k.trans (min_le_left _ _), k.trans (min_le_right _ _)⟩
  | succ n =>
    have hx₀ : 0 ≤ x₀ := Prod.le_def.2 ⟨h1.le, h2.le⟩
    obtain ⟨hy, hys⟩ := states_pos hε hε1 hm hT hu hv hx₀ (by linarith) n
    obtain ⟨-, hup, hl1, hl2⟩ :=
      flow_step hm hT (mem_rates hε hε1 (hu n)) (mem_rates hε hε1 (hv n)) hy
    have hE : 0 < 2 * Real.exp (3 * T) := by positivity
    have hy' := (states_pos hε hε1 hm hT hu hv hx₀ (by linarith) (n + 1)).2
    simp only [states] at hy' ⊢
    set y := states ε m T u v x₀ n
    set y' := flow (u n - ε) (v n - ε) m T y
    have k : ratioBound m T x₀ * (y'.1 + y'.2) ≤ lo m T * (y.1 + y.2) := by
      calc ratioBound m T x₀ * (y'.1 + y'.2)
          ≤ lo m T / (2 * Real.exp (3 * T)) * (y'.1 + y'.2) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hy'.le
        _ ≤ lo m T / (2 * Real.exp (3 * T)) * (2 * Real.exp (3 * T) * (y.1 + y.2)) :=
            mul_le_mul_of_nonneg_left hup (div_nonneg (lo_pos hm hT).le hE.le)
        _ = lo m T * (y.1 + y.2) := by field_simp
    exact ⟨k.trans hl1, k.trans hl2⟩

private lemma abs_log_step (hε : 0 < ε) (hε1 : ε < 1) (hm : 0 < m) (hT : 0 < T)
    (hu : ∀ n, u n = 1 ∨ u n = -1) (hv : ∀ n, v n = 1 ∨ v n = -1) {x₀ : ℝ × ℝ} (hx₀ : 0 ≤ x₀)
    (hx : 0 < x₀.1 + x₀.2) (n : ℕ) :
    |Real.log ((states ε m T u v x₀ (n + 1)).1 + (states ε m T u v x₀ (n + 1)).2) -
        Real.log ((states ε m T u v x₀ n).1 + (states ε m T u v x₀ n).2)| ≤
      |Real.log (2 * lo m T)| + |Real.log (2 * Real.exp (3 * T))| := by
  obtain ⟨hy, hys⟩ := states_pos hε hε1 hm hT hu hv hx₀ hx n
  obtain ⟨hlow, hup, -⟩ :=
    flow_step hm hT (mem_rates hε hε1 (hu n)) (mem_rates hε hε1 (hv n)) hy
  have hlo := lo_pos hm hT
  simp only [states]
  set y := states ε m T u v x₀ n
  set y' := flow (u n - ε) (v n - ε) m T y
  have h1 : Real.log (2 * lo m T) + Real.log (y.1 + y.2) ≤ Real.log (y'.1 + y'.2) := by
    rw [← Real.log_mul (by positivity) hys.ne']
    exact Real.log_le_log (by positivity) hlow
  have h2 : Real.log (y'.1 + y'.2) ≤ Real.log (2 * Real.exp (3 * T)) + Real.log (y.1 + y.2) := by
    rw [← Real.log_mul (by positivity) hys.ne']
    exact Real.log_le_log (by nlinarith) hup
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (Real.log (2 * lo m T)),
    le_abs_self (Real.log (2 * Real.exp (3 * T))), abs_nonneg (Real.log (2 * lo m T)),
    abs_nonneg (Real.log (2 * Real.exp (3 * T)))]

-- The growth over `K` periods is within a constant of the growth of the block from `(1, 1)`.
private lemma abs_log_block (hε : 0 < ε) (hε1 : ε < 1) (hm : 0 < m) (hT : 0 < T)
    (hu : ∀ n, u n = 1 ∨ u n = -1) (hv : ∀ n, v n = 1 ∨ v n = -1) {x₀ : ℝ × ℝ}
    (h1 : 0 < x₀.1) (h2 : 0 < x₀.2) (n K : ℕ) :
    |Real.log ((states ε m T u v x₀ (n + K)).1 + (states ε m T u v x₀ (n + K)).2) -
        Real.log ((states ε m T u v x₀ n).1 + (states ε m T u v x₀ n).2) -
        Real.log ((states ε m T (fun i => u (n + i)) (fun i => v (n + i)) (1, 1) K).1 +
          (states ε m T (fun i => u (n + i)) (fun i => v (n + i)) (1, 1) K).2)| ≤
      |Real.log (ratioBound m T x₀)| := by
  have hx₀ : 0 ≤ x₀ := Prod.le_def.2 ⟨h1.le, h2.le⟩
  obtain ⟨hy, hys⟩ := states_pos hε hε1 hm hT hu hv hx₀ (by linarith) n
  obtain ⟨hr1, hr2⟩ := states_ratio hε hε1 hm hT hu hv h1 h2 n
  have hα := ratioBound_pos hm hT h1 h2
  have hu' : ∀ i, (fun i => u (n + i)) i = 1 ∨ (fun i => u (n + i)) i = -1 := fun i => hu _
  have hv' : ∀ i, (fun i => v (n + i)) i = 1 ∨ (fun i => v (n + i)) i = -1 := fun i => hv _
  have hQ := states_pos hε hε1 hm hT hu' hv' (x₀ := (1, 1))
    (Prod.le_def.2 ⟨zero_le_one, zero_le_one⟩) (by norm_num) K
  rw [states_add]
  set y := states ε m T u v x₀ n
  set Q := states ε m T (fun i => u (n + i)) (fun i => v (n + i)) (1, 1) K
  set α := ratioBound m T x₀
  obtain ⟨y1, y2⟩ := Prod.le_def.1 hy
  simp only [Prod.fst_zero, Prod.snd_zero] at y1 y2
  have hlow : (α * (y.1 + y.2)) • ((1 : ℝ), (1 : ℝ)) ≤ y :=
    Prod.le_def.2 ⟨by simpa using hr1, by simpa using hr2⟩
  have hup : y ≤ (y.1 + y.2) • ((1 : ℝ), (1 : ℝ)) :=
    Prod.le_def.2 ⟨by simp; linarith, by simp; linarith⟩
  have hl := states_mono (ε := ε) hm hT.le (fun i => u (n + i)) (fun i => v (n + i)) hlow K
  have hh := states_mono (ε := ε) hm hT.le (fun i => u (n + i)) (fun i => v (n + i)) hup K
  rw [states_smul] at hl hh
  set Y := states ε m T (fun i => u (n + i)) (fun i => v (n + i)) y K
  obtain ⟨hl1, hl2⟩ := Prod.le_def.1 hl
  obtain ⟨hh1, hh2⟩ := Prod.le_def.1 hh
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hl1 hl2 hh1 hh2
  have hlow' : α * (y.1 + y.2) * (Q.1 + Q.2) ≤ Y.1 + Y.2 := by linarith
  have hup' : Y.1 + Y.2 ≤ (y.1 + y.2) * (Q.1 + Q.2) := by linarith
  have hYpos : 0 < Y.1 + Y.2 := lt_of_lt_of_le (by have := hQ.2; positivity) hlow'
  have k1 : Real.log α + Real.log (y.1 + y.2) + Real.log (Q.1 + Q.2) ≤ Real.log (Y.1 + Y.2) := by
    rw [← Real.log_mul hα.ne' hys.ne', ← Real.log_mul (by positivity) hQ.2.ne']
    exact Real.log_le_log (by have := hQ.2; positivity) hlow'
  have k2 : Real.log (Y.1 + Y.2) ≤ Real.log (y.1 + y.2) + Real.log (Q.1 + Q.2) := by
    rw [← Real.log_mul hys.ne' hQ.2.ne']
    exact Real.log_le_log hYpos hup'
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (Real.log α), abs_nonneg (Real.log α)]

-- The total density grows at most at the larger growth rate.
private lemma log_step_le (hε : 0 < ε) (hε1 : ε < 1) (hm : 0 < m) (hT : 0 < T)
    (hu : ∀ n, u n = 1 ∨ u n = -1) (hv : ∀ n, v n = 1 ∨ v n = -1) {x₀ : ℝ × ℝ} (hx₀ : 0 ≤ x₀)
    (hx : 0 < x₀.1 + x₀.2) (n : ℕ) :
    Real.log ((states ε m T u v x₀ (n + 1)).1 + (states ε m T u v x₀ (n + 1)).2) ≤
      Real.log ((states ε m T u v x₀ n).1 + (states ε m T u v x₀ n).2) +
        (max (u n) (v n) - ε) * T := by
  obtain ⟨hy, hys⟩ := states_pos hε hε1 hm hT hu hv hx₀ hx n
  have hys' := (states_pos hε hε1 hm hT hu hv hx₀ hx (n + 1)).2
  have h := sum_flow_le (a := u n - ε) (b := v n - ε) hm hT.le hy
  rw [max_sub_sub_right] at h
  simp only [states] at hys' ⊢
  calc Real.log ((flow (u n - ε) (v n - ε) m T (states ε m T u v x₀ n)).1 +
        (flow (u n - ε) (v n - ε) m T (states ε m T u v x₀ n)).2)
      ≤ Real.log (Real.exp ((max (u n) (v n) - ε) * T) *
          ((states ε m T u v x₀ n).1 + (states ε m T u v x₀ n).2)) :=
        Real.log_le_log hys' h
    _ = _ := by
        rw [Real.log_mul (Real.exp_pos _).ne' hys.ne', Real.log_exp]
        ring

-- Over long periods, the total density grows at least at the larger growth rate minus `m`, up
-- to the factor `m / 8`.
private lemma le_log_step (hε : 0 < ε) (hε1 : ε < 1) (hm : 0 < m) (hm1 : m ≤ 1)
    (hmT : 1 ≤ m * T) (hu : ∀ n, u n = 1 ∨ u n = -1) (hv : ∀ n, v n = 1 ∨ v n = -1)
    {x₀ : ℝ × ℝ} (hx₀ : 0 ≤ x₀) (hx : 0 < x₀.1 + x₀.2) (n : ℕ) :
    Real.log ((states ε m T u v x₀ n).1 + (states ε m T u v x₀ n).2) + Real.log (m / 8) +
        (max (u n) (v n) - ε - m) * T ≤
      Real.log ((states ε m T u v x₀ (n + 1)).1 + (states ε m T u v x₀ (n + 1)).2) := by
  have hT : 0 < T := by
    by_contra h
    nlinarith [not_lt.1 h]
  obtain ⟨hy, hys⟩ := states_pos hε hε1 hm hT hu hv hx₀ hx n
  have hab : |(u n - ε) - (v n - ε)| ≤ 2 := by
    rcases hu n with h1 | h1 <;> rcases hv n with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have h := le_sum_flow (a := u n - ε) (b := v n - ε) hm hm1 hab hmT hy
  rw [max_sub_sub_right] at h
  simp only [states]
  calc Real.log ((states ε m T u v x₀ n).1 + (states ε m T u v x₀ n).2) + Real.log (m / 8) +
        (max (u n) (v n) - ε - m) * T
      = Real.log (m / 8 * Real.exp ((max (u n) (v n) - ε - m) * T) *
          ((states ε m T u v x₀ n).1 + (states ε m T u v x₀ n).2)) := by
        rw [Real.log_mul (by positivity) hys.ne', Real.log_mul (by positivity)
          (Real.exp_pos _).ne', Real.log_exp]
        ring
    _ ≤ _ := Real.log_le_log (by positivity) h

end Deterministic

/-! ### Growth rates along blocks -/

-- If the increments of `L` are bounded and, for every `K`, the increments of `L` over the blocks
-- of `K + 1` steps are within `C₀` of a sequence with Cesàro means tending to `β K`, then
-- `L n / n` tends to the limit of `β K / (K + 1)`.
private lemma tendsto_of_blocks {L : ℕ → ℝ} {C₀ C₁ : ℝ} {β : ℕ → ℝ}
    (hstep : ∀ n, |L (n + 1) - L n| ≤ C₁)
    (hblock : ∀ K : ℕ, ∃ Y : ℕ → ℝ,
      Tendsto (fun J : ℕ => (∑ j ∈ Finset.range J, Y j) / J) atTop (𝓝 (β K)) ∧
        ∀ j, |L ((j + 1) * (K + 1)) - L (j * (K + 1)) - Y j| ≤ C₀) :
    Tendsto (fun n : ℕ => L n / n) atTop (𝓝 (limUnder atTop fun K : ℕ => β K / (K + 1))) := by
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (hstep 0)
  have hA : ∀ K : ℕ, ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      |L n / n - β K / (K + 1)| < C₀ / (K + 1) + δ := by
    intro K δ hδ
    obtain ⟨Y, hY, hYb⟩ := hblock K
    have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (hYb 0)
    set k : ℝ := (K : ℝ) + 1 with hk
    have hk0 : 0 < k := by positivity
    have F1 : ∀ J : ℕ, |L (J * (K + 1)) - L 0 - ∑ j ∈ Finset.range J, Y j| ≤ J * C₀ := by
      intro J
      induction J with
      | zero => simp
      | succ J ih =>
        rw [Finset.sum_range_succ]
        calc |L ((J + 1) * (K + 1)) - L 0 - (∑ j ∈ Finset.range J, Y j + Y J)|
            = |(L (J * (K + 1)) - L 0 - ∑ j ∈ Finset.range J, Y j) +
                (L ((J + 1) * (K + 1)) - L (J * (K + 1)) - Y J)| := by
              congr 1
              ring
          _ ≤ J * C₀ + C₀ := (abs_add_le _ _).trans (add_le_add ih (hYb J))
          _ = ((J + 1 : ℕ) : ℝ) * C₀ := by
              push_cast
              ring
    have F2 : ∀ a r : ℕ, |L (a + r) - L a| ≤ r * C₁ := by
      intro a r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [← add_assoc]
        calc |L (a + r + 1) - L a| = |(L (a + r + 1) - L (a + r)) + (L (a + r) - L a)| := by
              congr 1
              ring
          _ ≤ C₁ + r * C₁ := (abs_add_le _ _).trans (add_le_add (hstep _) ih)
          _ = ((r + 1 : ℕ) : ℝ) * C₁ := by
              push_cast
              ring
    have hYe : ∀ᶠ J : ℕ in atTop, |(∑ j ∈ Finset.range J, Y j) / J - β K| < δ * k / 2 := by
      have := (Metric.tendsto_nhds.1 hY) (δ * k / 2) (by positivity)
      simpa [Real.dist_eq] using this
    obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 hYe
    set M := k * C₁ + |L 0| + |β K| with hM
    have hM0 : 0 ≤ M := by positivity
    have hlim : ∀ᶠ n : ℕ in atTop, M / n < δ / 2 :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
        (gt_mem_nhds (by positivity))
    filter_upwards [hlim, eventually_ge_atTop ((J₀ + 1) * (K + 1))] with n hn hnJ
    set J := n / (K + 1) with hJ
    set r := n % (K + 1) with hr
    have hJ1 : J₀ + 1 ≤ J := (Nat.le_div_iff_mul_le (by omega)).2 hnJ
    have hnr : J * (K + 1) + r = n := Nat.div_add_mod' n (K + 1)
    have hrK : r < K + 1 := Nat.mod_lt _ (by omega)
    have hnreal : (n : ℝ) = J * k + r := by
      rw [hk]
      exact_mod_cast hnr.symm
    have hrreal : (r : ℝ) ≤ k := by
      rw [hk]
      exact_mod_cast hrK.le
    have hJpos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
    have hnpos : (0 : ℝ) < n := by rw [hnreal]; positivity
    have h1 : |L n - L (J * (K + 1))| ≤ k * C₁ := by
      have := F2 (J * (K + 1)) r
      rw [hnr] at this
      exact this.trans (mul_le_mul_of_nonneg_right hrreal hC₁)
    have h2 := F1 J
    have h3 : |(∑ j ∈ Finset.range J, Y j) - J * β K| ≤ J * (δ * k / 2) := by
      have := (hJ₀ J (by omega)).le
      rw [div_sub' hJpos.ne', abs_div, abs_of_pos hJpos, div_le_iff₀ hJpos] at this
      rw [abs_sub_comm] at this ⊢
      linarith [abs_sub_comm (J * β K) (∑ j ∈ Finset.range J, Y j)]
    have h4 : |(r : ℝ) * β K / k| ≤ |β K| := by
      rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg r), abs_of_pos hk0,
        div_le_iff₀ hk0]
      nlinarith [abs_nonneg (β K)]
    have hD : |L n - n * (β K / k)| ≤ M + J * (C₀ + δ * k / 2) := by
      have heq : L n - n * (β K / k) = (L n - L (J * (K + 1))) +
          (L (J * (K + 1)) - L 0 - ∑ j ∈ Finset.range J, Y j) + L 0 +
          ((∑ j ∈ Finset.range J, Y j) - J * β K) - (r : ℝ) * β K / k := by
        rw [hnreal]
        field_simp
        ring
      rw [heq, abs_le]
      obtain ⟨a1, a2⟩ := abs_le.1 h1
      obtain ⟨b1, b2⟩ := abs_le.1 h2
      obtain ⟨c1, c2⟩ := abs_le.1 h3
      obtain ⟨d1, d2⟩ := abs_le.1 h4
      constructor <;> nlinarith [neg_abs_le (L 0), le_abs_self (L 0)]
    have hJn : (J : ℝ) / n ≤ 1 / k := by
      rw [div_le_div_iff₀ hnpos hk0, hnreal]
      nlinarith [Nat.cast_nonneg (α := ℝ) r]
    have heq2 : L n / n - β K / (K + 1) = (L n - n * (β K / k)) / n := by
      rw [hk]
      field_simp
    rw [heq2, abs_div, abs_of_pos hnpos]
    calc |L n - n * (β K / k)| / n ≤ (M + J * (C₀ + δ * k / 2)) / n :=
          div_le_div_of_nonneg_right hD hnpos.le
      _ = M / n + J / n * (C₀ + δ * k / 2) := by ring
      _ ≤ M / n + 1 / k * (C₀ + δ * k / 2) := by gcongr
      _ < δ / 2 + 1 / k * (C₀ + δ * k / 2) := by linarith
      _ = C₀ / (K + 1) + δ := by
          rw [hk]
          field_simp
          ring
  -- the sequence `L n / n` is Cauchy
  have hcauchy : CauchySeq fun n : ℕ => L n / n := by
    rw [Metric.cauchySeq_iff']
    intro η hη
    obtain ⟨Y, -, hYb⟩ := hblock 0
    have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (hYb 0)
    obtain ⟨K, hK⟩ := exists_nat_gt (4 * C₀ / η)
    have hKpos : (0 : ℝ) < K + 1 := by positivity
    have hK' : C₀ / (K + 1) < η / 4 := by
      rw [div_lt_iff₀ hKpos]
      rw [div_lt_iff₀ hη] at hK
      nlinarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hA K (η / 4) (by positivity))
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    have h2 := hN N le_rfl
    rw [Real.dist_eq]
    calc |L n / n - L N / N| ≤ |L n / n - β K / (K + 1)| + |L N / N - β K / (K + 1)| := by
          rw [abs_sub_comm (L N / N)]
          exact abs_sub_le _ _ _
      _ < η := by linarith
  obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hβ : Tendsto (fun K : ℕ => β K / (K + 1)) atTop (𝓝 ℓ) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨Y, -, hYb⟩ := hblock 0
    have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (hYb 0)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * C₀ / η)
    refine ⟨N, fun K hK => ?_⟩
    have hKpos : (0 : ℝ) < K + 1 := by positivity
    have hKN : (N : ℝ) ≤ K := by exact_mod_cast hK
    have hK' : C₀ / (K + 1) < η / 2 := by
      rw [div_lt_iff₀ hKpos]
      rw [div_lt_iff₀ hη] at hN
      nlinarith
    have hev := (hA K (η / 4) (by positivity)).and
      ((Metric.tendsto_nhds.1 hℓ) (η / 4) (by positivity))
    obtain ⟨n, hn1, hn2⟩ := hev.exists
    rw [Real.dist_eq] at hn2 ⊢
    calc |β K / (K + 1) - ℓ| ≤ |L n / n - β K / (K + 1)| + |L n / n - ℓ| := by
          rw [abs_sub_comm (L n / n) (β K / (K + 1))]
          exact abs_sub_le _ _ _
      _ < η := by linarith
  rwa [hβ.limUnder_eq]

/-! ### Independent blocks of signs -/

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

-- The indices of the `K` draws of both patches from the period `n` on.
private def blockIdx (K n : ℕ) : Fin K ⊕ Fin K → ℕ ⊕ ℕ :=
  Sum.map (fun i => n + (i : ℕ)) (fun i => n + (i : ℕ))

private lemma blockIdx_injective (K n : ℕ) : Function.Injective (blockIdx K n) := by
  intro i j h
  rcases i with i | i <;> rcases j with j | j
  · have h' : (i : ℕ) = j := by simpa [blockIdx] using h
    exact congrArg Sum.inl (Fin.ext h')
  · exact absurd h (by simp [blockIdx])
  · exact absurd h (by simp [blockIdx])
  · have h' : (i : ℕ) = j := by simpa [blockIdx] using h
    exact congrArg Sum.inr (Fin.ext h')

private lemma map_eq_of_pm_one {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hXv : ∀ ω, X ω = 1 ∨ X ω = -1) (hYv : ∀ ω, Y ω = 1 ∨ Y ω = -1)
    (h : P {ω | X ω = 1} = P {ω | Y ω = 1}) : P.map X = P.map Y := by
  ext s hs
  rw [Measure.map_apply hX hs, Measure.map_apply hY hs]
  have hc : ∀ Z : Ω → ℝ, (∀ ω, Z ω = 1 ∨ Z ω = -1) → Z ⁻¹' s =
      ({ω | Z ω = 1} ∩ {_ω | (1 : ℝ) ∈ s}) ∪ ({ω | Z ω = 1}ᶜ ∩ {_ω | (-1 : ℝ) ∈ s}) := by
    intro Z hZ
    ext ω
    rcases hZ ω with h | h <;> norm_num [h]
  have hXs : MeasurableSet {ω | X ω = 1} := hX (measurableSet_singleton 1)
  have hYs : MeasurableSet {ω | Y ω = 1} := hY (measurableSet_singleton 1)
  rw [hc X hXv, hc Y hYv]
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h2 : (-1 : ℝ) ∈ s <;>
    simp [h1, h2, h, prob_compl_eq_one_sub hXs, prob_compl_eq_one_sub hYs]

-- The block functional: the logarithm of the total density after `K` periods from `(1, 1)`.
private def seqL {K : ℕ} (w : Fin K ⊕ Fin K → ℝ) (i : ℕ) : ℝ :=
  if h : i < K then w (Sum.inl ⟨i, h⟩) else 1

private def seqR {K : ℕ} (w : Fin K ⊕ Fin K → ℝ) (i : ℕ) : ℝ :=
  if h : i < K then w (Sum.inr ⟨i, h⟩) else 1

private noncomputable def blockLog (ε m T : ℝ) (K : ℕ) (w : Fin K ⊕ Fin K → ℝ) : ℝ :=
  Real.log ((states ε m T (seqL w) (seqR w) (1, 1) K).1 +
    (states ε m T (seqL w) (seqR w) (1, 1) K).2)

private lemma measurable_flow (m T : ℝ) :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => flow p.1.1 p.1.2 m T p.2 := by
  have hω : Measurable fun p : ℝ × ℝ => omg p.1 p.2 m :=
    Real.continuous_sqrt.measurable.comp (by fun_prop)
  have hE : Measurable fun p : ℝ × ℝ => Real.exp (((p.1 + p.2) / 2 - m) * T) :=
    Real.measurable_exp.comp (by fun_prop)
  have hc : Measurable fun p : ℝ × ℝ => Real.cosh (omg p.1 p.2 m * T) :=
    Real.measurable_cosh.comp (hω.mul_const T)
  have hs : Measurable fun p : ℝ × ℝ => Real.sinh (omg p.1 p.2 m * T) / omg p.1 p.2 m :=
    (Real.measurable_sinh.comp (hω.mul_const T)).div hω
  have hδ : Measurable fun p : ℝ × ℝ => (p.1 - p.2) / 2 := by fun_prop
  have hA : Measurable fun p : ℝ × ℝ => cA p.1 p.2 m T := hE.mul (hc.add (hs.mul hδ))
  have hB : Measurable fun p : ℝ × ℝ => cB p.1 p.2 m T := hE.mul (hs.mul_const m)
  have hD : Measurable fun p : ℝ × ℝ => cD p.1 p.2 m T := hE.mul (hc.sub (hs.mul hδ))
  exact (((hA.comp measurable_fst).mul measurable_snd.fst).add
    ((hB.comp measurable_fst).mul measurable_snd.snd)).prodMk
    (((hB.comp measurable_fst).mul measurable_snd.fst).add
      ((hD.comp measurable_fst).mul measurable_snd.snd))

private lemma measurable_blockLog (ε m T : ℝ) (K : ℕ) : Measurable (blockLog ε m T K) := by
  have hL : ∀ i, Measurable fun w : Fin K ⊕ Fin K → ℝ => seqL w i := by
    intro i
    by_cases h : i < K
    · simp only [seqL, h, dite_true]
      exact measurable_pi_apply _
    · simp only [seqL, h, dite_false]
      exact measurable_const
  have hR : ∀ i, Measurable fun w : Fin K ⊕ Fin K → ℝ => seqR w i := by
    intro i
    by_cases h : i < K
    · simp only [seqR, h, dite_true]
      exact measurable_pi_apply _
    · simp only [seqR, h, dite_false]
      exact measurable_const
  have hs : ∀ n, Measurable fun w : Fin K ⊕ Fin K → ℝ =>
      states ε m T (seqL w) (seqR w) (1, 1) n := by
    intro n
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have heq : (fun w : Fin K ⊕ Fin K → ℝ => states ε m T (seqL w) (seqR w) (1, 1) (n + 1)) =
          (fun p : (ℝ × ℝ) × (ℝ × ℝ) => flow p.1.1 p.1.2 m T p.2) ∘
            fun w => ((seqL w n - ε, seqR w n - ε), states ε m T (seqL w) (seqR w) (1, 1) n) := by
        funext w
        simp only [states, Function.comp_apply]
      rw [heq]
      exact (measurable_flow m T).comp ((((hL n).sub_const ε).prodMk
        ((hR n).sub_const ε)).prodMk ih)
  unfold blockLog
  exact ((hs K).fst.add (hs K).snd).log

variable {z₁ z₂ : ℕ → Ω → ℝ}

-- The strong law of large numbers for a bounded functional of disjoint blocks of draws.
private lemma ae_tendsto_block (hmeas : ∀ n, Measurable (z₁ n) ∧ Measurable (z₂ n))
    (hind : iIndepFun (Sum.elim z₁ z₂) P)
    (hval : ∀ n ω, (z₁ n ω = 1 ∨ z₁ n ω = -1) ∧ (z₂ n ω = 1 ∨ z₂ n ω = -1))
    (hp : ∀ n, P {ω | z₁ n ω = 1} = P {ω | z₁ 0 ω = 1} ∧
      P {ω | z₂ n ω = 1} = P {ω | z₂ 0 ω = 1})
    (K : ℕ) {Φ : (Fin K ⊕ Fin K → ℝ) → ℝ} (hΦ : Measurable Φ) (C : ℝ)
    (hC : ∀ ω, |Φ (fun k => Sum.elim z₁ z₂ (blockIdx K 0 k) ω)| ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun J : ℕ =>
        (∑ j ∈ Finset.range J, Φ (fun k => Sum.elim z₁ z₂ (blockIdx K (j * K) k) ω)) / J)
      atTop (𝓝 (∫ ω, Φ (fun k => Sum.elim z₁ z₂ (blockIdx K 0 k) ω) ∂P)) := by
  have hf : ∀ i, Measurable (Sum.elim z₁ z₂ i) := by
    intro i
    rcases i with i | i
    · exact (hmeas i).1
    · exact (hmeas i).2
  set W : ℕ → Ω → Fin K ⊕ Fin K → ℝ := fun n ω k => Sum.elim z₁ z₂ (blockIdx K n k) ω
    with hW
  have hWm : ∀ n, Measurable (W n) := fun n =>
    measurable_pi_iff.2 fun k => hf (blockIdx K n k)
  -- the laws of the blocks
  have hmap : ∀ n, P.map (W n) = P.map (W 0) := by
    have hlaw : ∀ n, P.map (W n) =
        Measure.pi fun k => P.map (Sum.elim z₁ z₂ (blockIdx K n k)) := fun n =>
      (iIndepFun_iff_map_fun_eq_pi_map (fun k => (hf _).aemeasurable)).1
        (hind.precomp (blockIdx_injective K n))
    intro n
    rw [hlaw n, hlaw 0]
    congr 1
    funext k
    rcases k with i | i
    · exact map_eq_of_pm_one (hmeas (n + i)).1 (hmeas (0 + i)).1 (fun ω => (hval _ ω).1)
        (fun ω => (hval _ ω).1) ((hp (n + i)).1.trans (hp (0 + i)).1.symm)
    · exact map_eq_of_pm_one (hmeas (n + i)).2 (hmeas (0 + i)).2 (fun ω => (hval _ ω).2)
        (fun ω => (hval _ ω).2) ((hp (n + i)).2.trans (hp (0 + i)).2.symm)
  set X : ℕ → Ω → ℝ := fun j ω => Φ (W (j * K) ω) with hX
  have hident : ∀ j, IdentDistrib (X j) (X 0) P P := by
    intro j
    have h : IdentDistrib (W (j * K)) (W (0 * K)) P P :=
      ⟨(hWm _).aemeasurable, (hWm _).aemeasurable, by rw [Nat.zero_mul]; exact hmap _⟩
    have h2 := h.comp hΦ
    exact h2
  have hindep : Pairwise fun i j => IndepFun (X i) (X j) P := by
    intro i j hij
    classical
    let S : Finset (ℕ ⊕ ℕ) := Finset.univ.map ⟨blockIdx K (i * K), blockIdx_injective K _⟩
    let S' : Finset (ℕ ⊕ ℕ) := Finset.univ.map ⟨blockIdx K (j * K), blockIdx_injective K _⟩
    have hdisj : Disjoint S S' := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [S, S', Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at hx hx'
      obtain ⟨k, rfl⟩ := hx
      obtain ⟨k', hk'⟩ := hx'
      have key : ∀ c d : ℕ, c < K → d < K → j * K + d = i * K + c → False := by
        intro c d hc hd hcd
        rcases lt_or_gt_of_ne hij with h | h
        · have : (i + 1) * K ≤ j * K := Nat.mul_le_mul_right K h
          nlinarith
        · have : (j + 1) * K ≤ i * K := Nat.mul_le_mul_right K h
          nlinarith
      rcases k with k | k <;> rcases k' with k' | k'
      · exact key k k' k.isLt k'.isLt (by simpa [blockIdx] using hk')
      · exact absurd hk' (by simp [blockIdx])
      · exact absurd hk' (by simp [blockIdx])
      · exact key k k' k.isLt k'.isLt (by simpa [blockIdx] using hk')
    have hI := hind.indepFun_finset S S' hdisj hf
    have hmemS : ∀ k, blockIdx K (i * K) k ∈ S := fun k => by simp [S]
    have hmemS' : ∀ k, blockIdx K (j * K) k ∈ S' := fun k => by simp [S']
    have hφ : Measurable fun w : S → ℝ => Φ fun k => w ⟨blockIdx K (i * K) k, hmemS k⟩ :=
      hΦ.comp (measurable_pi_iff.2 fun k => measurable_pi_apply _)
    have hψ : Measurable fun w : S' → ℝ => Φ fun k => w ⟨blockIdx K (j * K) k, hmemS' k⟩ :=
      hΦ.comp (measurable_pi_iff.2 fun k => measurable_pi_apply _)
    exact hI.comp hφ hψ
  have hint : Integrable (X 0) P :=
    Integrable.of_bound (by
      have h2 := (hΦ.comp (hWm (0 * K))).aestronglyMeasurable (μ := P)
      exact h2) C
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        simpa [hX, hW] using hC ω)
  have h := strong_law_ae_real X hint hindep hident
  simpa [hX, hW] using h

private lemma integral_pm_one {X : Ω → ℝ} (hX : Measurable X) (hv : ∀ ω, X ω = 1 ∨ X ω = -1)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : P {ω | X ω = 1} = ENNReal.ofReal p) :
    ∫ ω, X ω ∂P = 2 * p - 1 := by
  have hs : MeasurableSet {ω | X ω = 1} := hX (measurableSet_singleton 1)
  have heq : X = fun ω => {ω | X ω = 1}.indicator (fun _ => (2 : ℝ)) ω - 1 := by
    funext ω
    rcases hv ω with h | h <;> simp [Set.indicator, h] <;> norm_num
  rw [heq, integral_sub ((integrable_const (2 : ℝ)).indicator hs) (integrable_const (1 : ℝ)),
    integral_indicator_const _ hs, integral_const]
  simp [measureReal_def, hp, ENNReal.toReal_ofReal hp0]
  ring

end Probability

/-! ### Solutions -/

section Solutions

variable {ε m T : ℝ} {u v : ℕ → ℝ}

-- The path from `x₀` glued from the explicit flows of the periods.
private noncomputable def explicitSol (ε m T : ℝ) (u v : ℕ → ℝ) (x₀ : ℝ × ℝ) (t : ℝ) :
    ℝ × ℝ :=
  flow (u ⌊t / T⌋₊ - ε) (v ⌊t / T⌋₊ - ε) m (t - ⌊t / T⌋₊ * T) (states ε m T u v x₀ ⌊t / T⌋₊)

private lemma floor_bounds (hT : 0 < T) {t : ℝ} (ht : 0 ≤ t) :
    (⌊t / T⌋₊ : ℝ) * T ≤ t ∧ t < (⌊t / T⌋₊ + 1) * T := by
  have h1 := Nat.floor_le (div_nonneg ht hT.le)
  have h2 := Nat.lt_floor_add_one (t / T)
  constructor
  · rwa [le_div_iff₀ hT] at h1
  · rwa [div_lt_iff₀ hT] at h2

private lemma floor_eq (hT : 0 < T) (k : ℕ) {t : ℝ} (h1 : k * T ≤ t) (h2 : t < (k + 1) * T) :
    ⌊t / T⌋₊ = k := by
  have ht0 : 0 ≤ t := le_trans (by positivity) h1
  rw [Nat.floor_eq_iff (div_nonneg ht0 hT.le)]
  exact ⟨(le_div_iff₀ hT).2 h1, (div_lt_iff₀ hT).2 h2⟩

private lemma explicitSol_eq (hT : 0 < T) (x₀ : ℝ × ℝ) (k : ℕ) {t : ℝ}
    (h1 : k * T ≤ t) (h2 : t ≤ (k + 1) * T) :
    explicitSol ε m T u v x₀ t =
      flow (u k - ε) (v k - ε) m (t - k * T) (states ε m T u v x₀ k) := by
  rcases h2.lt_or_eq with h2 | h2
  · simp only [explicitSol, floor_eq hT k h1 h2]
  · have hk : ⌊t / T⌋₊ = k + 1 := by
      rw [h2, mul_div_assoc, div_self hT.ne', mul_one]
      exact_mod_cast Nat.floor_natCast (R := ℝ) (k + 1)
    simp only [explicitSol, hk, states]
    rw [h2]
    push_cast
    rw [sub_self, flow_zero]
    congr 1
    ring

private lemma continuousOn_explicitSol (hm : 0 < m) (hT : 0 < T) (x₀ : ℝ × ℝ) :
    ContinuousOn (explicitSol ε m T u v x₀) (Ici 0) := by
  have hpiece : ∀ k : ℕ, ContinuousOn (explicitSol ε m T u v x₀) (Icc (k * T) ((k + 1) * T)) := by
    intro k
    refine (continuous_iff_continuousAt.2 fun t =>
      ((hasDerivAt_flow hm (u k - ε) (v k - ε) (states ε m T u v x₀ k)
        (t - k * T)).comp_sub_const t (k * T)).continuousAt).continuousOn.congr fun t ht => ?_
    exact explicitSol_eq hT x₀ k ht.1 ht.2
  have hinit : ∀ n : ℕ, ContinuousOn (explicitSol ε m T u v x₀) (Icc 0 (n * T)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hunion : Icc 0 (((n + 1 : ℕ) : ℝ) * T) =
          Icc 0 (n * T) ∪ Icc (n * T) ((n + 1) * T) := by
        push_cast
        exact (Icc_union_Icc_eq_Icc (by positivity) (by nlinarith)).symm
      rw [hunion]
      exact ih.union_of_isClosed (hpiece n) isClosed_Icc isClosed_Icc
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / T)
  have htn : t < n * T := (div_lt_iff₀ hT).1 hn
  have hmem : Icc 0 (n * T) ∈ 𝓝[Ici 0] t := by
    rw [← Ici_inter_Iic]
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htn))
  exact ((hinit n) t ⟨ht, htn.le⟩).mono_of_mem_nhdsWithin hmem

private lemma isTwoPatchSolution_explicitSol (hm : 0 < m) (hT : 0 < T) (x₀ : ℝ × ℝ) :
    IsTwoPatchSolution (fun t => u ⌊t / T⌋₊ - ε) (fun t => v ⌊t / T⌋₊ - ε) m
      (explicitSol ε m T u v x₀) := by
  refine ⟨continuousOn_explicitSol hm hT x₀, fun t ht => ?_⟩
  obtain ⟨hk1, hk2⟩ := floor_bounds hT ht
  set k := ⌊t / T⌋₊ with hk
  have hd := ((hasDerivAt_flow hm (u k - ε) (v k - ε) (states ε m T u v x₀ k)
    (t - k * T)).comp_sub_const t (k * T)).hasDerivWithinAt (s := Ici t)
  have heq : explicitSol ε m T u v x₀ =ᶠ[𝓝[Ici t] t]
      fun s => flow (u k - ε) (v k - ε) m (s - k * T) (states ε m T u v x₀ k) := by
    filter_upwards [Ico_mem_nhdsGE hk2] with s hs
    exact explicitSol_eq hT x₀ k (hk1.trans hs.1) hs.2.le
  have hval : explicitSol ε m T u v x₀ t =
      flow (u k - ε) (v k - ε) m (t - k * T) (states ε m T u v x₀ k) :=
    explicitSol_eq hT x₀ k hk1 hk2.le
  have h := hd.congr_of_eventuallyEq heq hval
  rw [← hval] at h
  exact h

private lemma explicitSol_zero (hT : 0 < T) (x₀ : ℝ × ℝ) : explicitSol ε m T u v x₀ 0 = x₀ := by
  rw [explicitSol_eq hT x₀ 0 (by simp) (by simpa using hT.le)]
  simp [states, flow_zero]

-- Every solution follows the explicit flows of the periods.
private lemma solution_eq (hm : 0 < m) (hT : 0 < T) {x : ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ}
    (hx : IsTwoPatchSolution (fun t => u ⌊t / T⌋₊ - ε) (fun t => v ⌊t / T⌋₊ - ε) m x)
    (h0 : x 0 = x₀) :
    ∀ k : ℕ, x (k * T) = states ε m T u v x₀ k ∧ ∀ t ∈ Icc (k * T) ((k + 1) * T),
      x t = flow (u k - ε) (v k - ε) m (t - k * T) (states ε m T u v x₀ k) := by
  have hstep : ∀ k : ℕ, ∀ t ∈ Icc (k * T) ((k + 1) * T),
      x t = flow (u k - ε) (v k - ε) m (t - k * T) (x (k * T)) := by
    intro k
    have hk0 : (0 : ℝ) ≤ k * T := by positivity
    refine eqOn_flow hm (hx.1.mono fun s hs => mem_Ici.2 (hk0.trans hs.1)) fun s hs => ?_
    have h := hx.2 s (hk0.trans hs.1)
    simp only [floor_eq hT k hs.1 hs.2] at h
    exact h
  intro k
  induction k with
  | zero =>
    refine ⟨by simpa [states] using h0, fun t ht => ?_⟩
    have := hstep 0 t ht
    simpa [states, h0] using this
  | succ k ih =>
    have hxk : x ((k + 1 : ℕ) * T) = states ε m T u v x₀ (k + 1) := by
      have h := ih.2 ((k + 1 : ℕ) * T) ⟨by push_cast; nlinarith, by push_cast; nlinarith⟩
      rw [h]
      simp only [states]
      congr 1
      push_cast
      ring
    refine ⟨hxk, fun t ht => ?_⟩
    rw [hstep (k + 1) t ht, hxk]

end Solutions

/-! ### The main theorem -/

-- The limit of the mean block growth per period, `lim β_K / K`.
private noncomputable def rateLim {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (z₁ z₂ : ℕ → Ω → ℝ) (ε m T : ℝ) : ℝ :=
  limUnder atTop fun K : ℕ =>
    (∫ ω, blockLog ε m T (K + 1) (fun k => Sum.elim z₁ z₂ (blockIdx (K + 1) 0 k) ω) ∂P) /
      (K + 1)

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {z₁ z₂ : ℕ → Ω → ℝ} {ε : ℝ}

private lemma ae_tendsto_log_states (hε : 0 < ε) (hε1 : ε < 1)
    (hmeas : ∀ n, Measurable (z₁ n) ∧ Measurable (z₂ n)) (hind : iIndepFun (Sum.elim z₁ z₂) P)
    (hval : ∀ n ω, (z₁ n ω = 1 ∨ z₁ n ω = -1) ∧ (z₂ n ω = 1 ∨ z₂ n ω = -1))
    (hp : ∀ n, P {ω | z₁ n ω = 1} = P {ω | z₁ 0 ω = 1} ∧
      P {ω | z₂ n ω = 1} = P {ω | z₂ 0 ω = 1})
    {m T : ℝ} (hm : 0 < m) (hT : 0 < T) {x₀ : ℝ × ℝ} (h1 : 0 < x₀.1) (h2 : 0 < x₀.2) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Real.log
        ((states ε m T (fun n => z₁ n ω) (fun n => z₂ n ω) x₀ n).1 +
          (states ε m T (fun n => z₁ n ω) (fun n => z₂ n ω) x₀ n).2) / n)
      atTop (𝓝 (rateLim P z₁ z₂ ε m T)) := by
  set C₁ := |Real.log (2 * lo m T)| + |Real.log (2 * Real.exp (3 * T))|
  -- the strong law for every block length
  have hslln : ∀ K : ℕ, ∀ᵐ ω ∂P, Tendsto (fun J : ℕ =>
      (∑ j ∈ Finset.range J, blockLog ε m T (K + 1)
        (fun k => Sum.elim z₁ z₂ (blockIdx (K + 1) (j * (K + 1)) k) ω)) / J) atTop
      (𝓝 (∫ ω, blockLog ε m T (K + 1)
        (fun k => Sum.elim z₁ z₂ (blockIdx (K + 1) 0 k) ω) ∂P)) := by
    intro K
    refine ae_tendsto_block hmeas hind hval hp (K + 1) (measurable_blockLog ε m T (K + 1))
      ((K + 1) * C₁ + |Real.log 2|) fun ω => ?_
    -- the block from `(1, 1)` is bounded
    set u' : ℕ → ℝ := seqL fun k => Sum.elim z₁ z₂ (blockIdx (K + 1) 0 k) ω
    set v' : ℕ → ℝ := seqR fun k => Sum.elim z₁ z₂ (blockIdx (K + 1) 0 k) ω
    have hu' : ∀ n, u' n = 1 ∨ u' n = -1 := by
      intro n
      simp only [u', seqL]
      split_ifs
      · exact (hval _ ω).1
      · exact Or.inl rfl
    have hv' : ∀ n, v' n = 1 ∨ v' n = -1 := by
      intro n
      simp only [v', seqR]
      split_ifs
      · exact (hval _ ω).2
      · exact Or.inl rfl
    have hx : (0 : ℝ × ℝ) ≤ (1, 1) := Prod.le_def.2 ⟨zero_le_one, zero_le_one⟩
    have hb : ∀ n : ℕ, |Real.log ((states ε m T u' v' (1, 1) n).1 +
        (states ε m T u' v' (1, 1) n).2) - Real.log 2| ≤ n * C₁ := by
      intro n
      induction n with
      | zero => norm_num [states]
      | succ n ih =>
        have hs := abs_log_step hε hε1 hm hT hu' hv' hx (by norm_num) n
        calc _ ≤ |Real.log ((states ε m T u' v' (1, 1) (n + 1)).1 +
              (states ε m T u' v' (1, 1) (n + 1)).2) -
              Real.log ((states ε m T u' v' (1, 1) n).1 + (states ε m T u' v' (1, 1) n).2)| +
            |Real.log ((states ε m T u' v' (1, 1) n).1 + (states ε m T u' v' (1, 1) n).2) -
              Real.log 2| := abs_sub_le _ _ _
          _ ≤ C₁ + n * C₁ := add_le_add hs ih
          _ = ((n + 1 : ℕ) : ℝ) * C₁ := by push_cast; ring
    have := hb (K + 1)
    unfold blockLog
    calc _ ≤ |Real.log ((states ε m T u' v' (1, 1) (K + 1)).1 +
          (states ε m T u' v' (1, 1) (K + 1)).2) - Real.log 2| + |Real.log 2| := by
          have := abs_add_le (Real.log ((states ε m T u' v' (1, 1) (K + 1)).1 +
            (states ε m T u' v' (1, 1) (K + 1)).2) - Real.log 2) (Real.log 2)
          simpa using this
      _ ≤ _ := by push_cast at this ⊢; linarith
  filter_upwards [ae_all_iff.2 hslln] with ω hω
  set u : ℕ → ℝ := fun n => z₁ n ω
  set v : ℕ → ℝ := fun n => z₂ n ω
  have hu : ∀ n, u n = 1 ∨ u n = -1 := fun n => (hval n ω).1
  have hv : ∀ n, v n = 1 ∨ v n = -1 := fun n => (hval n ω).2
  have hx₀ : 0 ≤ x₀ := Prod.le_def.2 ⟨h1.le, h2.le⟩
  unfold rateLim
  refine tendsto_of_blocks (C₀ := |Real.log (ratioBound m T x₀)|) (C₁ := C₁)
    (abs_log_step hε hε1 hm hT hu hv hx₀ (by linarith)) fun K => ⟨_, hω K, fun j => ?_⟩
  have h := abs_log_block hε hε1 hm hT hu hv h1 h2 (j * (K + 1)) (K + 1)
  have hcongr : states ε m T (seqL fun k => Sum.elim z₁ z₂ (blockIdx (K + 1) (j * (K + 1)) k) ω)
      (seqR fun k => Sum.elim z₁ z₂ (blockIdx (K + 1) (j * (K + 1)) k) ω) (1, 1) (K + 1) =
      states ε m T (fun i => u (j * (K + 1) + i)) (fun i => v (j * (K + 1) + i)) (1, 1)
        (K + 1) := by
    refine states_congr (1, 1) (K := K + 1) (fun i hi => ?_) (fun i hi => ?_) (K + 1) le_rfl
    · simp [seqL, hi, blockIdx, u]
    · simp [seqR, hi, blockIdx, v]
  have hjK : (j + 1) * (K + 1) = j * (K + 1) + (K + 1) := by ring
  unfold blockLog
  rw [hcongr, hjK]
  exact h

end Main

/-- **Inflation of the two-patch model under random choices of the growth rates.** Let
`0 < ε < 1` and `p₁, p₂ ∈ (0, 1)`, and let `z₁ⁿ` and `z₂ⁿ` (`n ≥ 0`) be independent random
variables with values in `{-1, 1}` on a probability space, with `P(z₁ⁿ = 1) = p₁` and
`P(z₂ⁿ = 1) = p₂`. For `T > 0`, on `[nT, (n + 1)T)` the first patch has growth rate `z₁ⁿ - ε`
and the second `z₂ⁿ - ε`. There is `Λ(m, T)` such that, for all `m > 0`, `T > 0` and initial
values with `x₁(0) > 0` and `x₂(0) > 0`, almost surely the model has a solution with that
initial value, and every such solution has `(1/t) log x₁(t) → Λ(m, T)` and
`(1/t) log x₂(t) → Λ(m, T)` as `t → ∞`. With `χ = p₁ (1 - p₂) + p₂ (1 - p₁) + p₁ + p₂ - 1 - ε`:
if `χ < 0`, then `Λ(m, T) < 0` for all `m > 0` and `T > 0`; if `χ > 0`, there is `m* > 0` such
that for every `m ∈ (0, m*)` there is `T*` with `Λ(m, T) > 0` for all `T ≥ T*`.

Benaïm, Lobry, Sari and Strickler state the limit of `U(t) / t` with
`U = (1/2) log (x₁ x₂)` (their Proposition 2.15) and do not treat the case `χ = 0`.

Source: Benaïm, Lobry, Sari and Strickler (2023), Lemma 2.14 and Propositions 2.15 and 2.16. -/
public theorem randomChoice_growthRate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε p₁ p₂ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) {z₁ z₂ : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (z₁ n) ∧ Measurable (z₂ n)) (hind : iIndepFun (Sum.elim z₁ z₂) P)
    (hval : ∀ n ω, (z₁ n ω = 1 ∨ z₁ n ω = -1) ∧ (z₂ n ω = 1 ∨ z₂ n ω = -1))
    (hp : ∀ n, P {ω | z₁ n ω = 1} = ENNReal.ofReal p₁ ∧
      P {ω | z₂ n ω = 1} = ENNReal.ofReal p₂) :
    ∃ Λ : ℝ → ℝ → ℝ,
      (∀ m T, 0 < m → 0 < T → ∀ x₀ : ℝ × ℝ, 0 < x₀.1 → 0 < x₀.2 → ∀ᵐ ω ∂P,
        (∃ x : ℝ → ℝ × ℝ, IsTwoPatchSolution (fun t => z₁ ⌊t / T⌋₊ ω - ε)
            (fun t => z₂ ⌊t / T⌋₊ ω - ε) m x ∧ x 0 = x₀) ∧
        ∀ x : ℝ → ℝ × ℝ,
          IsTwoPatchSolution (fun t => z₁ ⌊t / T⌋₊ ω - ε) (fun t => z₂ ⌊t / T⌋₊ ω - ε) m x →
            x 0 = x₀ →
            Tendsto (fun t => Real.log (x t).1 / t) atTop (𝓝 (Λ m T)) ∧
              Tendsto (fun t => Real.log (x t).2 / t) atTop (𝓝 (Λ m T))) ∧
      (p₁ * (1 - p₂) + p₂ * (1 - p₁) + p₁ + p₂ - 1 - ε < 0 →
        ∀ m T, 0 < m → 0 < T → Λ m T < 0) ∧
      (0 < p₁ * (1 - p₂) + p₂ * (1 - p₁) + p₁ + p₂ - 1 - ε →
        ∃ mstar, 0 < mstar ∧ ∀ m, 0 < m → m < mstar → ∃ Tstar, ∀ T, Tstar ≤ T → 0 < Λ m T)
    := by
  have hp' : ∀ n, P {ω | z₁ n ω = 1} = P {ω | z₁ 0 ω = 1} ∧
      P {ω | z₂ n ω = 1} = P {ω | z₂ 0 ω = 1} := fun n =>
    ⟨by rw [(hp n).1, (hp 0).1], by rw [(hp n).2, (hp 0).2]⟩
  have hmain := fun {m T : ℝ} (hm : 0 < m) (hT : 0 < T) {x₀ : ℝ × ℝ} (h1 : 0 < x₀.1)
      (h2 : 0 < x₀.2) => ae_tendsto_log_states hε hε1 hmeas hind hval hp' hm hT h1 h2
  -- the strong law for `max (z₁ⁿ, z₂ⁿ)`
  have hmax : ∀ᵐ ω ∂P, Tendsto (fun J : ℕ =>
      (∑ j ∈ Finset.range J, max (z₁ j ω) (z₂ j ω)) / J) atTop
      (𝓝 (p₁ * (1 - p₂) + p₂ * (1 - p₁) + p₁ + p₂ - 1)) := by
    have hΦ : Measurable fun w : Fin 1 ⊕ Fin 1 → ℝ => max (w (Sum.inl 0)) (w (Sum.inr 0)) :=
      (measurable_pi_apply _).max (measurable_pi_apply _)
    have h := ae_tendsto_block hmeas hind hval hp' 1 hΦ 1 fun ω => by
      rcases (hval 0 ω).1 with h1 | h1 <;> rcases (hval 0 ω).2 with h2 | h2 <;>
        simp [blockIdx, h1, h2]
    have hmean : ∫ ω, max (z₁ 0 ω) (z₂ 0 ω) ∂P =
        p₁ * (1 - p₂) + p₂ * (1 - p₁) + p₁ + p₂ - 1 := by
      have heq : (fun ω => max (z₁ 0 ω) (z₂ 0 ω)) =
          fun ω => (1 + z₁ 0 ω + z₂ 0 ω - z₁ 0 ω * z₂ 0 ω) / 2 := by
        funext ω
        rcases (hval 0 ω).1 with h1 | h1 <;> rcases (hval 0 ω).2 with h2 | h2 <;>
          rw [h1, h2] <;> norm_num
      have hI1 : Integrable (z₁ 0) P := Integrable.of_bound (hmeas 0).1.aestronglyMeasurable 1
        (Eventually.of_forall fun ω => by rcases (hval 0 ω).1 with h | h <;> simp [h])
      have hI2 : Integrable (z₂ 0) P := Integrable.of_bound (hmeas 0).2.aestronglyMeasurable 1
        (Eventually.of_forall fun ω => by rcases (hval 0 ω).2 with h | h <;> simp [h])
      have hI12 : Integrable (fun ω => z₁ 0 ω * z₂ 0 ω) P :=
        Integrable.of_bound ((hmeas 0).1.mul (hmeas 0).2).aestronglyMeasurable 1
          (Eventually.of_forall fun ω => by
            rcases (hval 0 ω).1 with h | h <;> rcases (hval 0 ω).2 with h' | h' <;> simp [h, h'])
      have hindep : IndepFun (z₁ 0) (z₂ 0) P :=
        hind.indepFun (i := Sum.inl 0) (j := Sum.inr 0) (by simp)
      have hmul : ∫ ω, z₁ 0 ω * z₂ 0 ω ∂P = (∫ ω, z₁ 0 ω ∂P) * ∫ ω, z₂ 0 ω ∂P :=
        hindep.integral_mul_eq_mul_integral (hmeas 0).1.aestronglyMeasurable
          (hmeas 0).2.aestronglyMeasurable
      have e1 := integral_pm_one (hmeas 0).1 (fun ω => (hval 0 ω).1) hp₁.1.le (hp 0).1
      have e2 := integral_pm_one (hmeas 0).2 (fun ω => (hval 0 ω).2) hp₂.1.le (hp 0).2
      rw [heq, integral_div,
        integral_sub (f := fun ω => 1 + z₁ 0 ω + z₂ 0 ω) (((integrable_const 1).add hI1).add hI2)
          hI12,
        integral_add (f := fun ω => 1 + z₁ 0 ω) ((integrable_const 1).add hI1) hI2,
        integral_add (f := fun _ => (1 : ℝ)) (integrable_const 1) hI1, hmul, e1, e2,
        integral_const]
      simp only [probReal_univ, one_smul]
      ring
    rw [← hmean]
    simpa [blockIdx] using h
  set χ := p₁ * (1 - p₂) + p₂ * (1 - p₁) + p₁ + p₂ - 1 - ε with hχ
  refine ⟨fun m T => rateLim P z₁ z₂ ε m T / T, ?_, ?_, ?_⟩
  · -- the almost sure growth rate
    intro m T hm hT x₀ h1 h2
    filter_upwards [hmain hm hT h1 h2] with ω hω
    set u : ℕ → ℝ := fun n => z₁ n ω
    set v : ℕ → ℝ := fun n => z₂ n ω
    have hu : ∀ n, u n = 1 ∨ u n = -1 := fun n => (hval n ω).1
    have hv : ∀ n, v n = 1 ∨ v n = -1 := fun n => (hval n ω).2
    refine ⟨⟨explicitSol ε m T u v x₀, isTwoPatchSolution_explicitSol hm hT x₀,
      explicitSol_zero hT x₀⟩, fun x hx h0 => ?_⟩
    have hsol := solution_eq (u := u) (v := v) hm hT hx h0
    have hx₀ : 0 ≤ x₀ := Prod.le_def.2 ⟨h1.le, h2.le⟩
    set L : ℕ → ℝ := fun n => Real.log ((states ε m T u v x₀ n).1 + (states ε m T u v x₀ n).2)
    set C₂ := |Real.log (lo m T * ratioBound m T x₀)| + |Real.log (2 * Real.exp (3 * T))|
    have hlo := lo_pos hm hT
    have hα := ratioBound_pos hm hT h1 h2
    -- within a period, each log-density is within `C₂` of the log of the total density at the
    -- start of the period
    have hbound : ∀ t, 0 ≤ t → |Real.log (x t).1 - L ⌊t / T⌋₊| ≤ C₂ ∧
        |Real.log (x t).2 - L ⌊t / T⌋₊| ≤ C₂ := by
      intro t ht
      obtain ⟨hk1, hk2⟩ := floor_bounds hT ht
      set k := ⌊t / T⌋₊
      have hxt := (hsol k).2 t ⟨hk1, hk2.le⟩
      obtain ⟨hy, hys⟩ := states_pos hε hε1 hm hT hu hv hx₀ (by linarith) k
      obtain ⟨hr1, hr2⟩ := states_ratio hε hε1 hm hT hu hv h1 h2 k
      obtain ⟨hi1, hi2, hi3⟩ := flow_inner hm (mem_rates hε hε1 (hu k)) (mem_rates hε hε1 (hv k))
        (T := T) ⟨sub_nonneg.2 hk1, by linarith⟩ hy
      obtain ⟨p1, p2⟩ := Prod.le_def.1 (flow_nonneg (a := u k - ε) (b := v k - ε) hm
        (sub_nonneg.2 hk1) hy)
      simp only [Prod.fst_zero, Prod.snd_zero] at p1 p2
      rw [hxt]
      set y := states ε m T u v x₀ k
      set y' := flow (u k - ε) (v k - ε) m (t - k * T) y
      have hlow : lo m T * ratioBound m T x₀ * (y.1 + y.2) ≤ y'.1 ∧
          lo m T * ratioBound m T x₀ * (y.1 + y.2) ≤ y'.2 := by
        constructor <;> nlinarith
      have hpos : 0 < lo m T * ratioBound m T x₀ * (y.1 + y.2) := by positivity
      have key : ∀ w : ℝ, lo m T * ratioBound m T x₀ * (y.1 + y.2) ≤ w →
          w ≤ 2 * Real.exp (3 * T) * (y.1 + y.2) → |Real.log w - L k| ≤ C₂ := by
        intro w hw1 hw2
        have k1 : Real.log (lo m T * ratioBound m T x₀) + L k ≤ Real.log w := by
          rw [← Real.log_mul (by positivity) hys.ne']
          exact Real.log_le_log hpos hw1
        have k2 : Real.log w ≤ Real.log (2 * Real.exp (3 * T)) + L k := by
          rw [← Real.log_mul (by positivity) hys.ne']
          exact Real.log_le_log (hpos.trans_le hw1) hw2
        rw [abs_le]
        constructor <;> linarith [neg_abs_le (Real.log (lo m T * ratioBound m T x₀)),
          le_abs_self (Real.log (2 * Real.exp (3 * T))),
          abs_nonneg (Real.log (lo m T * ratioBound m T x₀)),
          abs_nonneg (Real.log (2 * Real.exp (3 * T)))]
      exact ⟨key _ hlow.1 (by linarith), key _ hlow.2 (by linarith)⟩
    have hfl : Tendsto (fun t : ℝ => ⌊t / T⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hT)
    have hL : Tendsto (fun t : ℝ => L ⌊t / T⌋₊ / ⌊t / T⌋₊) atTop (𝓝 (rateLim P z₁ z₂ ε m T)) :=
      hω.comp hfl
    have hn : Tendsto (fun t : ℝ => (⌊t / T⌋₊ : ℝ) / t) atTop (𝓝 (1 / T)) := by
      have h := (tendsto_nat_floor_div_atTop (R := ℝ)).comp (tendsto_id.atTop_div_const hT)
      have h' := h.div_const T
      refine h'.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      simp only [Function.comp_apply, id]
      field_simp
    have hlim : ∀ i : Fin 2, Tendsto (fun t => (Real.log (if i = 0 then (x t).1 else (x t).2) -
        L ⌊t / T⌋₊) / t) atTop (𝓝 0) := by
      intro i
      refine MathlibExt.Asymptotics.tendsto_div_of_abs_sub_mul_le (C := C₂) (L := 0)
        (g := fun t => t) tendsto_id ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [zero_mul, sub_zero]
      split_ifs
      · exact (hbound t ht).1
      · exact (hbound t ht).2
    have hcomb : ∀ i : Fin 2, Tendsto (fun t => Real.log (if i = 0 then (x t).1 else (x t).2) / t)
        atTop (𝓝 (rateLim P z₁ z₂ ε m T / T)) := by
      intro i
      have h := (hlim i).add (hL.mul hn)
      rw [zero_add, mul_one_div] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop T] with t ht
      have ht0 : 0 < t := hT.trans_le ht
      have hk : (1 : ℝ) ≤ ⌊t / T⌋₊ := by
        have : (1 : ℕ) ≤ ⌊t / T⌋₊ := Nat.le_floor (by rw [le_div_iff₀ hT]; simpa using ht)
        exact_mod_cast this
      field_simp
      ring
    exact ⟨by simpa using hcomb 0, by simpa using hcomb 1⟩
  · -- `χ < 0`
    intro hneg m T hm hT
    obtain ⟨ω, hω1, hω2⟩ := ((hmain hm hT (x₀ := (1, 1)) (by norm_num) (by norm_num)).and
      hmax).exists
    set u : ℕ → ℝ := fun n => z₁ n ω
    set v : ℕ → ℝ := fun n => z₂ n ω
    have hu : ∀ n, u n = 1 ∨ u n = -1 := fun n => (hval n ω).1
    have hv : ∀ n, v n = 1 ∨ v n = -1 := fun n => (hval n ω).2
    have hx0 : (0 : ℝ × ℝ) ≤ (1, 1) := Prod.le_def.2 ⟨zero_le_one, zero_le_one⟩
    have hle : ∀ n : ℕ, Real.log ((states ε m T u v (1, 1) n).1 + (states ε m T u v (1, 1) n).2) ≤
        Real.log 2 + T * ((∑ j ∈ Finset.range n, max (u j) (v j)) - n * ε) := by
      intro n
      induction n with
      | zero => norm_num [states]
      | succ n ih =>
        have := log_step_le hε hε1 hm hT hu hv hx0 (by norm_num) n
        rw [Finset.sum_range_succ]
        push_cast
        nlinarith
    have hlim2 : Tendsto (fun n : ℕ => Real.log 2 / n +
        T * ((∑ j ∈ Finset.range n, max (u j) (v j)) / n - ε)) atTop
        (𝓝 (0 + T * (p₁ * (1 - p₂) + p₂ * (1 - p₁) + p₁ + p₂ - 1 - ε))) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
        ((hω2.sub_const ε).const_mul T)
    have hineq := le_of_tendsto_of_tendsto hω1 hlim2 (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_iff₀ hn']
      have := hle n
      have e : (Real.log 2 / n + T * ((∑ j ∈ Finset.range n, max (u j) (v j)) / n - ε)) * n =
          Real.log 2 + T * ((∑ j ∈ Finset.range n, max (u j) (v j)) - n * ε) := by
        field_simp
      linarith)
    rw [zero_add] at hineq
    have : rateLim P z₁ z₂ ε m T < 0 := by nlinarith
    exact div_neg_of_neg_of_pos this hT
  · -- `χ > 0`
    intro hpos
    refine ⟨min 1 (χ / 2), lt_min one_pos (by linarith), fun m hm hmstar => ?_⟩
    have hm1 : m ≤ 1 := (lt_min_iff.1 hmstar).1.le
    have hmχ : m < χ / 2 := (lt_min_iff.1 hmstar).2
    have hlog : Real.log (m / 8) < 0 := Real.log_neg (by positivity) (by linarith)
    refine ⟨max (1 / m) (-2 * Real.log (m / 8) / χ), fun T hT => ?_⟩
    have hT1 : 1 / m ≤ T := (le_max_left _ _).trans hT
    have hT2 : -2 * Real.log (m / 8) / χ ≤ T := (le_max_right _ _).trans hT
    have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT1
    have hmT : 1 ≤ m * T := by
      rw [div_le_iff₀ hm] at hT1
      linarith
    obtain ⟨ω, hω1, hω2⟩ := ((hmain hm hTpos (x₀ := (1, 1)) (by norm_num) (by norm_num)).and
      hmax).exists
    set u : ℕ → ℝ := fun n => z₁ n ω
    set v : ℕ → ℝ := fun n => z₂ n ω
    have hu : ∀ n, u n = 1 ∨ u n = -1 := fun n => (hval n ω).1
    have hv : ∀ n, v n = 1 ∨ v n = -1 := fun n => (hval n ω).2
    have hx0 : (0 : ℝ × ℝ) ≤ (1, 1) := Prod.le_def.2 ⟨zero_le_one, zero_le_one⟩
    have hge : ∀ n : ℕ, Real.log 2 + n * Real.log (m / 8) +
        T * ((∑ j ∈ Finset.range n, max (u j) (v j)) - n * (ε + m)) ≤
        Real.log ((states ε m T u v (1, 1) n).1 + (states ε m T u v (1, 1) n).2) := by
      intro n
      induction n with
      | zero => norm_num [states]
      | succ n ih =>
        have := le_log_step hε hε1 hm hm1 hmT hu hv hx0 (by norm_num) n
        rw [Finset.sum_range_succ]
        push_cast
        nlinarith
    have hlim2 : Tendsto (fun n : ℕ => Real.log 2 / n + Real.log (m / 8) +
        T * ((∑ j ∈ Finset.range n, max (u j) (v j)) / n - (ε + m))) atTop
        (𝓝 (0 + Real.log (m / 8) +
          T * (p₁ * (1 - p₂) + p₂ * (1 - p₁) + p₁ + p₂ - 1 - (ε + m)))) :=
      ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds).add
        ((hω2.sub_const (ε + m)).const_mul T)
    have hineq := le_of_tendsto_of_tendsto hlim2 hω1 (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [le_div_iff₀ hn']
      have := hge n
      have e : (Real.log 2 / n + Real.log (m / 8) +
          T * ((∑ j ∈ Finset.range n, max (u j) (v j)) / n - (ε + m))) * n =
          Real.log 2 + n * Real.log (m / 8) +
            T * ((∑ j ∈ Finset.range n, max (u j) (v j)) - n * (ε + m)) := by
        field_simp
      linarith)
    rw [zero_add] at hineq
    have hT2' : -2 * Real.log (m / 8) ≤ T * χ := by
      rw [div_le_iff₀ (by linarith)] at hT2
      linarith
    have : 0 < rateLim P z₁ z₂ ε m T := by nlinarith
    exact div_pos this hTpos

end WantedExt.Biology.Ecology.TwoPatchRandomInflationWanted
