/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.EquilibriumStability
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# The two-strategy replicator equation with one sign change

For `G : ℝ → ℝ` with `|G| ≤ 1`, solutions of the replicator equation `x' = x (1 - x) G(x)` starting
in `(0, 1)` stay there (`mem_Ioo_of_replicator`). If moreover `G` is continuous on `(0, 1)`,
positive below a point `a ∈ [0, 1]` and negative above it, every such solution approaches `a`
monotonically and tends to it (`tendsto_of_replicator`), so `a` is globally stable on `(0, 1)`
(`isGloballyStable_of_replicator`). `G` need not be Lipschitz, so solutions need not be unique;
the results hold for every solution.

## Main results

* `mem_Ioo_of_replicator`: solutions starting in `(0, 1)` stay in `(0, 1)`.
* `tendsto_of_replicator`: with one sign change at `a`, solutions approach `a` and tend to it.
* `isGloballyStable_of_replicator`: with one sign change at `a`, `a` is globally stable on
  `(0, 1)`.

## Implementation notes

A solution starting at or below `a` cannot cross `a`, since `G ≤ 0` just above `a`, and it is
nondecreasing. While it stays below `a - ε`, it grows at least at the rate
`min_{[x(0), a - ε]} y (1 - y) G(y) > 0`, so it comes within `ε` of `a`. The reflection
`x ↦ 1 - x`, `G ↦ -G(1 - ·)` reduces the case above `a` to this one.
-/

@[expose] public section

open Filter Set Real
open scoped Topology
open MathlibExt.Dynamics.EquilibriumStability

namespace MathlibExt.Analysis.ODE

variable {G : ℝ → ℝ} {x : ℝ → ℝ}

/-- **Solutions of a two-strategy replicator equation stay in `(0, 1)`.** Let `G : ℝ → ℝ` satisfy
`|G| ≤ 1`. A solution of `x' = x (1 - x) G(x)` on `[0, ∞)` with `x(0) ∈ (0, 1)` has
`x(t) ∈ (0, 1)` for every `t ≥ 0`. No continuity of `G` is needed: `x e^t` and `(1 - x) e^t`
are nondecreasing while `x ∈ (0, 1)`.

Source: derived here. -/
theorem mem_Ioo_of_replicator (hGb : ∀ y, |G y| ≤ 1)
    (hx : IsIntegralCurveOn x (fun _ y => y * (1 - y) * G y) (Ici 0)) (hx0 : x 0 ∈ Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) : x t ∈ Ioo (0 : ℝ) 1 := by
  have hcont : ContinuousOn x (Ici 0) := fun s hs => (hx s hs).continuousWithinAt
  by_contra hout
  set S := {s ∈ Icc 0 t | x s ∉ Ioo (0 : ℝ) 1} with hS
  have hSne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hout⟩
  have hSclosed : IsClosed S := by
    have : IsClosed {s ∈ Icc 0 t | x s ∈ (Ioo (0 : ℝ) 1)ᶜ} :=
      ((hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
        isOpen_Ioo.isClosed_compl)
    exact this
  set T := sInf S with hT
  have hTS : T ∈ S := hSclosed.csInf_mem hSne ⟨0, fun s hs => hs.1.1⟩
  have hT0 : 0 < T := by
    rcases eq_or_lt_of_le hTS.1.1 with h | h
    · exact absurd (h ▸ hx0) hTS.2
    · exact h
  have hbefore : ∀ s ∈ Ico 0 T, x s ∈ Ioo (0 : ℝ) 1 := by
    intro s hs
    by_contra h
    have : T ≤ s := csInf_le ⟨0, fun s hs => hs.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hTS.1.2⟩, h⟩
    linarith [hs.2]
  -- exponential lower bounds on `x` and `1 - x` before `T`
  have hderiv : ∀ s ∈ Ioo 0 T, HasDerivAt x (x s * (1 - x s) * G (x s)) s := fun s hs =>
    (hx s (le_of_lt hs.1)).hasDerivAt (Ici_mem_nhds hs.1)
  have hlow : ∀ s ∈ Ico 0 T, x 0 * exp (-s) ≤ x s := by
    have hmono : MonotoneOn (fun s => exp s * x s) (Ico 0 T) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun s => exp s * x s + exp s * (x s * (1 - x s) * G (x s))) (convex_Ico 0 T)
        (fun s hs => ((continuous_exp.continuousAt.continuousWithinAt).mul
          ((hcont s hs.1).mono Ico_subset_Ici_self))) (fun s hs => ?_) (fun s hs => ?_)
      · rw [interior_Ico] at hs
        exact ((hasDerivAt_exp s).mul (hderiv s hs)).hasDerivWithinAt
      · rw [interior_Ico] at hs
        have hxs := hbefore s ⟨le_of_lt hs.1, hs.2⟩
        have hG := abs_le.1 (hGb (x s))
        have : -(x s) ≤ x s * (1 - x s) * G (x s) := by
          have h1 : 0 ≤ x s * (1 - x s) := mul_nonneg hxs.1.le (by linarith [hxs.2])
          have h2 : x s * (1 - x s) ≤ x s := by nlinarith [hxs.1]
          nlinarith [hG.1]
        have := exp_pos s
        nlinarith
    intro s hs
    have := hmono ⟨le_rfl, hT0⟩ hs hs.1
    simp only [exp_zero, one_mul] at this
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos s), mul_comm]
    exact this
  have hlow' : ∀ s ∈ Ico 0 T, (1 - x 0) * exp (-s) ≤ 1 - x s := by
    have hmono : MonotoneOn (fun s => exp s * (1 - x s)) (Ico 0 T) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun s => exp s * (1 - x s) + exp s * -(x s * (1 - x s) * G (x s)))
        (convex_Ico 0 T) (fun s hs => ((continuous_exp.continuousAt.continuousWithinAt).mul
          (continuousWithinAt_const.sub ((hcont s hs.1).mono Ico_subset_Ici_self))))
        (fun s hs => ?_) (fun s hs => ?_)
      · rw [interior_Ico] at hs
        exact ((hasDerivAt_exp s).mul ((hderiv s hs).const_sub 1)).hasDerivWithinAt
      · rw [interior_Ico] at hs
        have hxs := hbefore s ⟨le_of_lt hs.1, hs.2⟩
        have hG := abs_le.1 (hGb (x s))
        have : -(1 - x s) ≤ -(x s * (1 - x s) * G (x s)) := by
          have h1 : 0 ≤ x s * (1 - x s) := mul_nonneg hxs.1.le (by linarith [hxs.2])
          have h2 : x s * (1 - x s) ≤ 1 - x s := by nlinarith [hxs.2]
          nlinarith [hG.2]
        have := exp_pos s
        nlinarith
    intro s hs
    have := hmono ⟨le_rfl, hT0⟩ hs hs.1
    simp only [exp_zero, one_mul] at this
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos s), mul_comm]
    exact this
  -- pass to the limit at `T`
  have hcT : ContinuousWithinAt x (Iio T) T :=
    ((hcont T hTS.1.1).mono_of_mem_nhdsWithin (by
      filter_upwards [Ioo_mem_nhdsLT hT0] with s hs using le_of_lt hs.1))
  have hlim : Tendsto x (𝓝[<] T) (𝓝 (x T)) := hcT.tendsto
  have hev : ∀ᶠ s in 𝓝[<] T, s ∈ Ico 0 T := by
    filter_upwards [Ioo_mem_nhdsLT hT0] with s hs using ⟨le_of_lt hs.1, hs.2⟩
  have hexpT : Tendsto (fun s => exp (-s)) (𝓝[<] T) (𝓝 (exp (-T))) :=
    (continuous_exp.comp continuous_neg).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : x 0 * exp (-T) ≤ x T :=
    le_of_tendsto_of_tendsto (hexpT.const_mul (x 0)) hlim
      (hev.mono fun s hs => hlow s hs)
  have h2 : (1 - x 0) * exp (-T) ≤ 1 - x T :=
    le_of_tendsto_of_tendsto (hexpT.const_mul (1 - x 0)) (tendsto_const_nhds.sub hlim)
      (hev.mono fun s hs => hlow' s hs)
  have hp1 : 0 < x 0 * exp (-T) := mul_pos hx0.1 (exp_pos _)
  have hp2 : 0 < (1 - x 0) * exp (-T) := mul_pos (by linarith [hx0.2]) (exp_pos _)
  exact hTS.2 ⟨by linarith, by linarith⟩

-- A solution starting at or below a point `a ∈ (0, 1]` where `G` changes sign from positive to
-- negative stays between its start and `a`, increases, and tends to `a`.
private theorem tendsto_of_replicator_le (hGb : ∀ y, |G y| ≤ 1) (hGc : ContinuousOn G (Ioo 0 1))
    {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hpos : ∀ y ∈ Ioo (0 : ℝ) 1, y < a → 0 < G y)
    (hneg : ∀ y ∈ Ioo (0 : ℝ) 1, a < y → G y < 0)
    (hx : IsIntegralCurveOn x (fun _ y => y * (1 - y) * G y) (Ici 0)) (hx0 : x 0 ∈ Ioo (0 : ℝ) 1)
    (hxa : x 0 ≤ a) :
    (∀ t, 0 ≤ t → x t ∈ Icc (x 0) a) ∧ Tendsto x atTop (𝓝 a) := by
  have hin := fun t (ht : 0 ≤ t) => mem_Ioo_of_replicator hGb hx hx0 ht
  have hcont : ContinuousOn x (Ici 0) := fun s hs => (hx s hs).continuousWithinAt
  have hderiv : ∀ s, 0 < s → HasDerivAt x (x s * (1 - x s) * G (x s)) s := fun s hs =>
    (hx s (le_of_lt hs)).hasDerivAt (Ici_mem_nhds hs)
  -- no crossing of `a`
  have hle : ∀ t, 0 ≤ t → x t ≤ a := by
    intro t ht
    by_contra! hgt
    set S := {s ∈ Icc 0 t | x s ≤ a}
    have hSne : S.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hxa⟩
    have hSclosed : IsClosed S :=
      (hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    set τ := sSup S
    have hτS : τ ∈ S := hSclosed.csSup_mem hSne ⟨t, fun s hs => hs.1.2⟩
    have hτt : τ < t := lt_of_le_of_ne hτS.1.2 (fun h => by rw [h] at hτS; linarith [hτS.2])
    have hafter : ∀ s ∈ Ioc τ t, a < x s := by
      intro s hs
      by_contra! h
      have : s ≤ τ := le_csSup ⟨t, fun s hs => hs.1.2⟩ ⟨⟨hτS.1.1.trans hs.1.le, hs.2⟩, h⟩
      linarith [hs.1]
    have hanti : AntitoneOn x (Icc τ t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => x s * (1 - x s) * G (x s))
        (convex_Icc τ t) ((hcont.mono fun s hs => hτS.1.1.trans hs.1)) (fun s hs => ?_)
        (fun s hs => ?_)
      · rw [interior_Icc] at hs
        exact (hderiv s (lt_of_le_of_lt hτS.1.1 hs.1)).hasDerivWithinAt
      · rw [interior_Icc] at hs
        have hxs := hin s (hτS.1.1.trans hs.1.le)
        have := hneg (x s) hxs (hafter s ⟨hs.1, hs.2.le⟩)
        have h1 : 0 < x s * (1 - x s) := mul_pos hxs.1 (by linarith [hxs.2])
        nlinarith
    have := hanti ⟨le_rfl, hτt.le⟩ ⟨hτt.le, le_rfl⟩ hτt.le
    linarith [hτS.2]
  -- `x` increases
  have hGa : ∀ y ∈ Ioo (0 : ℝ) 1, y ≤ a → 0 ≤ G y := by
    intro y hy hya
    rcases eq_or_lt_of_le hya with h | h
    · -- `G a ≥ 0` by continuity, as `G > 0` on the left of `a`
      rw [h] at hy ⊢
      have hc : ContinuousAt G a := hGc.continuousAt (Ioo_mem_nhds hy.1 hy.2)
      have hev : ∀ᶠ z in 𝓝[<] a, 0 < G z := by
        filter_upwards [Ioo_mem_nhdsLT hy.1] with z hz using
          hpos z ⟨hz.1, hz.2.trans hy.2⟩ hz.2
      exact ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) (hev.mono fun z hz => hz.le)
    · exact (hpos y hy h).le
  have hmono : MonotoneOn x (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => x s * (1 - x s) * G (x s))
      (convex_Ici 0) hcont (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Ici] at hs; exact (hderiv s hs).hasDerivWithinAt
    · rw [interior_Ici] at hs
      have hxs := hin s (le_of_lt hs)
      exact mul_nonneg (mul_nonneg hxs.1.le (by linarith [hxs.2]))
        (hGa (x s) hxs (hle s (le_of_lt hs)))
  have hbetween : ∀ t, 0 ≤ t → x t ∈ Icc (x 0) a := fun t ht =>
    ⟨hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht, hle t ht⟩
  refine ⟨hbetween, ?_⟩
  -- `x` comes within `ε` of `a`
  have hclose : ∀ ε > 0, ∃ t₀, 0 ≤ t₀ ∧ a - ε < x t₀ := by
    intro ε hε
    by_contra! hfar
    have hx0ε : x 0 ≤ a - ε := hfar 0 le_rfl
    -- `G` has a positive minimum on `[x 0, a - ε]`
    have hsub : Icc (x 0) (a - ε) ⊆ Ioo 0 1 := fun y hy =>
      ⟨hx0.1.trans_le hy.1, by linarith [hy.2, ha.2]⟩
    obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x 0, le_rfl, hx0ε⟩
      (hGc.mono hsub)
    have hδ : 0 < G y₀ := hpos y₀ (hsub hy₀) (by linarith [hy₀.2])
    set η := x 0 * ε with hη
    have hη0 : 0 < η := mul_pos hx0.1 hε
    have hrate : ∀ s, 0 < s → G y₀ * η ≤ x s * (1 - x s) * G (x s) := by
      intro s hs
      have hxs : x s ∈ Icc (x 0) (a - ε) := ⟨(hbetween s hs.le).1, hfar s hs.le⟩
      have h1 : η ≤ x s * (1 - x s) := by
        rw [hη]
        have : ε ≤ 1 - x s := by linarith [hxs.2, ha.2]
        exact mul_le_mul hxs.1 this hε.le (hx0.1.le.trans hxs.1)
      have h2 : G y₀ ≤ G (x s) := hmin hxs
      have := mul_le_mul h1 h2 hδ.le (mul_nonneg (hx0.1.le.trans hxs.1)
        (by linarith [hxs.2, ha.2]))
      linarith
    have hgrow : MonotoneOn (fun s => x s - G y₀ * η * s) (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun s => x s * (1 - x s) * G (x s) - G y₀ * η * 1) (convex_Ici 0)
        (hcont.sub (continuousOn_const.mul continuousOn_id)) (fun s hs => ?_) (fun s hs => ?_)
      · rw [interior_Ici] at hs
        exact ((hderiv s hs).sub ((hasDerivAt_id s).const_mul (G y₀ * η))).hasDerivWithinAt
      · rw [interior_Ici] at hs
        have := hrate s hs
        linarith
    set t₁ := (a - x 0) / (G y₀ * η) + 1 with ht₁
    have ht₁0 : 0 ≤ t₁ := by
      have : 0 ≤ (a - x 0) / (G y₀ * η) := div_nonneg (by linarith) (mul_pos hδ hη0).le
      linarith
    have := hgrow (mem_Ici.2 le_rfl) (mem_Ici.2 ht₁0) ht₁0
    simp only [mul_zero, sub_zero] at this
    have hkey : G y₀ * η * t₁ = (a - x 0) + G y₀ * η := by
      rw [ht₁, mul_add, mul_div_cancel₀ _ (mul_pos hδ hη0).ne', mul_one]
    have := hfar t₁ ht₁0
    nlinarith [mul_pos hδ hη0]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t₀, ht₀, hxt₀⟩ := hclose ε hε
  refine ⟨t₀, fun t ht => ?_⟩
  have h1 := hmono (mem_Ici.2 ht₀) (mem_Ici.2 (ht₀.trans ht)) ht
  have h2 := hle t (ht₀.trans ht)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Two-strategy replicator equation with one sign change.** Let `G : ℝ → ℝ` satisfy `|G| ≤ 1`,
be continuous on `(0, 1)`, positive on `(0, a)` and negative on `(a, 1)` for some `a ∈ [0, 1]`.
Every solution of `x' = x (1 - x) G(x)` on `[0, ∞)` with `x(0) ∈ (0, 1)` satisfies
`|x(t) - a| ≤ |x(0) - a|` for `t ≥ 0` and tends to `a`. Solutions need not be unique.

Source: derived here. -/
theorem tendsto_of_replicator (hGb : ∀ y, |G y| ≤ 1) (hGc : ContinuousOn G (Ioo 0 1))
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hpos : ∀ y ∈ Ioo (0 : ℝ) 1, y < a → 0 < G y)
    (hneg : ∀ y ∈ Ioo (0 : ℝ) 1, a < y → G y < 0)
    (hx : IsIntegralCurveOn x (fun _ y => y * (1 - y) * G y) (Ici 0)) (hx0 : x 0 ∈ Ioo (0 : ℝ) 1) :
    (∀ t, 0 ≤ t → |x t - a| ≤ |x 0 - a|) ∧ Tendsto x atTop (𝓝 a) := by
  rcases le_or_gt (x 0) a with hxa | hxa
  · obtain ⟨hb, hlim⟩ := tendsto_of_replicator_le hGb hGc ⟨hx0.1.trans_le hxa, ha.2⟩ hpos hneg
      hx hx0 hxa
    refine ⟨fun t ht => ?_, hlim⟩
    have := hb t ht
    rw [abs_of_nonpos (by linarith [this.2]), abs_of_nonpos (by linarith)]
    linarith [this.1]
  · -- reflect `x ↦ 1 - x`
    set G' : ℝ → ℝ := fun y => -G (1 - y)
    have hG'b : ∀ y, |G' y| ≤ 1 := fun y => by simp only [G', abs_neg]; exact hGb _
    have hG'c : ContinuousOn G' (Ioo 0 1) := by
      refine (hGc.comp (f := fun y => 1 - y) (continuousOn_const.sub continuousOn_id)
        fun y hy => ?_).neg
      simp only [mem_Ioo]
      constructor <;> linarith [hy.1, hy.2]
    have hx' : IsIntegralCurveOn (fun t => 1 - x t) (fun _ y => y * (1 - y) * G' y) (Ici 0) := by
      intro t ht
      have := (hx t ht).const_sub 1
      convert this using 1
      simp only [G', sub_sub_cancel]
      ring
    have ha' : 1 - a ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hx0.2], by linarith [ha.1]⟩
    obtain ⟨hb, hlim⟩ := tendsto_of_replicator_le hG'b hG'c ha'
      (fun y hy hya => by
        simp only [G']
        have := hneg (1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ (by linarith)
        linarith)
      (fun y hy hya => by
        simp only [G']
        have := hpos (1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ (by linarith)
        linarith)
      hx' ⟨by linarith [hx0.2], by linarith [hx0.1]⟩ (by linarith)
    refine ⟨fun t ht => ?_, ?_⟩
    · have := hb t ht
      rw [abs_of_nonneg (by linarith [this.2]), abs_of_nonneg (by linarith)]
      linarith [this.1]
    · have := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
      simp only [sub_sub_cancel] at this
      exact this

/-- **Global stability for a two-strategy replicator equation with one sign change.** Let
`G : ℝ → ℝ` satisfy `|G| ≤ 1`, be continuous on `(0, 1)`, positive on `(0, a)` and negative on
`(a, 1)` for some `a ∈ [0, 1]`. Then `a` is globally stable on `(0, 1)` for
`x' = x (1 - x) G(x)`: Lyapunov stable for the solutions on `[0, ∞)` starting in `(0, 1)`, which
all tend to `a`.

Source: derived here. -/
theorem isGloballyStable_of_replicator (hGb : ∀ y, |G y| ≤ 1)
    (hGc : ContinuousOn G (Ioo 0 1)) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ y ∈ Ioo (0 : ℝ) 1, y < a → 0 < G y) (hneg : ∀ y ∈ Ioo (0 : ℝ) 1, a < y → G y < 0) :
    IsGloballyStable (fun x => IsIntegralCurveOn x (fun _ y => y * (1 - y) * G y) (Ici 0)) a
      (Ioo 0 1) :=
  ⟨fun ε hε => ⟨ε, hε, fun _y hx hx0 hδ t ht =>
      ((tendsto_of_replicator hGb hGc ha hpos hneg hx hx0).1 t ht).trans_lt hδ⟩,
    fun _y hx hx0 => (tendsto_of_replicator hGb hGc ha hpos hneg hx hx0).2⟩

end MathlibExt.Analysis.ODE
