/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.OptimalMoebius.Defs
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.Real

/-!
# The bend foliation of a paper Moebius band

Let $f$ be a continuous map on the strip $[0,1] \times \mathbb{R}$, invariant under the glide
reflection $g(x, y) = (1 - x, y + a)$, and let $U$ be a subset of the strip (for a smooth
isometric map, the set where the second fundamental form does not vanish). Assume:

* through every interior point of $U$ there is a ruling contained in $U$;
* two different rulings never meet in a point of $U$;
* $f$ is affine on the closure of every open convex subset of the open strip that misses $U$;
* $U$ is relatively open in the strip, glide-invariant and nonempty.

Then the strip is foliated by rulings through the centerline: there is a $2$-Lipschitz function
$s$ such that for every $c$ the segment from $(0, c - s(c)/2)$ to $(1, c + s(c)/2)$ is a ruling,
and $s(c + a) = -s(c)$. The Lipschitz bound says that both endpoint functions are monotone.

The slopes are first defined on $C = \{c \mid (1/2, c) \in U\}$, where the ruling is unique, then
extended to $\mathbb{R}$ by the average of the largest and the smallest $2$-Lipschitz extensions,
which keeps the anti-periodicity. Limits of rulings are rulings, and across a gap of the closure
of $C$ the map is affine on the quadrilateral between the two end rulings.

This is the foliation step of R. E. Schwartz, *The optimal paper Moebius band*,
Ann. of Math. 201 (2025), Section 2.

## Main results

* `exists_lipschitz_ruling_family`: the foliation by rulings.
-/

@[expose] public section

namespace MathlibExt.Geometry.OptimalMoebius

open Set Filter Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Coordinates in the plane -/

private theorem eq_vec2 (p : ℝ²) : p = !₂[p 0, p 1] := by
  ext i; fin_cases i <;> simp

private theorem lineMap_coord (p q : ℝ²) (t : ℝ) (i : Fin 2) :
    AffineMap.lineMap p q t i = (1 - t) * p i + t * q i := by
  simp [AffineMap.lineMap_apply_module]

private theorem lineMap_vec2 (y₀ y₁ t : ℝ) :
    AffineMap.lineMap (!₂[0, y₀] : ℝ²) !₂[1, y₁] t = !₂[t, (1 - t) * y₀ + t * y₁] := by
  ext i; fin_cases i <;> simp [lineMap_coord]

private theorem glide_vec2 (a x y : ℝ) : glide a !₂[x, y] = !₂[1 - x, y + a] := by
  simp [glide]

/-- A point lies on the segment from $(0, y_0)$ to $(1, y_1)$ iff its first coordinate is in
$[0, 1]$ and its second coordinate is the matching convex combination. -/
private theorem mem_segment_vec2_iff (p : ℝ²) (y₀ y₁ : ℝ) :
    p ∈ segment ℝ !₂[0, y₀] !₂[1, y₁] ↔ p 0 ∈ Icc 0 1 ∧ p 1 = (1 - p 0) * y₀ + p 0 * y₁ := by
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp [lineMap_vec2, ht]
  · rintro ⟨h0, h1⟩
    refine ⟨p 0, h0, ?_⟩
    rw [lineMap_vec2, ← h1, ← eq_vec2]

private theorem mid_mem_segment (c s : ℝ) :
    (!₂[1 / 2, c] : ℝ²) ∈ segment ℝ !₂[0, c - s / 2] !₂[1, c + s / 2] := by
  rw [mem_segment_vec2_iff]
  refine ⟨by norm_num, ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem eq_mid_of_mem_segment {c y₀ y₁ : ℝ}
    (h : (!₂[1 / 2, c] : ℝ²) ∈ segment ℝ !₂[0, y₀] !₂[1, y₁]) : c = (y₀ + y₁) / 2 := by
  rw [mem_segment_vec2_iff] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  linarith [h.2]

/-- Two segments across the strip whose midpoints are ordered and whose endpoints are not
ordered the same way cross. -/
private theorem exists_cross {y₀ y₁ z₀ z₁ : ℝ} (hs : y₀ + y₁ < z₀ + z₁) (h : z₀ < y₀ ∨ z₁ < y₁) :
    ∃ t ∈ Icc (0 : ℝ) 1, (1 - t) * y₀ + t * y₁ = (1 - t) * z₀ + t * z₁ := by
  rcases h with h | h
  · have hpos : 0 < (y₀ - z₀) + (z₁ - y₁) := by linarith
    refine ⟨(y₀ - z₀) / ((y₀ - z₀) + (z₁ - y₁)), ⟨div_nonneg (by linarith) hpos.le, ?_⟩, ?_⟩
    · rw [div_le_one hpos]; linarith
    · field_simp; ring
  · have hpos : 0 < (z₀ - y₀) + (y₁ - z₁) := by linarith
    refine ⟨(z₀ - y₀) / ((z₀ - y₀) + (y₁ - z₁)), ⟨div_nonneg (by linarith) hpos.le, ?_⟩, ?_⟩
    · rw [div_le_one hpos]; linarith
    · field_simp; ring

/-! ### Rulings -/

variable {f : ℝ² → ℝ³}

private theorem lineMap_mem_strip (y₀ y₁ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (!₂[0, y₀] : ℝ²) !₂[1, y₁] t ∈ strip := by
  simpa [strip, lineMap_vec2] using ht

private theorem vec2_mem_strip {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    (!₂[x, y] : ℝ²) ∈ strip := by
  simpa [strip] using hx

/-- The glide reflection maps the ruling $(y_0, y_1)$ to the ruling $(y_1 + a, y_0 + a)$. -/
theorem IsRuling.reflect {a : ℝ} (hfg : ∀ p ∈ strip, f (glide a p) = f p) {y₀ y₁ : ℝ}
    (h : IsRuling f y₀ y₁) : IsRuling f (y₁ + a) (y₀ + a) := by
  intro t ht
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hg : AffineMap.lineMap (!₂[0, y₁ + a] : ℝ²) !₂[1, y₀ + a] t =
      glide a (AffineMap.lineMap (!₂[0, y₀] : ℝ²) !₂[1, y₁] (1 - t)) := by
    rw [lineMap_vec2, lineMap_vec2, glide_vec2]
    congr 2 <;> ring_nf
  have h0 : f !₂[0, y₁ + a] = f !₂[1, y₁] := by
    rw [← hfg _ (vec2_mem_strip (by norm_num) y₁), glide_vec2, sub_self]
  have h1 : f !₂[1, y₀ + a] = f !₂[0, y₀] := by
    rw [← hfg _ (vec2_mem_strip (by norm_num) y₀), glide_vec2, sub_zero]
  rw [hg, hfg _ (lineMap_mem_strip y₀ y₁ ht'), h (1 - t) ht', h0, h1,
    AffineMap.lineMap_apply_one_sub]

/-- Rulings along continuous endpoint functions form a closed set of parameters. -/
theorem isClosed_setOf_isRuling (hfc : ContinuousOn f strip) {g₀ g₁ : ℝ → ℝ}
    (h₀ : Continuous g₀) (h₁ : Continuous g₁) : IsClosed {c | IsRuling f (g₀ c) (g₁ c)} := by
  have hend : ∀ x ∈ Icc (0 : ℝ) 1, ∀ g : ℝ → ℝ, Continuous g →
      Continuous fun c => f !₂[x, g c] := fun x hx g hg =>
    hfc.comp_continuous (by fun_prop) fun c => vec2_mem_strip hx (g c)
  simp only [IsRuling, ofPred_forall]
  refine isClosed_iInter fun t => isClosed_iInter fun ht => isClosed_eq ?_ ?_
  · refine hfc.comp_continuous ?_ fun c => lineMap_mem_strip _ _ ht
    simp only [lineMap_vec2]
    fun_prop
  · simp only [AffineMap.lineMap_apply_module]
    exact ((continuous_const (y := 1 - t)).smul (hend 0 (by norm_num) g₀ h₀)).add
      ((continuous_const (y := t)).smul (hend 1 (by norm_num) g₁ h₁))

/-! ### Lipschitz envelopes -/

/-- The largest `2`-Lipschitz extension of `g` from `C`:
$x \mapsto \inf_{c \in C} (g(c) + 2|x - c|)$. -/
private noncomputable def upEnv (C : Set ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ⨅ c : C, (g c + 2 * |x - c|)

section Envelope

variable {C : Set ℝ} {g : ℝ → ℝ}

private theorem bddBelow_upEnv (hC : C.Nonempty)
    (hL : ∀ c ∈ C, ∀ c' ∈ C, |g c - g c'| ≤ 2 * |c - c'|) (x : ℝ) :
    BddBelow (range fun c : C => g c + 2 * |x - c|) := by
  obtain ⟨c₀, h₀⟩ := hC
  refine ⟨g c₀ - 2 * |x - c₀|, ?_⟩
  rintro _ ⟨c, rfl⟩
  have h1 := hL c c.2 c₀ h₀
  have h2 := abs_sub_le (c : ℝ) x c₀
  have h3 := neg_abs_le (g c - g c₀)
  rw [abs_sub_comm (c : ℝ) x] at h2
  dsimp only
  linarith

private theorem upEnv_eq (hL : ∀ c ∈ C, ∀ c' ∈ C, |g c - g c'| ≤ 2 * |c - c'|) {c : ℝ}
    (hc : c ∈ C) :
    upEnv C g c = g c := by
  have : Nonempty C := ⟨⟨c, hc⟩⟩
  refine le_antisymm ?_ (le_ciInf fun c' => ?_)
  · refine (ciInf_le (bddBelow_upEnv ⟨c, hc⟩ hL c) ⟨c, hc⟩).trans ?_
    simp
  · have h1 := hL c hc c' c'.2
    have h2 := le_abs_self (g c - g c')
    linarith

private theorem upEnv_sub_le (hC : C.Nonempty) (hL : ∀ c ∈ C, ∀ c' ∈ C, |g c - g c'| ≤ 2 * |c - c'|)
    (x y : ℝ) : upEnv C g x - upEnv C g y ≤ 2 * |x - y| := by
  have : Nonempty C := hC.to_subtype
  have h : upEnv C g x - 2 * |x - y| ≤ upEnv C g y := by
    refine le_ciInf fun c => ?_
    have h1 := ciInf_le (bddBelow_upEnv hC hL x) c
    have h2 := abs_sub_le x y c
    simp only [upEnv] at h1 ⊢
    linarith
  linarith

private theorem abs_upEnv_sub_le (hC : C.Nonempty)
    (hL : ∀ c ∈ C, ∀ c' ∈ C, |g c - g c'| ≤ 2 * |c - c'|) (x y : ℝ) :
    |upEnv C g x - upEnv C g y| ≤ 2 * |x - y| := by
  rw [abs_sub_le_iff]
  refine ⟨upEnv_sub_le hC hL x y, ?_⟩
  rw [abs_sub_comm]
  exact upEnv_sub_le hC hL y x

private theorem upEnv_add {h : ℝ → ℝ} {a : ℝ} (hC : C.Nonempty)
    (hg : ∀ c ∈ C, ∀ c' ∈ C, |g c - g c'| ≤ 2 * |c - c'|)
    (hh : ∀ c ∈ C, ∀ c' ∈ C, |h c - h c'| ≤ 2 * |c - c'|)
    (hCa : ∀ c ∈ C, c + a ∈ C) (hCa' : ∀ c ∈ C, c - a ∈ C) (hgh : ∀ c ∈ C, g (c + a) = h c)
    (x : ℝ) : upEnv C g (x + a) = upEnv C h x := by
  have : Nonempty C := hC.to_subtype
  refine le_antisymm (le_ciInf fun c => ?_) (le_ciInf fun c => ?_)
  · have h1 := ciInf_le (bddBelow_upEnv hC hg (x + a)) ⟨c + a, hCa c c.2⟩
    simp only [upEnv, hgh c c.2] at h1 ⊢
    convert h1 using 3
    ring_nf
  · have h1 := ciInf_le (bddBelow_upEnv hC hh x) ⟨c - a, hCa' c c.2⟩
    have h2 := hgh (c - a) (hCa' c c.2)
    simp only [sub_add_cancel] at h2
    simp only [upEnv, ← h2] at h1 ⊢
    convert h1 using 3
    ring_nf

end Envelope

/-- An anti-periodic `2`-Lipschitz extension: if `g` is `2`-Lipschitz on a nonempty set `C`
invariant under translation by `±a` and `g (c + a) = -g c` on `C`, then `g` extends to a
`2`-Lipschitz function on `ℝ` with the same anti-periodicity. -/
private theorem exists_antiperiodic_extension {C : Set ℝ} {g : ℝ → ℝ} {a : ℝ} (hC : C.Nonempty)
    (hL : ∀ c ∈ C, ∀ c' ∈ C, |g c - g c'| ≤ 2 * |c - c'|)
    (hCa : ∀ c ∈ C, c + a ∈ C) (hCa' : ∀ c ∈ C, c - a ∈ C) (hga : ∀ c ∈ C, g (c + a) = -g c) :
    ∃ s : ℝ → ℝ, (∀ x y, |s x - s y| ≤ 2 * |x - y|) ∧ (∀ x, s (x + a) = -s x) ∧
      ∀ c ∈ C, s c = g c := by
  have hL' : ∀ c ∈ C, ∀ c' ∈ C, |-g c - -g c'| ≤ 2 * |c - c'| := by
    intro c hc c' hc'
    rw [← abs_neg]
    convert hL c hc c' hc' using 2
    ring
  refine ⟨fun x => (upEnv C g x - upEnv C (fun c => -g c) x) / 2, ?_, ?_, ?_⟩
  · intro x y
    have h1 := abs_upEnv_sub_le hC hL x y
    have h2 := abs_upEnv_sub_le hC hL' x y
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · intro x
    beta_reduce
    rw [upEnv_add hC hL hL' hCa hCa' hga x,
      upEnv_add hC hL' hL hCa hCa' (fun c hc => by rw [hga c hc, neg_neg]) x]
    ring
  · intro c hc
    simp only
    rw [upEnv_eq hL hc, upEnv_eq hL' hc]
    ring

/-! ### The quadrilateral between two rulings -/

/-- The open region of the open strip strictly between the segments $(0, A_0)$–$(1, A_1)$ and
$(0, B_0)$–$(1, B_1)$. -/
private def betweenRulings (A₀ A₁ B₀ B₁ : ℝ) : Set ℝ² :=
  {p | 0 < p 0 ∧ p 0 < 1 ∧ (1 - p 0) * A₀ + p 0 * A₁ < p 1 ∧ p 1 < (1 - p 0) * B₀ + p 0 * B₁}

private theorem isOpen_betweenRulings (A₀ A₁ B₀ B₁ : ℝ) : IsOpen (betweenRulings A₀ A₁ B₀ B₁) := by
  simp only [betweenRulings, ofPred_and]
  refine (isOpen_lt (by fun_prop) (by fun_prop)).inter
    ((isOpen_lt (by fun_prop) (by fun_prop)).inter
      ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))))

private theorem convex_betweenRulings (A₀ A₁ B₀ B₁ : ℝ) :
    Convex ℝ (betweenRulings A₀ A₁ B₀ B₁) := by
  intro p hp q hq μ ν hμ hν hμν
  obtain rfl : ν = 1 - μ := by linarith
  rcases hμ.eq_or_lt with h | h
  · subst h; simpa using hq
  rcases hν.eq_or_lt with h' | h'
  · obtain rfl : μ = 1 := by linarith
    simpa using hp
  obtain ⟨hp0, hp1, hp2, hp3⟩ := hp
  obtain ⟨hq0, hq1, hq2, hq3⟩ := hq
  simp only [betweenRulings, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_pos h hp0, mul_pos h' hq0]
  · nlinarith [mul_pos h (sub_pos.2 hp1), mul_pos h' (sub_pos.2 hq1)]
  · nlinarith [mul_pos h (sub_pos.2 hp2), mul_pos h' (sub_pos.2 hq2)]
  · nlinarith [mul_pos h (sub_pos.2 hp3), mul_pos h' (sub_pos.2 hq3)]

/-- A point of the closed region between two rulings lies in the closure of the open region,
provided the open region is nonempty. -/
private theorem mem_closure_betweenRulings {A₀ A₁ B₀ B₁ : ℝ} {v q : ℝ²}
    (hv : v ∈ betweenRulings A₀ A₁ B₀ B₁) (hq0 : q 0 ∈ Icc (0 : ℝ) 1)
    (hql : (1 - q 0) * A₀ + q 0 * A₁ ≤ q 1) (hqu : q 1 ≤ (1 - q 0) * B₀ + q 0 * B₁) :
    q ∈ closure (betweenRulings A₀ A₁ B₀ B₁) := by
  have hc : Continuous fun t : ℝ => AffineMap.lineMap q v t := by fun_prop
  have ht : Tendsto (fun t : ℝ => AffineMap.lineMap q v t) (𝓝[>] 0) (𝓝 q) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  obtain ⟨ht0, ht1⟩ := ht
  obtain ⟨hv0, hv1, hv2, hv3⟩ := hv
  simp only [betweenRulings, mem_ofPred_eq, lineMap_coord]
  have h1t : 0 < 1 - t := by linarith
  refine ⟨by nlinarith [hq0.1], by nlinarith [hq0.2], ?_, ?_⟩
  · nlinarith [mul_pos ht0 (sub_pos.2 hv2), mul_nonneg h1t.le (sub_nonneg.2 hql)]
  · nlinarith [mul_pos ht0 (sub_pos.2 hv3), mul_nonneg h1t.le (sub_nonneg.2 hqu)]

/-! ### Gaps of a closed set -/

/-- A point outside a closed set that has points on both sides of it lies in a gap. -/
private theorem exists_gap {K : Set ℝ} (hK : IsClosed K) {c : ℝ} (hc : c ∉ K) (hlo : ∃ x ∈ K, x ≤ c)
    (hhi : ∃ x ∈ K, c ≤ x) :
    ∃ α ∈ K, ∃ β ∈ K, α < c ∧ c < β ∧ ∀ x ∈ K, x ≤ α ∨ β ≤ x := by
  have hlo' : (K ∩ Iic c).Nonempty := hlo
  have hhi' : (K ∩ Ici c).Nonempty := hhi
  have hba : BddAbove (K ∩ Iic c) := ⟨c, fun x hx => hx.2⟩
  have hbb : BddBelow (K ∩ Ici c) := ⟨c, fun x hx => hx.2⟩
  have hα := (hK.inter isClosed_Iic).csSup_mem hlo' hba
  have hβ := (hK.inter isClosed_Ici).csInf_mem hhi' hbb
  refine ⟨_, hα.1, _, hβ.1, lt_of_le_of_ne hα.2 fun h => hc (h ▸ hα.1),
    lt_of_le_of_ne hβ.2 fun h => hc (h ▸ hβ.1), fun x hx => ?_⟩
  rcases le_total x c with h | h
  · exact Or.inl (le_csSup hba ⟨hx, h⟩)
  · exact Or.inr (csInf_le hbb ⟨hx, h⟩)

/-! ### Rulings through the centerline -/

section Slopes

variable {U : Set ℝ²}

/-- A point of `U` on the centerline lies on a ruling in `U` with that midpoint. -/
private theorem exists_slope_of_mem
    (H1 : ∀ p ∈ U, 0 < p 0 → p 0 < 1 → ∃ y₀ y₁, IsRuling f y₀ y₁ ∧
      p ∈ segment ℝ !₂[0, y₀] !₂[1, y₁] ∧ segment ℝ !₂[0, y₀] !₂[1, y₁] ⊆ U)
    {c : ℝ} (hc : (!₂[1 / 2, c] : ℝ²) ∈ U) :
    ∃ σ : ℝ, IsRuling f (c - σ / 2) (c + σ / 2) ∧
      segment ℝ !₂[0, c - σ / 2] !₂[1, c + σ / 2] ⊆ U := by
  obtain ⟨y₀, y₁, hR, hm, hsub⟩ := H1 _ hc (by norm_num) (by norm_num)
  have hc' := eq_mid_of_mem_segment hm
  refine ⟨y₁ - y₀, ?_⟩
  have e0 : c - (y₁ - y₀) / 2 = y₀ := by rw [hc']; ring
  have e1 : c + (y₁ - y₀) / 2 = y₁ := by rw [hc']; ring
  rw [e0, e1]
  exact ⟨hR, hsub⟩

/-- The ruling with midpoint $(1/2, c) \in U$ is unique. -/
private theorem slope_unique
    (H2 : ∀ (y₀ y₁ z₀ z₁ : ℝ) (p : ℝ²), IsRuling f y₀ y₁ → IsRuling f z₀ z₁ →
      (y₀, y₁) ≠ (z₀, z₁) → p ∈ segment ℝ !₂[0, y₀] !₂[1, y₁] →
      p ∈ segment ℝ !₂[0, z₀] !₂[1, z₁] → p ∉ U)
    {c σ σ' : ℝ} (hc : (!₂[1 / 2, c] : ℝ²) ∈ U) (h : IsRuling f (c - σ / 2) (c + σ / 2))
    (h' : IsRuling f (c - σ' / 2) (c + σ' / 2)) : σ = σ' := by
  by_contra hne
  refine H2 _ _ _ _ _ h h' ?_ (mid_mem_segment c σ) (mid_mem_segment c σ') hc
  intro heq
  simp only [Prod.mk.injEq] at heq
  exact hne (by linarith [heq.1])

/-- Rulings with midpoints in `U` and contained in `U` have ordered endpoints. -/
private theorem endpoints_le_of_lt
    (H2 : ∀ (y₀ y₁ z₀ z₁ : ℝ) (p : ℝ²), IsRuling f y₀ y₁ → IsRuling f z₀ z₁ →
      (y₀, y₁) ≠ (z₀, z₁) → p ∈ segment ℝ !₂[0, y₀] !₂[1, y₁] →
      p ∈ segment ℝ !₂[0, z₀] !₂[1, z₁] → p ∉ U)
    {c c' σ σ' : ℝ} (hlt : c < c') (h : IsRuling f (c - σ / 2) (c + σ / 2))
    (hsub : segment ℝ !₂[0, c - σ / 2] !₂[1, c + σ / 2] ⊆ U)
    (h' : IsRuling f (c' - σ' / 2) (c' + σ' / 2)) :
    c - σ / 2 ≤ c' - σ' / 2 ∧ c + σ / 2 ≤ c' + σ' / 2 := by
  by_contra hne
  rw [not_and_or, not_le, not_le] at hne
  obtain ⟨t, ht, heq⟩ := exists_cross (y₀ := c - σ / 2) (y₁ := c + σ / 2) (z₀ := c' - σ' / 2)
    (z₁ := c' + σ' / 2) (by linarith) hne
  have hp : (!₂[t, (1 - t) * (c - σ / 2) + t * (c + σ / 2)] : ℝ²) ∈
      segment ℝ !₂[0, c - σ / 2] !₂[1, c + σ / 2] := by
    rw [mem_segment_vec2_iff]; simp [ht]
  have hp' : (!₂[t, (1 - t) * (c - σ / 2) + t * (c + σ / 2)] : ℝ²) ∈
      segment ℝ !₂[0, c' - σ' / 2] !₂[1, c' + σ' / 2] := by
    rw [mem_segment_vec2_iff]; simp [ht, heq]
  refine H2 _ _ _ _ _ h h' ?_ hp hp' (hsub hp)
  intro heq'
  simp only [Prod.mk.injEq] at heq'
  linarith [heq'.1, heq'.2]

/-- A nonempty relatively open subset of the strip meets the open strip. -/
private theorem exists_mem_of_relOpen (hUo : ∃ O : Set ℝ², IsOpen O ∧ U = O ∩ strip)
    (hUne : U.Nonempty) : ∃ q ∈ U, 0 < q 0 ∧ q 0 < 1 := by
  obtain ⟨p, hp⟩ := hUne
  obtain ⟨O, hO, rfl⟩ := hUo
  obtain ⟨hpO, hps⟩ := hp
  have hps' : p 0 ∈ Icc (0 : ℝ) 1 := hps
  set z : ℝ² := !₂[1 / 2, p 1]
  have hc : Continuous fun t : ℝ => AffineMap.lineMap p z t := by fun_prop
  have ht : Tendsto (fun t : ℝ => AffineMap.lineMap p z t) (𝓝[>] 0) (𝓝 p) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, htO, ht0, ht1⟩ :=
    ((ht.eventually (hO.mem_nhds hpO)).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  have hx : AffineMap.lineMap p z t 0 = (1 - t) * p 0 + t * (1 / 2) := by
    rw [lineMap_coord]; simp [z]
  have h0 : 0 < AffineMap.lineMap p z t 0 := by rw [hx]; nlinarith [hps'.1]
  have h1 : AffineMap.lineMap p z t 0 < 1 := by rw [hx]; nlinarith [hps'.2]
  exact ⟨_, ⟨htO, show _ ∈ Icc (0 : ℝ) 1 from ⟨h0.le, h1.le⟩⟩, h0, h1⟩

end Slopes

/-! ### The foliation -/

/-- **The bend foliation.** Let `f` be continuous and glide-invariant on the strip and let
`U ⊆ strip` satisfy:

* `H1`: through every point of `U` in the open strip passes a ruling contained in `U`;
* `H2`: two different rulings never meet in a point of `U`;
* `H3`: `f` is affine on the closure of every open convex subset of the open strip
  disjoint from `U`;
* `U` is relatively open in the strip, glide-invariant and nonempty.

Then there is a `2`-Lipschitz slope function `s` with `s (c + a) = -s c` such that, for
every `c`, the segment from $(0, c - s(c)/2)$ to $(1, c + s(c)/2)$ is a ruling. -/
theorem exists_lipschitz_ruling_family {a : ℝ} (ha : 0 < a) (hfc : ContinuousOn f strip)
    (hfg : ∀ p ∈ strip, f (glide a p) = f p) {U : Set ℝ²}
    (H1 : ∀ p ∈ U, 0 < p 0 → p 0 < 1 → ∃ y₀ y₁, IsRuling f y₀ y₁ ∧
      p ∈ segment ℝ !₂[0, y₀] !₂[1, y₁] ∧ segment ℝ !₂[0, y₀] !₂[1, y₁] ⊆ U)
    (H2 : ∀ (y₀ y₁ z₀ z₁ : ℝ) (p : ℝ²), IsRuling f y₀ y₁ → IsRuling f z₀ z₁ →
      (y₀, y₁) ≠ (z₀, z₁) → p ∈ segment ℝ !₂[0, y₀] !₂[1, y₁] →
      p ∈ segment ℝ !₂[0, z₀] !₂[1, z₁] → p ∉ U)
    (H3 : ∀ V : Set ℝ², IsOpen V → Convex ℝ V → (∀ p ∈ V, 0 < p 0 ∧ p 0 < 1) → Disjoint V U →
      ∀ p ∈ closure V, ∀ q ∈ closure V, ∀ t ∈ Icc (0 : ℝ) 1,
        f (AffineMap.lineMap p q t) = AffineMap.lineMap (f p) (f q) t)
    (hUo : ∃ O : Set ℝ², IsOpen O ∧ U = O ∩ strip) (hUg : ∀ p, glide a p ∈ U ↔ p ∈ U)
    (hUne : U.Nonempty) :
    ∃ s : ℝ → ℝ, LipschitzWith 2 s ∧ (∀ c, s (c + a) = -s c) ∧
      ∀ c, IsRuling f (c - s c / 2) (c + s c / 2) := by
  set C : Set ℝ := {c | (!₂[1 / 2, c] : ℝ²) ∈ U} with hCdef
  have hex : ∀ c ∈ C, ∃ σ : ℝ, IsRuling f (c - σ / 2) (c + σ / 2) ∧
      segment ℝ !₂[0, c - σ / 2] !₂[1, c + σ / 2] ⊆ U := fun c hc => exists_slope_of_mem H1 hc
  choose! σ hσR hσU using hex
  have hglide : ∀ c, glide a (!₂[1 / 2, c] : ℝ²) = !₂[1 / 2, c + a] := by
    intro c; rw [glide_vec2]; norm_num
  have hCa : ∀ c ∈ C, c + a ∈ C := fun c hc => by
    simp only [hCdef, mem_ofPred_eq, ← hglide]
    exact (hUg _).2 hc
  have hCa' : ∀ c ∈ C, c - a ∈ C := fun c hc => by
    have : (!₂[1 / 2, c] : ℝ²) = glide a !₂[1 / 2, c - a] := by rw [hglide, sub_add_cancel]
    simp only [hCdef, mem_ofPred_eq] at hc ⊢
    rw [this] at hc
    exact (hUg _).1 hc
  have hσa : ∀ c ∈ C, σ (c + a) = -σ c := by
    intro c hc
    have hR := (hσR c hc).reflect hfg
    have e0 : c + σ c / 2 + a = c + a - -σ c / 2 := by ring
    have e1 : c - σ c / 2 + a = c + a + -σ c / 2 := by ring
    rw [e0, e1] at hR
    exact slope_unique H2 (hCa c hc) (hσR _ (hCa c hc)) hR
  have hσL : ∀ c ∈ C, ∀ c' ∈ C, |σ c - σ c'| ≤ 2 * |c - c'| := by
    have key : ∀ c ∈ C, ∀ c' ∈ C, c < c' → |σ c - σ c'| ≤ 2 * |c - c'| := by
      intro c hc c' hc' hlt
      obtain ⟨h1, h2⟩ := endpoints_le_of_lt H2 hlt (hσR c hc) (hσU c hc) (hσR c' hc')
      rw [abs_of_neg (sub_neg.2 hlt), abs_le]
      constructor <;> linarith
    intro c hc c' hc'
    rcases lt_trichotomy c c' with h | rfl | h
    · exact key c hc c' hc' h
    · simp
    · rw [abs_sub_comm, abs_sub_comm c]
      exact key c' hc' c hc h
  -- `C` is nonempty
  obtain ⟨q, hqU, hq0, hq1⟩ := exists_mem_of_relOpen hUo hUne
  obtain ⟨y₀, y₁, -, -, hsub⟩ := H1 q hqU hq0 hq1
  have hc₀ : (y₀ + y₁) / 2 ∈ C := by
    have := mid_mem_segment ((y₀ + y₁) / 2) (y₁ - y₀)
    have e0 : (y₀ + y₁) / 2 - (y₁ - y₀) / 2 = y₀ := by ring
    have e1 : (y₀ + y₁) / 2 + (y₁ - y₀) / 2 = y₁ := by ring
    rw [e0, e1] at this
    exact hsub this
  have hCne : C.Nonempty := ⟨_, hc₀⟩
  -- the extension
  obtain ⟨s, hsL, hsa, hsC⟩ := exists_antiperiodic_extension hCne hσL hCa hCa' hσa
  have hscont : Continuous s := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun x y => ?_).continuous
    simpa [Real.dist_eq] using hsL x y
  have hmono : ∀ x y, x ≤ y → x - s x / 2 ≤ y - s y / 2 ∧ x + s x / 2 ≤ y + s y / 2 := by
    intro x y hxy
    have h := hsL x y
    rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy), abs_le] at h
    constructor <;> linarith [h.1, h.2]
  refine ⟨s, LipschitzWith.of_dist_le_mul fun x y => by simpa [Real.dist_eq] using hsL x y,
    hsa, fun c => ?_⟩
  -- rulings on the closure of `C`
  have hclosed := isClosed_setOf_isRuling hfc (g₀ := fun c => c - s c / 2)
    (g₁ := fun c => c + s c / 2) (by fun_prop) (by fun_prop)
  have hcl : closure C ⊆ {c | IsRuling f (c - s c / 2) (c + s c / 2)} := by
    refine closure_minimal (fun c hc => ?_) hclosed
    simp only [mem_ofPred_eq, hsC c hc]
    exact hσR c hc
  by_cases hc : c ∈ closure C
  · exact hcl hc
  -- `c` lies in a gap of the closure of `C`
  have hCsub : ∀ n : ℕ, (y₀ + y₁) / 2 - n * a ∈ C ∧ (y₀ + y₁) / 2 + n * a ∈ C := by
    intro n
    induction n with
    | zero => simpa using hc₀
    | succ n ih =>
      push_cast
      refine ⟨?_, ?_⟩
      · have := hCa' _ ih.1; convert this using 1; ring
      · have := hCa _ ih.2; convert this using 1; ring
  obtain ⟨n, hn⟩ := exists_nat_gt (|c - (y₀ + y₁) / 2| / a)
  have hna : |c - (y₀ + y₁) / 2| < n * a := by rwa [div_lt_iff₀ ha] at hn
  rw [abs_lt] at hna
  obtain ⟨α, hα, β, hβ, hαc, hcβ, hgap⟩ := exists_gap isClosed_closure hc
    ⟨_, subset_closure (hCsub n).1, by linarith [hna.2]⟩
    ⟨_, subset_closure (hCsub n).2, by linarith [hna.1]⟩
  set V := betweenRulings (α - s α / 2) (α + s α / 2) (β - s β / 2) (β + s β / 2) with hV
  have hdisj : Disjoint V U := by
    refine Set.disjoint_left.2 fun p hpV hpU => ?_
    obtain ⟨hp0, hp1, hp2, hp3⟩ := hpV
    obtain ⟨z₀, z₁, hR, hpseg, hsub⟩ := H1 p hpU hp0 hp1
    set cR := (z₀ + z₁) / 2
    have e0 : cR - (z₁ - z₀) / 2 = z₀ := by ring
    have e1 : cR + (z₁ - z₀) / 2 = z₁ := by ring
    have hcR : cR ∈ C := by
      have := mid_mem_segment cR (z₁ - z₀)
      rw [e0, e1] at this
      exact hsub this
    have hR' : IsRuling f (cR - (z₁ - z₀) / 2) (cR + (z₁ - z₀) / 2) := by rw [e0, e1]; exact hR
    have hsR : s cR = z₁ - z₀ := by
      rw [hsC cR hcR]; exact slope_unique H2 hcR (hσR cR hcR) hR'
    rw [mem_segment_vec2_iff] at hpseg
    obtain ⟨⟨hpx0, hpx1⟩, hpy⟩ := hpseg
    rcases hgap cR (subset_closure hcR) with h | h
    · obtain ⟨h1, h2⟩ := hmono cR α h
      rw [hsR, e0, e1] at *
      nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hpx1),
        mul_le_mul_of_nonneg_left h2 hpx0]
    · obtain ⟨h1, h2⟩ := hmono β cR h
      rw [hsR] at h1 h2
      rw [e0] at h1
      rw [e1] at h2
      nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hpx1),
        mul_le_mul_of_nonneg_left h2 hpx0]
  have hv : (!₂[1 / 2, (α + β) / 2] : ℝ²) ∈ V := by
    simp only [hV, betweenRulings, mem_ofPred_eq]
    norm_num
    constructor <;> linarith
  obtain ⟨hαc1, hαc2⟩ := hmono α c hαc.le
  obtain ⟨hcβ1, hcβ2⟩ := hmono c β hcβ.le
  have hq₀ : (!₂[0, c - s c / 2] : ℝ²) ∈ closure V :=
    mem_closure_betweenRulings hv (by simp) (by simpa using hαc1) (by simpa using hcβ1)
  have hq₁ : (!₂[1, c + s c / 2] : ℝ²) ∈ closure V :=
    mem_closure_betweenRulings hv (by simp) (by simpa using hαc2) (by simpa using hcβ2)
  exact fun t ht => H3 V (isOpen_betweenRulings _ _ _ _) (convex_betweenRulings _ _ _ _)
    (fun p hp => ⟨hp.1, hp.2.1⟩) hdisj _ hq₀ _ hq₁ t ht

end MathlibExt.Geometry.OptimalMoebius
