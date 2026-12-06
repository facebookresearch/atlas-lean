/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.ExcitableCTRNN.Field
import MathlibExt.Analysis.ODE.PicardIteration
import MathlibExt.Analysis.ODE.ConstantInputRelaxation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-!
# Positive edge passages in an excitable recurrent network

On a finite nonempty digraph with no loops, opposite edges, or transitive directed triangles,
choose `0 < δ < 1/2`, threshold `1/2`, ramp parameter `δ/8` and weights
`(wₛ,wₜ,wₚ,wₘ) = (1,0,1/2−δ/2,−1/2−δ/2)`. A kick of `7δ/8` toward the successor of an edge
lies strictly inside the open Euclidean `δ`-ball about the old vertex state, whereas the source’s
`δ` kick lies on its boundary. The old active cell crosses both ramp boundaries in finite time;
all cells except the old cell and its successor remain off.
This gives a forward trajectory to the successor, not a converse or an infimal threshold.

Source: Ashwin and Postlethwaite, *Excitable networks for finite state computation with continuous
time recurrent neural networks* (2021), Theorem 1, Appendices A and B, equations (25)–(34),
<https://doi.org/10.1007/s00422-021-00895-5>.
-/

@[expose] public section

open Real Set Filter Topology
open MathlibExt.Biology.Dynamics.FeedForwardLoop (relaxation hasDerivAt_relaxation)
open MathlibExt.Biology.Biophysics.CompartmentKinetics (amount tendsto_amount)

namespace Domains.Biology.Neuroscience.ExcitableCTRNN

variable {V : Type*} {G : Digraph V} {δ : ℝ} {k l : V}

/-- Along an edge in a digraph without loops, opposite edges or transitive triangles, the incoming
weight pair of a third cell has one of the six types DD, TD, LD, TL, DT and DL. Here the weights
are the explicit family `(1,0,p,m)`; its model range is `0 < δ < 1/2`. TL includes a directed
three-cycle. -/
theorem spectator_types (hG : Admissible G) (e : G.Adj k l) {j : V} (hk : j ≠ k) (hl : j ≠ l) :
    let a := weight G δ j k
    let b := weight G δ j l
    let p := 1 / 2 - δ / 2
    let m := -1 / 2 - δ / 2
    (a = 0 ∧ b = 0) ∨ (a = m ∧ b = 0) ∨ (a = p ∧ b = 0) ∨
      (a = m ∧ b = p) ∨ (a = 0 ∧ b = m) ∨ (a = 0 ∧ b = p) := by
  classical
  have noLL := fun (h : G.Adj k j) ↦ hG.triangle e h
  have noLT := fun (h : G.Adj k j) ↦ hG.triangle h e
  have noTT := fun (h : G.Adj j k) (h' : G.Adj j l) ↦ hG.triangle h h' e
  by_cases h₁ : G.Adj k j <;> by_cases h₂ : G.Adj j k <;>
    by_cases h₃ : G.Adj l j <;> by_cases h₄ : G.Adj j l <;>
    simp_all [weight, graphWeight, hG.opposite]

private theorem spectator_forcing (hG : Admissible G) (e : G.Adj k l) (hd : δ < 1 / 2)
    {j : V} (hk : j ≠ k) (hl : j ≠ l) {u : ℝ} (hu : u ∈ Icc 0 1) (hδ : 0 < δ) :
    weight G δ j k * u + weight G δ j l ≤ 1 / 2 - δ / 2 := by
  rcases spectator_types (δ := δ) hG e hk hl with h | h | h | h | h | h <;>
    rw [h.1, h.2] <;> nlinarith [hu.1, hu.2, mul_nonneg (by linarith : 0 ≤ 1 / 2 - δ / 2)
      (sub_nonneg.mpr hu.2), mul_nonpos_of_nonpos_of_nonneg (by linarith : -1 / 2 - δ / 2 ≤ 0) hu.1]

private theorem old_cell (δ : ℝ) : ∃ z : ℝ → ℝ, z 0 = 1 ∧
    ∀ t, HasDerivAt z (-z t + activation δ (z t) + (-1 / 2 - δ / 2)) t := by
  let f (x : ℝ) := -x + activation δ x + (-1 / 2 - δ / 2)
  have hf := ((LipschitzWith.id (α := ℝ)).neg.add (activation_lipschitz δ)).add
    (LipschitzWith.const (α := ℝ) (-1 / 2 - δ / 2))
  let u : ℕ → ℝ → ℝ := Nat.rec (fun _ ↦ 1) (fun _ v t ↦ 1 + ∫ s in (0 : ℝ)..t, f (v s))
  obtain ⟨z, hz, hder, _⟩ := MathlibExt.Analysis.ODE.PicardIterationWanted.picard_iterates_converge
    (fun _ ↦ f) 0 1 _ (hf.continuous.comp continuous_snd) (fun _ ↦ hf) u rfl (fun _ _ ↦ rfl)
  exact ⟨z, hz, hder⟩

private theorem fence {x b v w : ℝ → ℝ} {a t : ℝ} (ht : a ≤ t)
    (hx : ∀ r, HasDerivAt x (v r) r) (hb : ∀ r, HasDerivAt b (w r) r)
    (h₀ : x a ≤ b a) (h : ∀ r ∈ Ico a t, x r = b r → v r < w r) : x t ≤ b t :=
  image_le_of_deriv_right_lt_deriv_boundary
    (fun r _ ↦ (hx r).continuousAt.continuousWithinAt)
    (fun r _ ↦ (hx r).hasDerivWithinAt) h₀ hb h ⟨ht, le_rfl⟩

private theorem old_passage {z : ℝ → ℝ} (hd : 0 < δ) (hδ : δ < 1 / 2) (h₀ : z 0 = 1)
    (hz : ∀ t, HasDerivAt z (-z t + activation δ (z t) + (-1 / 2 - δ / 2)) t) :
    let H := 1 / 2 + δ / 4
    let L := 1 / 2 - δ / 4
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ z a = H ∧ z b = L ∧
      (∀ t ∈ Ico 0 a, H < z t) ∧ (∀ t ∈ Ioo a b, z t ∈ Ioo L H) ∧
      (∀ t, b < t → z t < L) := by
  let q := 1 / 2 - 3 * δ / 8
  have major {a t c : ℝ} (hat : a ≤ t) (hc : z a ≤ c) : z t ≤ amount 1 q c (t - a) := by
    let B (s : ℝ) := amount 1 q c (s - a)
    have hB (s : ℝ) : HasDerivAt B (q - B s) s := by
      simpa [B, Function.comp_def] using!
        (MathlibExt.Biology.Biophysics.CompartmentKinetics.hasDerivAt_amount 1 q c (s - a)).comp s
          ((hasDerivAt_id' s).sub_const a)
    apply fence (b := B) hat hz hB
    · simpa [B] using hc
    · intro s _ he
      have hu := (activation_mem δ (z s)).2
      dsimp [q] at *
      linarith
  have stay {a t c : ℝ} (ht : a < t) (hza : z a ≤ c) (hc : q < c) : z t < c := by
    apply (major ht.le hza).trans_lt
    rw [MathlibExt.Biology.Biophysics.CompartmentKinetics.amount_eq_of_ne_zero one_ne_zero]
    simp only [div_one, neg_one_mul]
    have he : exp (-(t - a)) < 1 := exp_lt_one_iff.mpr (by linarith)
    nlinarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr he)]
  have hlim : Tendsto (amount 1 q 1) atTop (𝓝 q) := by
    simpa [MathlibExt.Biology.Biophysics.CompartmentKinetics.steadyAmount] using
      tendsto_amount (k := 1) zero_lt_one q 1
  have hL : q < 1 / 2 - δ / 4 := by dsimp [q]; linarith
  obtain ⟨T, hT, hT'⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually_lt_const hL)).exists
  have hzT : z T < 1 / 2 - δ / 4 := by
    have h := major hT.le h₀.le
    rw [sub_zero] at h
    exact h.trans_lt hT'
  have hcont : Continuous z := continuous_iff_continuousAt.mpr fun t ↦ (hz t).continuousAt
  obtain ⟨b, hb, hzb⟩ := intermediate_value_Icc' hT.le hcont.continuousOn
    (show 1 / 2 - δ / 4 ∈ Icc (z T) (z 0) from ⟨hzT.le, by rw [h₀]; linarith⟩)
  obtain ⟨a, ha, hza⟩ := intermediate_value_Icc' hb.1 hcont.continuousOn
    (show 1 / 2 + δ / 4 ∈ Icc (z b) (z 0) from ⟨by rw [hzb]; linarith, by rw [h₀]; linarith⟩)
  have ha₀ : 0 < a := lt_of_le_of_ne ha.1 (by rintro rfl; rw [h₀] at hza; linarith)
  have hab : a < b := lt_of_le_of_ne ha.2 (by rintro rfl; linarith)
  have before {t c s : ℝ} (ht : t < s) (hs : z s = c) (hc : q < c) : c < z t := by
    by_contra! h
    linarith [stay ht h hc]
  exact ⟨a, b, ha₀, hab, hza, hzb, fun _ ht ↦ before ht.2 hza (by linarith),
    fun _ ht ↦ ⟨before ht.2 hzb hL, stay ht.1 hza.le (by linarith)⟩,
    fun _ ht ↦ stay ht hzb.le hL⟩

/-- For a prescribed edge on a finite loopless digraph without opposite edges or transitive
triangles, take `0 < δ < 1/2` and parameters (9)–(10). Appendix B's `δ` kick lies on the boundary
of Appendix A's open Euclidean ball. Raising only the successor coordinate `l` by `7δ/8`
stays inside the ball and reaches `1/2 + 3δ/8`, strictly above the upper breakpoint `1/2 + δ/4`.
The formula itself is defined for any two vertex labels. -/
noncomputable def kick (G : Digraph V) (δ : ℝ) (k l i : V) : ℝ := by
  classical
  exact column G δ k i + if i = l then 7 * δ / 8 else 0

private theorem kick_ball [Fintype V] (G : Digraph V) (hd : 0 < δ) (k l : V) :
    WithLp.toLp 2 (kick G δ k l) ∈ Metric.ball (WithLp.toLp 2 (column G δ k)) δ := by
  classical
  have h : kick G δ k l - column G δ k = Pi.single l (7 * δ / 8) := by
    ext i
    by_cases he : i = l <;> simp [kick, he]
  rw [Metric.mem_ball, dist_eq_norm, ← WithLp.toLp_sub, h, PiLp.toLp_single, PiLp.norm_single,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
  linarith

private theorem forcing_sum [Fintype V] (hkl : k ≠ l) (y : V → ℝ) {u : ℝ}
    (hk : activation δ (y k) = u) (hl : activation δ (y l) = 1)
    (ho : ∀ j, j ≠ k → j ≠ l → activation δ (y j) = 0) (i : V) :
    field G δ y i = -y i + (weight G δ i k * u + weight G δ i l) := by
  classical
  have term (j : V) : weight G δ i j * activation δ (y j) =
      (if j = k then weight G δ i k * u else 0) + (if j = l then weight G δ i l else 0) := by
    by_cases hj : j = k
    · subst j
      simp [hk, hkl]
    by_cases hj' : j = l
    · subst j
      simp [hl, hkl.symm]
    simp [hj, hj', ho j hj hj']
  simp [field_apply, term, Finset.sum_add_distrib]

/-- On a finite digraph without loops, opposite edges or transitive triangles, fix `0 < δ < 1/2`
with threshold `1/2`, ramp parameter `δ/8` and weights `(1,0,1/2−δ/2,−1/2−δ/2)`. For an edge
`k → l`, while `l` is on and all spectators are off, the old coordinate drifts at most `−3δ/4`
above the ramp and at most `−δ/4` on it. The other inequalities point inward at the respective
upper and lower faces, independent of the old cell's activation. -/
theorem passage_drift [Fintype V] (hG : Admissible G) (hd : 0 < δ) (hδ : δ < 1 / 2)
    (e : G.Adj k l) (y : V → ℝ) (hl : 1 / 2 + δ / 4 ≤ y l)
    (ho : ∀ j, j ≠ k → j ≠ l → y j ≤ 1 / 2 - δ / 4) :
    (1 / 2 + δ / 4 ≤ y k → field G δ y k ≤ -(3 * δ / 4)) ∧
    (1 / 2 - δ / 4 ≤ y k → field G δ y k ≤ -(δ / 4)) ∧
    1 - y l ≤ field G δ y l ∧
    ∀ j, j ≠ k → j ≠ l → field G δ y j ≤ 1 / 2 - δ / 2 - y j := by
  have hkl : k ≠ l := fun h ↦ hG.loop l (h ▸ e)
  have hf := forcing_sum (G := G) hkl y rfl (activation_high hd hl)
    (fun j hj hj' ↦ activation_low hd (ho j hj hj'))
  have hk := hf k
  have he := hf l
  have huu := activation_mem δ (y k)
  simp only [weight, graphWeight, hG.loop, hG.opposite e, e, hkl, hkl.symm, ↓reduceIte, add_zero,
    zero_add, sub_zero, one_mul] at hk he
  refine ⟨fun h ↦ by linarith [huu.2], fun h ↦ by linarith [huu.2], ?_, ?_⟩
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 2 - δ / 2) huu.1]
  · intro j hj hl'
    linarith [hf j, spectator_forcing hG e hδ hj hl' huu hd]

private theorem relax_tail {y f : ℝ → ℝ} {b c : ℝ}
    (hy : ∀ t, HasDerivAt y (f t - y t) t) (h : ∀ t, b ≤ t → f t = c) :
    Tendsto y atTop (𝓝 c) := by
  have hs : MathlibExt.Biology.Biophysics.CompartmentKinetics.IsSolution 1 c
      (fun s ↦ y (s + b)) := by
    intro s hs
    have hd := (hy (s + b)).comp s ((hasDerivAt_id' s).add_const b)
    simpa [Function.comp_def, h _ (by linarith : b ≤ s + b)] using! hd
  have heq : y =ᶠ[atTop] fun t ↦ amount 1 c (y b) (t - b) := by
    filter_upwards [eventually_ge_atTop b] with t ht
    have he := hs.eq_amount (t := t - b) (by linarith)
    simpa using he
  apply Tendsto.congr' heq.symm
  have hlim : Tendsto (amount 1 c (y b)) atTop (𝓝 c) := by
    simpa [MathlibExt.Biology.Biophysics.CompartmentKinetics.steadyAmount] using
      tendsto_amount (k := 1) zero_lt_one c (y b)
  apply hlim.comp
  exact tendsto_atTop.2 fun c ↦ (eventually_ge_atTop (c + b)).mono fun t ht ↦ by
    change c ≤ t - b
    linarith

/-- For a finite nonempty digraph without loops, opposite edges, or transitive triangles, choose
`0 < δ < 1/2`, threshold `1/2`, ramp parameter `δ/8` and weights `(1,0,1/2−δ/2,−1/2−δ/2)`
(self, disconnected, leading, trailing). Every edge has a forward trajectory of the input-free
field starting at the single-coordinate `7δ/8` kick inside the open Euclidean `δ`-ball about
its source column and converging to its target column. The old cell crosses the upper then lower
breakpoint in finite time; the successor stays on and every spectator stays off. This does not
assert a converse or identify the infimal perturbation threshold. -/
theorem exists_edge_passage [Fintype V] (hG : Admissible G) (hd : 0 < δ) (hδ : δ < 1 / 2)
    (e : G.Adj k l) :
    ∃ y : ℝ → V → ℝ, y 0 = kick G δ k l ∧
      WithLp.toLp 2 (y 0) ∈ Metric.ball (WithLp.toLp 2 (column G δ k)) δ ∧
      IsIntegralCurveOn y (fun _ ↦ field G δ) (Ici 0) ∧
      Tendsto (fun t ↦ WithLp.toLp 2 (y t)) atTop (𝓝 (WithLp.toLp 2 (column G δ l))) ∧
      (∀ t, 0 ≤ t → 1 / 2 + δ / 4 < y t l ∧ ∀ j, j ≠ k → j ≠ l → y t j < 1 / 2 - δ / 4) ∧
      ∃ a b : ℝ, 0 < a ∧ a < b ∧ y a k = 1 / 2 + δ / 4 ∧ y b k = 1 / 2 - δ / 4 ∧
        (∀ t ∈ Ico 0 a, 1 / 2 + δ / 4 < y t k) ∧
        (∀ t ∈ Ioo a b, y t k ∈ Ioo (1 / 2 - δ / 4) (1 / 2 + δ / 4)) ∧
        (∀ t, b < t → y t k < 1 / 2 - δ / 4) := by
  classical
  have hkl : k ≠ l := fun h ↦ hG.loop l (h ▸ e)
  have wkk : weight G δ k k = 1 := column_self hG δ k
  have wll : weight G δ l l = 1 := column_self hG δ l
  have wkl : weight G δ k l = -1 / 2 - δ / 2 := by
    simp [weight, graphWeight, hkl, e, hG.opposite e]
  have wlk : weight G δ l k = 1 / 2 - δ / 2 := by
    simp [weight, graphWeight, hkl.symm, e, hG.opposite e]
  obtain ⟨z, hz₀, hz⟩ := old_cell δ
  let u (t : ℝ) := activation δ (z t)
  let F (i : V) (t : ℝ) := weight G δ i k * u t + weight G δ i l
  let y (t : ℝ) (i : V) := if i = k then z t else relaxation 1 (F i) (kick G δ k l i) t
  have hu : Continuous u := (activation_lipschitz δ).continuous.comp
    (continuous_iff_continuousAt.mpr fun t ↦ (hz t).continuousAt)
  have hF (i : V) : Continuous (F i) := (hu.const_mul _).add continuous_const
  have hy₀ : y 0 = kick G δ k l := by
    funext i
    by_cases he : i = k
    · subst i
      simp [y, hz₀, kick, column_self hG, hkl]
    · simp [y, he, relaxation]
  have hy (i : V) (t : ℝ) : HasDerivAt (fun s ↦ y s i) (F i t - y t i) t := by
    by_cases he : i = k
    · subst i
      simpa [y, F, wkk, wkl, u, sub_eq_neg_add, add_assoc, add_left_comm, add_comm] using hz t
    · simpa [y, he] using (hasDerivAt_relaxation (α := 1) (kick G δ k l i)
        (fun a b ↦ (hF i).intervalIntegrable a b) ((hF i).continuousAt (x := t)))
  have region (t : ℝ) (ht : 0 ≤ t) : 1 / 2 + δ / 4 < y t l ∧
      ∀ j, j ≠ k → j ≠ l → y t j < 1 / 2 - δ / 4 := by
    constructor
    · have hb : -y t l ≤ -(1 / 2 + 3 * δ / 8) := by
        apply fence (x := fun s ↦ -y s l) (b := fun _ ↦ -(1 / 2 + 3 * δ / 8)) ht
          (fun s ↦ (hy l s).neg) (fun _ ↦ hasDerivAt_const ..)
        · rw [hy₀]
          simp only [kick, column, wlk, ite_true]
          linarith
        · intro r _ hr
          have h := mul_nonneg (by linarith : 0 ≤ 1 / 2 - δ / 2) (activation_mem δ (z r)).1
          dsimp [F, u]
          rw [wlk, wll]
          linarith
      linarith
    · intro j hj hl
      have hb : y t j ≤ 1 / 2 - 3 * δ / 8 := by
        apply fence (x := fun s ↦ y s j) (b := fun _ ↦ 1 / 2 - 3 * δ / 8) ht
          (hy j) (fun _ ↦ hasDerivAt_const ..)
        · rw [hy₀]
          simpa [kick, hl] using (show column G δ k j ≤ 1 / 2 - 3 * δ / 8 by
            linarith [column_off_le hG hδ hj])
        · intro r _ hr
          have h : F j r ≤ 1 / 2 - δ / 2 := spectator_forcing hG e hδ hj hl (activation_mem _ _) hd
          linarith
      linarith
  obtain ⟨a, b, ha, hab, hza, hzb, hbefore, hramp, hafter⟩ := old_passage hd hδ hz₀ hz
  refine ⟨y, hy₀, hy₀ ▸ kick_ball G hd k l, ?_, ?_, region, ?_⟩
  · intro t ht
    apply hasDerivWithinAt_pi.mpr
    intro i
    have hr := region t ht
    have hf := forcing_sum (G := G) hkl (y t) (u := u t) (by simp [y, u])
      (activation_high hd hr.1.le) (fun j hj hl ↦ activation_low hd (hr.2 j hj hl).le) i
    exact ((hy i t).congr_deriv (by dsimp [F]; linarith)).hasDerivWithinAt
  · apply (PiLp.continuous_toLp 2 (fun _ : V ↦ ℝ)).continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro i
    apply relax_tail (b := b) (hy i)
    intro r hr
    have hzlow : z r ≤ 1 / 2 - δ / 4 :=
      hr.eq_or_lt.elim (fun h ↦ h ▸ hzb.le) (fun h ↦ (hafter r h).le)
    simp [F, u, activation_low hd hzlow, column]
  · refine ⟨a, b, ?_⟩
    simpa only [y, ↓reduceIte] using And.intro ha ⟨hab, hza, hzb, hbefore, hramp, hafter⟩

end Domains.Biology.Neuroscience.ExcitableCTRNN
