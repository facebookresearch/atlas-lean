/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import Mathlib.Data.Set.Function
import Mathlib.MeasureTheory.Measure.Real
import MathlibExt.Combinatorics.ContinuousTuranAvoidance

/-!
# Monotonicity and symmetries of continuous Turán numbers

Enlarging the ambient cube preserves each open set that avoids the pattern as a competitor.
In the plane, a quarter-turn or a reflection across either coordinate axis preserves the
continuous Turán number of any pattern for any real side length $n$.
Unlike the source, the definition here also allows $n \le 0$;
the same square-preserving maps work without assuming the square has positive area.
For the graph of a strictly increasing function on `[0,a]` with `a > 0` and bounded secant slopes,
a comparison with a diagonal segment gives a linear upper bound, and an open strip of width `a`
gives a linear lower bound.

## References

* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, pp. 1–37.
  Lemmas 2.1 and 2.3 (pp. 4–5), Lemma 5.2 (p. 24), Theorem 4.2 (pp. 15–16), and
  Theorem 4.3 (p. 16). <https://math.colgate.edu/~integers/y1/y1.pdf>
-/

namespace MetaMathlibExt

open Set MeasureTheory in
/-- **Higher-dimensional continuous Turán numbers are monotone in the side length.** For every
set $P \subseteq \mathbb{R}^d$ and all real numbers $m \le n$,
$\mathrm{opx}(m, P, d) \le \mathrm{opx}(n, P, d)$.

The source defines $\mathrm{opx}(n, P, d)$ only for positive side lengths $n$; under the definition
used here, the inequality also holds when either side length is nonpositive.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Lemma 5.2
(`integers-2024-A1-lem-5-2`). -/
public theorem opxD_mono_left {d : ℕ} (P : Set (Fin d → ℝ)) {m n : ℝ} (hmn : m ≤ n) :
    opxD d m P ≤ opxD d n P := by
  have hboxes : Icc (0 : Fin d → ℝ) (fun _ => m) ⊆ Icc 0 (fun _ => n) :=
    Icc_subset_Icc_right (fun _ => hmn)
  apply Real.sSup_le _ (opxD_nonneg d n P)
  rintro _ ⟨S, ⟨hS, hSm, hfree⟩, rfl⟩
  refine le_csSup ?_ ⟨S, ⟨hS, hSm.trans hboxes, hfree⟩, rfl⟩
  refine ⟨volume.real (Icc (0 : Fin d → ℝ) (fun _ => n)), ?_⟩
  rintro _ ⟨T, ⟨_, hTn, _⟩, rfl⟩
  exact measureReal_mono hTn isCompact_Icc.measure_ne_top

open Set MeasureTheory

-- Transport admissible open sets in both directions without changing their volumes.
private theorem opx_image_eq_of_involutions (n : ℝ) (P : Set (ℝ × ℝ))
    {f g : ℝ × ℝ → ℝ × ℝ} (hf : Function.Involutive f) (hg : Function.Involutive g)
    (hcont : Continuous g) (hvol : MeasurePreserving g volume volume)
    (hsq : MapsTo g (Icc 0 n ×ˢ Icc 0 n) (Icc 0 n ×ˢ Icc 0 n))
    (hcontains : ∀ {S Q}, PointSetContainsPattern S Q →
      PointSetContainsPattern (g '' S) (f '' Q)) :
    opx n (f '' P) = opx n P := by
  have step (Q : Set (ℝ × ℝ)) : opx n Q ≤ opx n (f '' Q) := by
    refine (opx_le_iff (opx_nonneg n _)).2 fun S ho hS hfree => ?_
    have hopen : IsOpen (g '' S) := by
      rw [hg.image_eq_preimage_symm]
      exact ho.preimage hcont
    have havoid : ¬ PointSetContainsPattern (g '' S) (f '' Q) := by
      intro h
      apply hfree
      simpa only [hg.leftInverse.image_image, hf.leftInverse.image_image] using hcontains h
    have hArea : volume.real (g '' S) = volume.real S := by
      rw [hg.image_eq_preimage_symm, hvol.measureReal_preimage ho.measurableSet.nullMeasurableSet]
    rw [← hArea]
    exact (opx_le_iff (opx_nonneg n (f '' Q))).1 le_rfl hopen
      (image_subset_iff.mpr fun p hp => hsq (hS hp)) havoid
  exact le_antisymm (by simpa only [hf.leftInverse.image_image] using step (f '' P)) (step P)

private theorem opx_image_neg_fst (n : ℝ) (P : Set (ℝ × ℝ)) :
    opx n ((fun p : ℝ × ℝ => (-p.1, p.2)) '' P) = opx n P := by
  apply opx_image_eq_of_involutions n P (g := fun p => (n - p.1, p.2))
  · intro p
    simp
  · intro p
    simp
  · exact (continuous_const.sub continuous_fst).prodMk continuous_snd
  · rw [Measure.volume_eq_prod]
    have hneg : MeasurePreserving (fun x : ℝ => -x) volume volume := by
      refine ⟨measurable_neg, ?_⟩
      simpa using Real.map_volume_mul_left (a := -1) (by norm_num)
    have h : MeasurePreserving (fun x : ℝ => n - x) volume volume := by
      simpa only [Function.comp_def, sub_eq_add_neg] using
        (measurePreserving_add_left (volume : Measure ℝ) n).comp hneg
    exact h.prod (MeasurePreserving.id (volume : Measure ℝ))
  · intro p hp
    exact ⟨⟨sub_nonneg.mpr hp.1.2, sub_le_self _ hp.1.1⟩, hp.2⟩
  · intro S Q h
    obtain ⟨f, g, hf, hg, hmem⟩ := pointSetContainsPattern_iff_monotoneOn.mp h
    refine pointSetContainsPattern_iff_monotoneOn.mpr ⟨fun x => n - f (-x), g, ?_, ?_, ?_⟩
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ hle
      have hqp := hf (mem_image_of_mem Prod.fst hq) (mem_image_of_mem Prod.fst hp)
        (by simpa only [neg_le_neg_iff] using hle)
      change n - f (-(-p.1)) - (-p.1) ≤ n - f (-(-q.1)) - (-q.1)
      simp only [neg_neg]
      linarith
    · simpa only [image_image] using hg
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hmem hp, by simp [Prod.map]⟩

private theorem opx_image_swap (n : ℝ) (P : Set (ℝ × ℝ)) :
    opx n (Prod.swap '' P) = opx n P := by
  apply opx_image_eq_of_involutions n P (g := Prod.swap)
  · exact Prod.swap_swap
  · exact Prod.swap_swap
  · exact continuous_swap
  · rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  · intro p hp
    exact ⟨hp.2, hp.1⟩
  · intro S Q h
    obtain ⟨f, g, hf, hg, hmem⟩ := pointSetContainsPattern_iff_monotoneOn.mp h
    refine pointSetContainsPattern_iff_monotoneOn.mpr ⟨g, f, ?_, ?_, ?_⟩
    · simpa only [image_image, Prod.swap] using hg
    · simpa only [image_image, Prod.swap] using hf
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hmem hp, rfl⟩

/-- **Rotation and reflection invariance of the continuous Turán number.** For every real
number $n$ and every set $P \subseteq \mathbb{R}^2$, the value $\operatorname{opx}(n, P)$ does
not change when $P$ is replaced by its image under the rotation by $90^\circ$,
$(x, y) \mapsto (-y, x)$, under the reflection $(x, y) \mapsto (-x, y)$, or under the
reflection $(x, y) \mapsto (x, -y)$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Lemma 2.1
(`integers-2024-A1-lem-2-1`). -/
public theorem opx_rotate_reflect (n : ℝ) (P : Set (ℝ × ℝ)) :
    opx n ((fun p : ℝ × ℝ => (-p.2, p.1)) '' P) = opx n P ∧
      opx n ((fun p : ℝ × ℝ => (-p.1, p.2)) '' P) = opx n P ∧
      opx n ((fun p : ℝ × ℝ => (p.1, -p.2)) '' P) = opx n P := by
  have hrot := (opx_image_neg_fst n (Prod.swap '' P)).trans (opx_image_swap n P)
  refine ⟨by simpa only [image_image, Prod.swap] using hrot, opx_image_neg_fst n P, ?_⟩
  have hvert := (opx_image_swap n _).trans hrot
  simpa only [image_image, Prod.swap] using hvert

/-- **Continuous Turán number of the graph of an increasing function.** Let $a > 0$ and $b$ be real
numbers and let $f : \mathbb{R} \to \mathbb{R}$ be strictly increasing on $[0, a]$ with
$(f(t) - f(s)) / (t - s) \le b$ for all $s < t$ in $[0, a]$. Then the graph
$P = \{(t, f(t)) : t \in [0, a]\}$ satisfies $\operatorname{opx}(n, P) = \Theta(n)$ as the real
number $n$ tends to infinity.

The hypothesis $a > 0$ is needed: for $a = 0$ the set $P$ is a single point and
$\operatorname{opx}(n, P) = 0$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Theorem 4.3
(`integers-2024-A1-thm-4-3`). -/
public theorem opx_increasing_graph_isTheta {a b : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Icc 0 a))
    (hb : ∀ s ∈ Set.Icc 0 a, ∀ t ∈ Set.Icc 0 a, s < t → (f t - f s) / (t - s) ≤ b) :
    (fun n : ℝ => opx n ((fun t => (t, f t)) '' Set.Icc 0 a)) =Θ[Filter.atTop]
      (fun n : ℝ => n) := by
  let P := (fun t => (t, f t)) '' Icc 0 a
  have h0 : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, ha.le⟩
  have ha' : a ∈ Icc 0 a := ⟨ha.le, le_rfl⟩
  have hb_pos : 0 < b :=
    (div_pos (sub_pos.mpr (hf h0 ha' ha)) (sub_pos.mpr ha)).trans_le (hb 0 h0 a ha' ha)
  let g := Function.invFunOn f (Icc 0 a)
  have hg : LeftInvOn g f (Icc 0 a) := hf.injOn.leftInvOn_invFunOn
  have hcontains : PointSetContainsPattern (segment ℝ (0, 0) (a, b * a)) P := by
    refine pointSetContainsPattern_iff_monotoneOn.mpr ⟨id, fun y => b * g y, ?_, ?_, ?_⟩
    · intro x _ y _ _
      simp
    · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ hst
      change f s ≤ f t at hst
      change b * g (f s) - f s ≤ b * g (f t) - f t
      rw [hg hs, hg ht]
      rcases ((hf.le_iff_le hs ht).mp hst).lt_or_eq with hlt | rfl
      · linarith [(div_le_iff₀ (sub_pos.mpr hlt)).mp (hb s hs t ht hlt)]
      · rfl
    · rintro _ ⟨t, ht, rfl⟩
      change (t, b * g (f t)) ∈ _
      rw [hg ht, segment_eq_image ℝ]
      refine ⟨t / a, ⟨div_nonneg ht.1 ha.le, (div_le_one ha).mpr ht.2⟩, ?_⟩
      simp [Prod.smul_mk, smul_eq_mul, mul_left_comm (t / a) b, div_mul_cancel₀ t ha.ne']
  have hlower (n : ℝ) (han : a ≤ n) : a * n ≤ opx n P := by
    let S := Ioo (0 : ℝ) a ×ˢ Ioo (0 : ℝ) n
    have hfree : ¬ PointSetContainsPattern S P :=
      not_pointSetContainsPattern_of_fst_gap (p := (0, f 0)) (q := (a, f a))
        (mem_image_of_mem _ h0) (mem_image_of_mem _ ha') ha le_rfl (fun _ hp => hp.1)
    have harea : volume.real S = a * n := by
      rw [measureReal_def, Measure.volume_eq_prod]
      simp [S, Measure.prod_prod, Real.volume_Ioo,
        ← ENNReal.ofReal_mul ha.le, ENNReal.toReal_ofReal (mul_nonneg ha.le (ha.le.trans han))]
    rw [← harea]
    exact volume_real_le_opx_of_avoids (isOpen_Ioo.prod isOpen_Ioo)
      (prod_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right han)) Ioo_subset_Icc_self) hfree
  refine ⟨Asymptotics.IsBigO.of_bound (a + b * a) ?_, Asymptotics.IsBigO.of_bound a⁻¹ ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop a, Filter.eventually_ge_atTop (b * a)] with n han hbn
    rw [Real.norm_of_nonneg (opx_nonneg n P), Real.norm_of_nonneg (ha.le.trans han)]
    calc
      opx n P ≤ opx n (segment ℝ (0, 0) (a, b * a)) := opx_mono_of_containsPattern n hcontains
      _ = (a + b * a) * n - a * (b * a) :=
        opx_diagonal_segment ha (mul_pos hb_pos ha) han hbn
      _ ≤ (a + b * a) * n := sub_le_self _ (mul_nonneg ha.le (mul_nonneg hb_pos.le ha.le))
  · filter_upwards [Filter.eventually_ge_atTop a] with n han
    rw [Real.norm_of_nonneg (ha.le.trans han), Real.norm_of_nonneg (opx_nonneg n P),
      ← div_eq_inv_mul, le_div_iff₀ ha, mul_comm n a]
    exact hlower n han

end MetaMathlibExt
