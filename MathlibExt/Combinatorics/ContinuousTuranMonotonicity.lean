/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import Mathlib.MeasureTheory.Measure.Real

/-!
# Monotonicity and symmetries of continuous Turán numbers

Enlarging the ambient cube preserves each open set that avoids the pattern as a competitor.
In the plane, a quarter-turn or a reflection across either coordinate axis preserves the
continuous Turán number of any pattern for any real side length $n$.
Unlike the source, the definition here also allows $n \le 0$;
the same square-preserving maps work without assuming the square has positive area.

## References

* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1,
  https://math.colgate.edu/~integers/y1/y1.pdf. Lemma 2.1 (pp. 4–5) and Lemma 5.2 (p. 24).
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

end MetaMathlibExt
