/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real

/-!
# Projection bounds for continuous Turán numbers

For a pattern in $\mathbb{R}^{d+1}$ and $n>0$, taking the product of an open set avoiding its
projection onto the first $d$ coordinates with $(0,n)$ gives an open set avoiding the original
pattern. Its volume is $n$ times the volume of the base. The bound also holds for $n \le 0$ by
nonnegativity, beyond the positive side lengths in the source.

If the pattern has a constant last coordinate, each slice of an open avoiding set avoids the
projected pattern. Integrating the slice bound gives the reverse inequality.

## References

* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, pp. 1–37,
  Lemma 5.5, Proposition 5.6 and the definition of $\Pr(P)$, p. 25.
  <https://math.colgate.edu/~integers/y1/y1.pdf>
* The supremum comparison uses `volumeReal_le_opxD` from
  `MathlibExt.Combinatorics.ContinuousTuran`, the former private helper
  `opxD_add_lt.volume_le_opxD` used by the increment bound.
-/

namespace MetaMathlibExt

open Set MeasureTheory in
/-- **Projection bound for the d-dimensional continuous Turán number.** Let $d$ be a natural
number, $n$ a real number and $P \subseteq \mathbb{R}^{d+1}$, and let $\Pr(P)$ be the subset of
$\mathbb{R}^d$ obtained by dropping the last coordinate of every point of $P$. Writing
$\mathrm{opx}(n, Q, k)$ for the $k$-dimensional continuous Turán number, we have
$n \cdot \mathrm{opx}(n, \Pr(P), d) \le \mathrm{opx}(n, P, d + 1)$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Lemma 5.5
(`integers-2024-A1-lem-5-5`); `Pr(P)` as defined before it. -/
public theorem mul_opxD_init_le {d : ℕ} (n : ℝ) (P : Set (Fin (d + 1) → ℝ)) :
    n * opxD d n (Fin.init '' P) ≤ opxD (d + 1) n P := by
  obtain hn | hn := le_or_gt n 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hn (opxD_nonneg ..)).trans (opxD_nonneg ..)
  rw [mul_comm, ← le_div_iff₀ hn]
  apply Real.sSup_le _ (div_nonneg (opxD_nonneg ..) hn.le)
  rintro _ ⟨S, ⟨hS, hSn, hfree⟩, rfl⟩
  let T : Set (Fin (d + 1) → ℝ) := {x | x (Fin.last d) ∈ Ioo 0 n ∧ Fin.init x ∈ S}
  have hinit : Continuous (Fin.init : (Fin (d + 1) → ℝ) → Fin d → ℝ) :=
    continuous_pi fun i => continuous_apply i.castSucc
  have hT : IsOpen T := (isOpen_Ioo.preimage (continuous_apply _)).inter (hS.preimage hinit)
  have hTn : T ⊆ Icc 0 (fun _ => n) := by
    intro x hx
    exact ⟨Fin.lastCases (motive := fun i => 0 ≤ x i) hx.1.1.le (fun i => (hSn hx.2).1 i),
      Fin.lastCases (motive := fun i => x i ≤ n) hx.1.2.le (fun i => (hSn hx.2).2 i)⟩
  have hfreeT : ¬ ContainsPatternD T P := by
    rintro ⟨f, hf, hmem⟩
    apply hfree
    refine ⟨fun i => f i.castSucc, ?_, ?_⟩
    · rintro i _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hqp
      exact hf i.castSucc p hp q hq hqp
    · rintro _ ⟨p, hp, rfl⟩
      exact (hmem p hp).2
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)
  have hpre : e ⁻¹' (Ioo 0 n ×ˢ S) = T := by
    ext x
    change (x (Fin.last d) ∈ Ioo 0 n ∧ (fun i => x ((Fin.last d).succAbove i)) ∈ S) ↔
      x (Fin.last d) ∈ Ioo 0 n ∧ Fin.init x ∈ S
    rw [Fin.succAbove_last]
    rfl
  have hvol : volume.real T = n * volume.real S := by
    rw [← hpre, measureReal_def,
      (volume_preserving_piFinSuccAbove _ (Fin.last d)).measure_preimage
        (measurableSet_Ioo.prod hS.measurableSet).nullMeasurableSet]
    simp only [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Ioo,
      sub_zero, ENNReal.toReal_ofReal hn.le, measureReal_def]
  apply (le_div_iff₀ hn).mpr
  change volume.real S * n ≤ opxD (d + 1) n P
  rw [mul_comm, ← hvol]
  exact volumeReal_le_opxD hT hTn hfreeT

open Set MeasureTheory in
-- In positive dimension the cube is empty; in dimension zero every nonempty set contains P.
private theorem opxD_eq_zero_of_neg_side {d : ℕ} {n : ℝ} (hn : n < 0)
    (P : Set (Fin d → ℝ)) : opxD d n P = 0 := by
  refine le_antisymm ((opxD_le_iff le_rfl).2 ?_) (opxD_nonneg ..)
  intro S _ hSn hfree
  have hEmpty : S = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    cases d with
    | zero =>
      apply hfree
      refine ⟨fun _ _ => 0, fun i => Fin.elim0 i, ?_⟩
      intro p hp
      simpa only [Subsingleton.elim (fun _ : Fin 0 => (0 : ℝ)) x] using hx
    | succ d =>
      exact hn.not_ge (((hSn hx).1 (Fin.last d)).trans ((hSn hx).2 (Fin.last d)))
  simp [hEmpty, measureReal_def]

open Set MeasureTheory in
/-- **Patterns with a constant last coordinate.** Let $P \subseteq \mathbb{R}^{d+1}$ be a set
whose points all have the same last coordinate, and let $\mathrm{Pr}(P) \subseteq \mathbb{R}^d$ be
the set obtained by deleting the last coordinate of each point of $P$. Then for every real number
$n$, $\mathrm{opx}(n, P, d + 1) = n \cdot \mathrm{opx}(n, \mathrm{Pr}(P), d)$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Proposition 5.6
(`integers-2024-A1-prop-5-6`). -/
public theorem opxD_eq_mul_opxD_init {d : ℕ} (n : ℝ) {P : Set (Fin (d + 1) → ℝ)}
    (hP : ∃ z, ∀ p ∈ P, p (Fin.last d) = z) :
    opxD (d + 1) n P = n * opxD d n (Fin.init '' P) := by
  obtain hn | hn := lt_or_ge n 0
  · rw [opxD_eq_zero_of_neg_side hn P, opxD_eq_zero_of_neg_side hn (Fin.init '' P), mul_zero]
  obtain ⟨z, hz⟩ := hP
  apply le_antisymm ?_ (mul_opxD_init_le n P)
  let a := opxD d n (Fin.init '' P)
  have ha : 0 ≤ a := opxD_nonneg ..
  apply (opxD_le_iff (mul_nonneg hn ha)).2
  intro S hS hSn hfree
  let atHeight (t : ℝ) (x : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.snoc x t
  let U (t : ℝ) := atHeight t ⁻¹' S
  have hUn (t : ℝ) : U t ⊆ Icc 0 (fun _ => n) := by
    intro x hx
    refine ⟨fun i => ?_, fun i => ?_⟩
    · simpa only [atHeight, Pi.zero_apply, Fin.snoc_castSucc] using (hSn hx).1 i.castSucc
    · simpa only [atHeight, Fin.snoc_castSucc] using (hSn hx).2 i.castSucc
  have hUopen (t : ℝ) : IsOpen (U t) := by
    have hcont : Continuous (atHeight t) := by
      refine continuous_pi fun i => Fin.lastCases
        (motive := fun j => Continuous (fun x => atHeight t x j)) ?_ ?_ i
      · simpa only [atHeight, Fin.snoc_last] using
          (continuous_const : Continuous (fun _ : Fin d → ℝ => t))
      · intro j
        simpa only [atHeight, Fin.snoc_castSucc] using
          (continuous_apply j : Continuous (fun x : Fin d → ℝ => x j))
    exact hS.preimage hcont
  -- A copy in a slice lifts by making the last coordinate map constant.
  have hUfree (t : ℝ) : ¬ ContainsPatternD (U t) (Fin.init '' P) := by
    rintro ⟨f, hf, hmem⟩
    apply hfree
    let g : Fin (d + 1) → ℝ → ℝ := Fin.snoc f (fun _ => t)
    refine ⟨g, ?_, ?_⟩
    · intro i
      refine Fin.lastCases (motive := fun j => ∀ p ∈ P, ∀ q ∈ P, q j < p j →
        p j - q j ≤ g j (p j) - g j (q j)) ?_ ?_ i
      · intro p hp q hq hlt
        rw [hz p hp, hz q hq] at hlt
        exact (lt_irrefl _ hlt).elim
      · intro j p hp q hq hlt
        simpa only [g, Fin.snoc_castSucc, Fin.init] using
          hf j _ (mem_image_of_mem Fin.init hp) _ (mem_image_of_mem Fin.init hq) hlt
    · intro p hp
      let y : Fin d → ℝ := fun j => f j (Fin.init p j)
      have heq : (fun i => g i (p i)) = atHeight t y := by
        funext i
        refine Fin.lastCases (motive := fun j => g j (p j) = atHeight t y j) ?_ ?_ i
        · simp only [g, atHeight, Fin.snoc_last]
        · intro j
          simp only [g, y, atHeight, Fin.snoc_castSucc, Fin.init]
      rw [heq]
      exact hmem _ (mem_image_of_mem Fin.init hp)
  have hsection (t : ℝ) : volume (U t) ≤ (Icc 0 n).indicator (fun _ => ENNReal.ofReal a) t := by
    by_cases ht : t ∈ Icc 0 n
    · rw [indicator_of_mem ht]
      have hfin : volume (U t) ≠ ⊤ := measure_ne_top_of_subset (hUn t) isCompact_Icc.measure_ne_top
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal (volumeReal_le_opxD (hUopen t) (hUn t) (hUfree t))
    · rw [indicator_of_notMem ht]
      have hEmpty : U t = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        apply ht
        exact ⟨by simpa only [atHeight, Pi.zero_apply, Fin.snoc_last] using (hSn hx).1 (Fin.last d),
          by simpa only [atHeight, Fin.snoc_last] using (hSn hx).2 (Fin.last d)⟩
      simp only [hEmpty, measure_empty, le_rfl]
  -- In product coordinates Fubini integrates the measures of the slices over their heights.
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)
  let T := e.symm ⁻¹' S
  have hT : MeasurableSet T := e.symm.measurable hS.measurableSet
  have hpre : e ⁻¹' T = S := by
    ext x
    change e.symm (e x) ∈ S ↔ x ∈ S
    rw [e.symm_apply_apply]
  have hslice (t : ℝ) : Prod.mk t ⁻¹' T = U t := by
    ext x
    have hex : e (atHeight t x) = (t, x) := by
      change (atHeight t x (Fin.last d), fun i : Fin d => atHeight t x ((Fin.last d).succAbove i)) =
        (t, x)
      simp only [atHeight, Fin.succAbove_last, Fin.snoc_last, Fin.snoc_castSucc]
    change e.symm (t, x) ∈ S ↔ atHeight t x ∈ S
    rw [← hex, e.symm_apply_apply]
  have hvol : volume S ≤ ENNReal.ofReal (n * a) := by
    rw [← hpre, (volume_preserving_piFinSuccAbove _ (Fin.last d)).measure_preimage
      hT.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply hT]
    simp only [hslice]
    calc
      _ ≤ ∫⁻ t, (Icc 0 n).indicator (fun _ => ENNReal.ofReal a) t := lintegral_mono hsection
      _ = _ := by
        rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_zero,
          mul_comm (ENNReal.ofReal a), ← ENNReal.ofReal_mul hn]
  simpa only [measureReal_def, ENNReal.toReal_ofReal (mul_nonneg hn ha)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol

end MetaMathlibExt
