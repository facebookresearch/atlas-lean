/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.MeasureTheory.Measure.Real

/-!
# Monotonicity of higher-dimensional continuous Turán numbers

Enlarging the ambient cube preserves each open set that avoids the pattern as a competitor.
-/

namespace MetaMathlibExt

/-!
## Planar superadditivity

For every planar pattern and positive side lengths $m$ and $n$, two open avoiding sets in
squares of sides $m$ and $n$ can be placed in opposite corners of the square of side $m+n$ so
that their union still avoids the pattern. The proof uses mutually exclusive coordinate splits
instead of taking extrema of the pattern's rows.

## References

* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1,
  https://math.colgate.edu/~integers/y1/y1.pdf. Lemma 2.5 (pp. 5–6) and Lemma 5.2 (p. 24).
-/

section

open Set MeasureTheory
open scoped Pointwise

-- A copy crossing two separated sets induces the same strict coordinate orders on the pattern.
private theorem split_of_contains_union {P S T : Set (ℝ × ℝ)} (rising : Bool)
    (hS : ¬ PointSetContainsPattern S P) (hT : ¬ PointSetContainsPattern T P)
    (hsep : ∀ p ∈ S, ∀ q ∈ T, p.1 < q.1 ∧ (if rising then p.2 < q.2 else q.2 < p.2))
    (h : PointSetContainsPattern (S ∪ T) P) :
    ∃ L : Set (ℝ × ℝ), (P ∩ L).Nonempty ∧ (P \ L).Nonempty ∧
      ∀ p ∈ P ∩ L, ∀ q ∈ P \ L, p.1 < q.1 ∧ (if rising then p.2 < q.2 else q.2 < p.2) := by
  obtain ⟨f, g, hf, hg, hmem⟩ := h
  let L : Set (ℝ × ℝ) := {p | (f p.1, g p.2) ∈ S}
  have hleft : (P ∩ L).Nonempty := by
    by_contra hleft
    exact hT ⟨f, g, hf, hg, fun p hp => (hmem p hp).resolve_left fun h => hleft ⟨p, hp, h⟩⟩
  have hright : (P \ L).Nonempty := by
    by_contra hright
    exact hS ⟨f, g, hf, hg, fun p hp => by_contra fun h => hright ⟨p, hp, h⟩⟩
  refine ⟨L, hleft, hright, fun p hp q hq => ?_⟩
  have ⟨hx, hy⟩ := hsep _ hp.2 _ ((hmem q hq.1).resolve_left hq.2)
  have reflect_lt (k : ℝ → ℝ) {x y : ℝ} (hxy : y < x → x - y ≤ k x - k y)
      (hk : k x < k y) : x < y := by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact hlt
    · exact False.elim (lt_irrefl _ hk)
    · linarith [hxy hgt]
  refine ⟨reflect_lt f (hf p hp.1 q hq.1) hx, ?_⟩
  cases rising
  · exact reflect_lt g (hg q hq.1 p hp.1) hy
  · exact reflect_lt g (hg p hp.1 q hq.1) hy

-- Every pair across one split must lie on the same side of the other split. Hence a nontrivial
-- rising split and a nontrivial falling split cannot both exist.
private theorem not_opposite_splits {P L R : Set (ℝ × ℝ)}
    (hL : (P ∩ L).Nonempty) (hL' : (P \ L).Nonempty)
    (hR : (P ∩ R).Nonempty) (hR' : (P \ R).Nonempty)
    (hup : ∀ p ∈ P ∩ L, ∀ q ∈ P \ L, p.1 < q.1 ∧ p.2 < q.2)
    (hdown : ∀ p ∈ P ∩ R, ∀ q ∈ P \ R, p.1 < q.1 ∧ q.2 < p.2) : False := by
  classical
  have sameSide (p : ℝ × ℝ) (hp : p ∈ P ∩ L) (q : ℝ × ℝ) (hq : q ∈ P \ L) :
      p ∈ R ↔ q ∈ R := by
    have ⟨hx, hy⟩ := hup p hp q hq
    constructor
    · intro hpR
      by_contra hqR
      exact (hdown p ⟨hp.1, hpR⟩ q ⟨hq.1, hqR⟩).2.not_gt hy
    · intro hqR
      by_contra hpR
      exact (hdown q ⟨hq.1, hqR⟩ p ⟨hp.1, hpR⟩).1.not_gt hx
  obtain ⟨p, hp⟩ := hL
  obtain ⟨q, hq⟩ := hL'
  have allSame (r : ℝ × ℝ) (hr : r ∈ P) : r ∈ R ↔ p ∈ R := by
    by_cases hrL : r ∈ L
    · exact (sameSide r ⟨hr, hrL⟩ q hq).trans (sameSide p hp q hq).symm
    · exact (sameSide p hp r ⟨hr, hrL⟩).symm
  obtain ⟨r, hr⟩ := hR
  obtain ⟨s, hs⟩ := hR'
  exact hs.2 ((allSame s hs.1).2 ((allSame r hr.1).1 hr.2))

private theorem avoids_add_image {P S : Set (ℝ × ℝ)} (hS : ¬ PointSetContainsPattern S P)
    (v : ℝ × ℝ) : ¬ PointSetContainsPattern ((fun p => v + p) '' S) P := by
  rintro ⟨f, g, hf, hg, hmem⟩
  apply hS
  refine ⟨fun x => f x - v.1, fun y => g y - v.2, ?_, ?_, ?_⟩
  · simpa only [sub_sub_sub_cancel_right] using hf
  · simpa only [sub_sub_sub_cancel_right] using hg
  · intro p hp
    obtain ⟨q, hq, heq⟩ := hmem p hp
    have h := congrArg (fun z : ℝ × ℝ => z - v) heq
    have he : q = (f p.1 - v.1, g p.2 - v.2) := by
      simpa only [add_sub_cancel_left, Prod.sub_def] using h
    exact he ▸ hq

-- Position the two squares on opposite sides of the vertical cut, trying both vertical orders.
private theorem exists_avoiding_union {P S T : Set (ℝ × ℝ)} {m n : ℝ}
    (hm : 0 < m) (hn : 0 < n)
    (hS : IsOpen S) (hT : IsOpen T)
    (hSm : S ⊆ Icc 0 m ×ˢ Icc 0 m) (hTn : T ⊆ Icc 0 n ×ˢ Icc 0 n)
    (hfreeS : ¬ PointSetContainsPattern S P) (hfreeT : ¬ PointSetContainsPattern T P) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ U ⊆ Icc 0 (m + n) ×ˢ Icc 0 (m + n) ∧
      ¬ PointSetContainsPattern U P ∧ volume.real U = volume.real S + volume.real T := by
  have hs : S ⊆ Ioo 0 m ×ˢ Ioo 0 m := by
    simpa only [interior_prod_eq, interior_Icc] using interior_maximal hSm hS
  have ht : T ⊆ Ioo 0 n ×ˢ Ioo 0 n := by
    simpa only [interior_prod_eq, interior_Icc] using interior_maximal hTn hT
  let A : Bool → ℝ × ℝ := fun rise => (0, if rise then 0 else n)
  let B : Bool → ℝ × ℝ := fun rise => (m, if rise then m else 0)
  let L (rise : Bool) := (fun p => A rise + p) '' S
  let R (rise : Bool) := (fun p => B rise + p) '' T
  have hsep (rise : Bool) : ∀ p ∈ L rise, ∀ q ∈ R rise,
      p.1 < q.1 ∧ (if rise then p.2 < q.2 else q.2 < p.2) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨⟨_, hpx⟩, ⟨hpy₀, hpy⟩⟩ := hs hp
    obtain ⟨⟨hqx, _⟩, ⟨hqy₀, hqy⟩⟩ := ht hq
    constructor
    · change 0 + p.1 < m + q.1
      linarith
    · cases rise <;> simp only [A, B, Prod.snd_add, Bool.false_eq_true, ite_false, ite_true] <;>
        linarith
  have hfree : ∃ rise, ¬ PointSetContainsPattern (L rise ∪ R rise) P := by
    by_contra! hboth
    obtain ⟨D, hD, hD', hd⟩ := split_of_contains_union true (avoids_add_image hfreeS _)
      (avoids_add_image hfreeT _) (hsep true) (hboth true)
    obtain ⟨E, hE, hE', he⟩ := split_of_contains_union false (avoids_add_image hfreeS _)
      (avoids_add_image hfreeT _) (hsep false) (hboth false)
    exact not_opposite_splits hD hD' hE hE' hd he
  obtain ⟨rise, hrise⟩ := hfree
  have hL : IsOpen (L rise) := (Homeomorph.addLeft (A rise)).isOpenMap _ hS
  have hR : IsOpen (R rise) := (Homeomorph.addLeft (B rise)).isOpenMap _ hT
  have hbox : L rise ∪ R rise ⊆ Icc 0 (m + n) ×ˢ Icc 0 (m + n) := by
    rintro _ (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩)
    · obtain ⟨⟨hx₀, hx⟩, ⟨hy₀, hy⟩⟩ := hSm hp
      refine ⟨⟨by simpa [A] using hx₀, by simp [A]; linarith⟩, ⟨?_, ?_⟩⟩
      all_goals cases rise <;> simp [A] <;> linarith
    · obtain ⟨⟨hx₀, hx⟩, ⟨hy₀, hy⟩⟩ := hTn hq
      refine ⟨⟨by change 0 ≤ m + q.1; linarith, by change m + q.1 ≤ m + n; linarith⟩,
        ⟨?_, ?_⟩⟩
      all_goals cases rise <;> simp [B] <;> linarith
  have hdisj : Disjoint (L rise) (R rise) :=
    disjoint_left.2 fun _ hp hq => (hsep rise _ hp _ hq).1.false
  have hfin (V : Set (ℝ × ℝ)) {a : ℝ} (hV : V ⊆ Icc 0 a ×ˢ Icc 0 a) : volume V ≠ ⊤ :=
    measure_ne_top_of_subset hV (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have hvol (V : Set (ℝ × ℝ)) (v : ℝ × ℝ) (hV : IsOpen V) :
      volume ((fun p => v + p) '' V) = volume V := by
    change volume ((Homeomorph.addLeft v).toEquiv '' V) = volume V
    rw [Equiv.image_eq_preimage_symm, Measure.volume_eq_prod]
    exact (measurePreserving_add_left _ (-v)).measure_preimage hV.measurableSet.nullMeasurableSet
  refine ⟨L rise ∪ R rise, hL.union hR, hbox, hrise, ?_⟩
  have hLvol : volume (L rise) = volume S := hvol S (A rise) hS
  have hRvol : volume (R rise) = volume T := hvol T (B rise) hT
  simp only [Measure.real, measure_union hdisj hR.measurableSet, hLvol, hRvol,
    ENNReal.toReal_add (hfin S hSm) (hfin T hTn)]

/-- **Superadditivity of the continuous Turán number.** For every set $P \subseteq \mathbb{R}^2$
and all real numbers $m, n > 0$,
$\operatorname{opx}(m, P) + \operatorname{opx}(n, P) \le \operatorname{opx}(m + n, P)$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Lemma 2.5
(`integers-2024-A1-lem-2-5`). -/
public theorem opx_superadditive (P : Set (ℝ × ℝ)) {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    opx m P + opx n P ≤ opx (m + n) P := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp [opx_empty]
  let areas (a : ℝ) : Set ℝ := volume.real ''
    {S | IsOpen S ∧ S ⊆ Icc 0 a ×ˢ Icc 0 a ∧ ¬ PointSetContainsPattern S P}
  have hne (a : ℝ) : (areas a).Nonempty := by
    refine ⟨volume.real ∅, ∅, ⟨isOpen_empty, empty_subset _, ?_⟩, rfl⟩
    obtain ⟨p, hp⟩ := hP
    rintro ⟨f, g, _, _, h⟩
    exact h p hp
  have hbounded (a : ℝ) : BddAbove (areas a) := by
    refine ⟨volume.real (Icc 0 a ×ˢ Icc 0 a), ?_⟩
    rintro _ ⟨S, ⟨_, hSm, _⟩, rfl⟩
    exact measureReal_mono hSm (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  change sSup (areas m) + sSup (areas n) ≤ sSup (areas (m + n))
  rw [← csSup_add (hne m) (hbounded m) (hne n) (hbounded n)]
  apply csSup_le ((hne m).add (hne n))
  rintro _ ⟨_, ⟨S, ⟨hS, hSm, hfreeS⟩, rfl⟩, _, ⟨T, ⟨hT, hTn, hfreeT⟩, rfl⟩, rfl⟩
  obtain ⟨U, hU, hbox, hfree, hvol⟩ := exists_avoiding_union hm hn hS hT hSm hTn hfreeS hfreeT
  exact le_csSup (hbounded (m + n)) ⟨U, ⟨hU, hbox, hfree⟩, hvol⟩

end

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

end MetaMathlibExt
