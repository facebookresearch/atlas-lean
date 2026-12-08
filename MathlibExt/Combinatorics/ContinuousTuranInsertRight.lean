/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-!
# Adding a rightmost point to a continuous Turán pattern

Keep only points with a witness more than `c` to their right in the same row. This is an open
set when the original set is open. Each row loses at most `c` in length, and an embedding of
the old pattern in the trimmed set extends to the new point in the original set.
-/

@[expose] public section

namespace MetaMathlibExt

open Set MeasureTheory

private def trimRight (S : Set (ℝ × ℝ)) (c : ℝ) : Set (ℝ × ℝ) :=
  S ∩ ⋃ z : ℝ, {p | p.1 + c < z} ∩ (fun p : ℝ × ℝ ↦ (z, p.2)) ⁻¹' S

private theorem mem_trimRight {S : Set (ℝ × ℝ)} {c : ℝ} {p : ℝ × ℝ} :
    p ∈ trimRight S c ↔ p ∈ S ∧ ∃ z : ℝ, p.1 + c < z ∧ (z, p.2) ∈ S := by
  simp [trimRight]

private theorem isOpen_trimRight {S : Set (ℝ × ℝ)} (hS : IsOpen S) (c : ℝ) :
    IsOpen (trimRight S c) := by
  unfold trimRight
  refine hS.inter (isOpen_iUnion fun z ↦ ?_)
  exact (isOpen_lt (continuous_fst.add continuous_const) continuous_const).inter
    (hS.preimage (continuous_const.prodMk continuous_snd))

private theorem contains_insert_of_trimRight {S P : Set (ℝ × ℝ)} {x₀ y₀ c : ℝ}
    (hmem : (x₀, y₀) ∈ P) (hright : ∀ p ∈ P, p.1 ≤ x₀) (hc : 0 < c)
    (h : PointSetContainsPattern (trimRight S c) P) :
    PointSetContainsPattern S (insert (x₀ + c, y₀) P) := by
  obtain ⟨fX, fY, hX, hY, hImage⟩ := h
  obtain ⟨_, z, hz, hzS⟩ := mem_trimRight.mp (hImage (x₀, y₀) hmem)
  let g : ℝ → ℝ := fun x ↦ if x = x₀ + c then z else fX x
  have hgNew : g (x₀ + c) = z := if_pos rfl
  have hgOld (x : ℝ) (hx : x ≤ x₀) : g x = fX x := if_neg (by linarith)
  have hasHeight (p : ℝ × ℝ) (hp : p ∈ insert (x₀ + c, y₀) P) :
      ∃ q ∈ P, q.2 = p.2 := by
    rcases mem_insert_iff.mp hp with rfl | hp
    · exact ⟨(x₀, y₀), hmem, rfl⟩
    · exact ⟨p, hp, rfl⟩
  refine ⟨g, fY, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    rcases mem_insert_iff.mp hp with rfl | hp <;>
      rcases mem_insert_iff.mp hq with rfl | hq
    · exact (lt_irrefl _ hpq).elim
    · change x₀ + c - q.1 ≤ g (x₀ + c) - g q.1
      rw [hgNew, hgOld _ (hright q hq)]
      have hGap : x₀ - q.1 ≤ fX x₀ - fX q.1 := by
        rcases (hright q hq).lt_or_eq with hlt | heq
        · exact hX (x₀, y₀) hmem q hq hlt
        · simp [heq]
      change fX x₀ + c < z at hz
      linarith
    · exact (not_lt_of_ge ((hright p hp).trans (le_add_of_nonneg_right hc.le)) hpq).elim
    · rw [hgOld _ (hright p hp), hgOld _ (hright q hq)]
      exact hX p hp q hq hpq
  · intro p hp q hq hpq
    obtain ⟨p', hp', hpHeight⟩ := hasHeight p hp
    obtain ⟨q', hq', hqHeight⟩ := hasHeight q hq
    have hlt : q'.2 < p'.2 := by simpa only [hpHeight, hqHeight] using hpq
    simpa only [hpHeight, hqHeight] using hY p' hp' q' hq' hlt
  · intro p hp
    rcases mem_insert_iff.mp hp with rfl | hp
    · change (g (x₀ + c), fY y₀) ∈ S
      rw [hgNew]
      exact hzS
    · rw [hgOld _ (hright p hp)]
      exact (mem_trimRight.mp (hImage p hp)).1

private theorem volume_removed_le {S : Set (ℝ × ℝ)} (hS : IsOpen S) {n c : ℝ}
    (hSn : S ⊆ Icc 0 n ×ˢ Icc 0 n) :
    volume (S \ trimRight S c) ≤ ENNReal.ofReal c * ENNReal.ofReal n := by
  have hMeasured : MeasurableSet (S \ trimRight S c) :=
    hS.measurableSet.diff (isOpen_trimRight hS c).measurableSet
  have hSection (y : ℝ) : volume ((fun x : ℝ ↦ (x, y)) ⁻¹' (S \ trimRight S c)) ≤
      (Icc 0 n).indicator (fun _ ↦ ENNReal.ofReal c) y := by
    by_cases hy : y ∈ Icc 0 n
    · rw [indicator_of_mem hy]
      let A : Set ℝ := {x | (x, y) ∈ S}
      have hAbove : BddAbove A := ⟨n, fun _ hx ↦ (hSn hx).1.2⟩
      have hsub : (fun x : ℝ ↦ (x, y)) ⁻¹' (S \ trimRight S c) ⊆
          Icc (sSup A - c) (sSup A) := by
        intro x hx
        change (x, y) ∈ S \ trimRight S c at hx
        have hxA : x ∈ A := hx.1
        have hxUpper : ∀ z ∈ A, z ≤ x + c := by
          intro z hz
          by_contra! hgt
          exact hx.2 (mem_trimRight.mpr ⟨hx.1, z, hgt, hz⟩)
        have hsup : sSup A ≤ x + c := csSup_le ⟨x, hxA⟩ hxUpper
        exact ⟨by linarith, le_csSup hAbove hxA⟩
      calc
        _ ≤ volume (Icc (sSup A - c) (sSup A)) := measure_mono hsub
        _ = _ := by rw [Real.volume_Icc, show sSup A - (sSup A - c) = c by linarith]
    · rw [indicator_of_notMem hy]
      have hEmpty : (fun x : ℝ ↦ (x, y)) ⁻¹' (S \ trimRight S c) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        change (x, y) ∈ S \ trimRight S c at hx
        exact hy (hSn hx.1).2
      simp [hEmpty]
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hMeasured]
  calc
    _ ≤ ∫⁻ y, (Icc 0 n).indicator (fun _ ↦ ENNReal.ofReal c) y := lintegral_mono hSection
    _ = _ := by rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_zero]

/-- **Adding a point to the right of a pattern.** Let $P \subseteq \mathbb{R}^2$ and let
$(x_0, y_0) \in P$ be such that every point of $P$ has $x$-coordinate at most $x_0$. Then
$\operatorname{opx}(n, P \cup \{(x_0 + c, y_0)\}) \le \operatorname{opx}(n, P) + cn$ for all real
numbers $c > 0$ and $n > 0$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Corollary 2.10
(`integers-2024-A1-cor-2-10`). -/
public theorem opx_insert_point_le {P : Set (ℝ × ℝ)} {x₀ y₀ c n : ℝ} (hmem : (x₀, y₀) ∈ P)
    (hright : ∀ p ∈ P, p.1 ≤ x₀) (hc : 0 < c) (hn : 0 < n) :
    opx n (insert (x₀ + c, y₀) P) ≤ opx n P + c * n := by
  apply (opx_le_iff (add_nonneg (opx_nonneg n P) (mul_nonneg hc.le hn.le))).2
  intro S hS hSn hFree
  let T := trimRight S c
  have hTS : T ⊆ S := fun _ hp ↦ (mem_trimRight.mp hp).1
  have hT : IsOpen T := isOpen_trimRight hS c
  have hTFree : ¬ PointSetContainsPattern T P :=
    fun h ↦ hFree (contains_insert_of_trimRight hmem hright hc h)
  have hAreaT : volume.real T ≤ opx n P :=
    (opx_le_iff (opx_nonneg n P)).1 le_rfl hT (hTS.trans hSn) hTFree
  have hRemoved := volume_removed_le hS (c := c) hSn
  rw [← ENNReal.ofReal_mul hc.le] at hRemoved
  have hAreaRemoved : volume.real (S \ T) ≤ c * n := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (mul_nonneg hc.le hn.le)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hRemoved
  have hFinite : volume S ≠ ⊤ :=
    measure_ne_top_of_subset hSn (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  rw [measureReal_sdiff hTS hT.measurableSet hFinite] at hAreaRemoved
  linarith

end MetaMathlibExt
