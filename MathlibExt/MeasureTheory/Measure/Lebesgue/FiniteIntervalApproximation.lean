/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Measure.LebesgueMeasurability
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Approximation by disjoint bounded intervals

A compact set inside an open set is covered by finitely many of its components after truncation
to a bounded window. This gives approximations in outer measure by finite unions of intervals.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace Real

/-- **Finite unions of disjoint bounded open intervals.** A subset $G$ of the real line has
this form when there exists a finite family of pairwise disjoint intervals $(a_i,b_i)$,
with real endpoints $a_i<b_i$, whose union is $G$. The family can be empty.

Source: defined here.
See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
@[expose]
def IsFiniteDisjointOpenIntervalUnion (G : Set ℝ) : Prop :=
  ∃ J : Finset (Set ℝ), (∀ I ∈ J, ∃ a b : ℝ, a < b ∧ I = Ioo a b) ∧
    (J : Set (Set ℝ)).PairwiseDisjoint id ∧ ⋃ I ∈ J, I = G

private lemma intervals_open {G : Set ℝ} (h : IsFiniteDisjointOpenIntervalUnion G) : IsOpen G := by
  obtain ⟨J, hJ, _, rfl⟩ := h
  apply isOpen_biUnion
  intro s hs
  obtain ⟨a, b, _, rfl⟩ := hJ s hs
  exact isOpen_Ioo

private lemma component_interval {W : Set ℝ} {x : ℝ} (hW : IsOpen W) (hx : x ∈ W)
    (hl : BddBelow W) (hr : BddAbove W) :
    ∃ a b : ℝ, a < b ∧ connectedComponentIn W x = Ioo a b := by
  let C := connectedComponentIn W x
  have hC : IsOpen C := hW.connectedComponentIn
  have h₁ : BddBelow C := hl.mono (connectedComponentIn_subset W x)
  have h₂ : BddAbove C := hr.mono (connectedComponentIn_subset W x)
  have hs : C ⊆ Ioo (sInf C) (sSup C) := by
    intro y hy
    obtain ⟨a, b, hy', hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hC.mem_nhds hy)
    obtain ⟨l, hal, hly⟩ := exists_between hy'.1
    obtain ⟨r, hyr, hrb⟩ := exists_between hy'.2
    exact ⟨(csInf_le h₁ (hab ⟨hal, hly.trans hy'.2⟩)).trans_lt hly,
      hyr.trans_le (le_csSup h₂ (hab ⟨hy'.1.trans hyr, hrb⟩))⟩
  have hcx : x ∈ C := mem_connectedComponentIn hx
  exact ⟨_, _, (hs hcx).1.trans (hs hcx).2, hs.antisymm
    ((isConnected_connectedComponentIn_iff.mpr hx).Ioo_csInf_csSup_subset h₁ h₂)⟩

/-- **Separating a compact set from the complement of an open set by finite intervals.** If
$K\subseteq U\subseteq\mathbb R$, $K$ is compact, and $U$ is open, there is a finite union
$G$ of disjoint bounded open intervals with $K\subseteq G\subseteq U$.

Source: proved here by compactness. For the decomposition of open sets on the line into disjoint
open intervals, see Richard F. Bass, *Real Analysis for Graduate Students*, v5.0, Proposition
1.5, p. 5.
See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
theorem exists_finiteDisjointOpenIntervalUnion_between {K U : Set ℝ} (hk : IsCompact K)
    (ho : IsOpen U) (hKU : K ⊆ U) : ∃ G, IsFiniteDisjointOpenIntervalUnion G ∧ K ⊆ G ∧ G ⊆ U := by
  classical
  obtain ⟨a, ha⟩ := hk.bddBelow
  obtain ⟨b, hb⟩ := hk.bddAbove
  let W := U ∩ Ioo (a - 1) (b + 1)
  have hW : IsOpen W := ho.inter isOpen_Ioo
  have hKW : K ⊆ W := fun x hx ↦ ⟨hKU hx, by have := ha hx; linarith, by have := hb hx; linarith⟩
  let C (x : K) := connectedComponentIn W x.1
  obtain ⟨F, hF⟩ := hk.elim_finite_subcover C (fun _ ↦ hW.connectedComponentIn)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_connectedComponentIn (hKW hx)⟩)
  let J := F.image C
  refine ⟨⋃ I ∈ J, I, ⟨J, ?_, ?_, rfl⟩, ?_, ?_⟩
  · intro I hI
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hI
    exact component_interval hW (hKW y.2) (bddBelow_Ioo.mono inter_subset_right)
      (bddAbove_Ioo.mono inter_subset_right)
  · intro I hI H hH hne
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hH
    exact Set.disjoint_left.mpr fun _ hy hz ↦ hne ((connectedComponentIn_eq hy).trans
      (connectedComponentIn_eq hz).symm)
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hF hx)
    exact mem_iUnion₂.mpr ⟨C y, Finset.mem_image_of_mem _ hy, hxy⟩
  · apply iUnion₂_subset
    intro I hI
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hI
    exact (connectedComponentIn_subset W _).trans inter_subset_left

/-- **Lebesgue measurability by finite disjoint-interval approximation.** Let $A\subseteq\mathbb R$
have finite outer measure. The following characterizes its Lebesgue measurability: every
positive tolerance $\varepsilon$ admits a finite union $G$ of disjoint bounded open intervals
for which $A\setminus G$ and $G\setminus A$ have outer measures summing to less than
$\varepsilon$. The error parameter may also be $+\infty$.

Source: the finite-interval criterion with symmetric-difference error is posed in the University
of Alaska Fairbanks Math 641
[*Measure Theory Notes*](https://www.cs.uaf.edu/~maxwell/AY2011/math641/Measure.pdf),
1 December 2011, Exercise 16. The exercise allows bounded open intervals. The form with
disjoint intervals and the sum of the two outer measures is proved here.
See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
theorem nullMeasurableSet_iff_finiteDisjointOpenIntervalUnion {A : Set ℝ} (hf : volume A ≠ ∞) :
    NullMeasurableSet A volume ↔ ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ G, IsFiniteDisjointOpenIntervalUnion G ∧
      volume (A \ G) + volume (G \ A) < ε := by
  constructor
  · intro h ε he
    have he' : ε / 2 ≠ 0 := by simpa using he
    obtain ⟨B, hBA, hm, hEq⟩ := h.exists_measurable_subset_ae_eq
    obtain ⟨K, hKB, hk, herr⟩ := hm.exists_isCompact_sdiff_lt
      (ne_top_of_le_ne_top hf (measure_mono hBA)) he'
    obtain ⟨U, hKU, ho, _, hdiff⟩ := hk.measurableSet.exists_isOpen_sdiff_lt
      (μ := (volume : Measure ℝ)) hk.measure_lt_top.ne he'
    obtain ⟨G, hG, hKG, hGU⟩ := exists_finiteDisjointOpenIntervalUnion_between hk ho hKU
    refine ⟨G, hG, ?_⟩
    have h₁ : volume (A \ G) < ε / 2 := calc
      _ ≤ volume (A \ K) := measure_mono (sdiff_subset_sdiff_right hKG)
      _ = volume (B \ K) := measure_congr (hEq.symm.diff .rfl)
      _ < _ := herr
    have h₂ : volume (G \ A) < ε / 2 :=
      (measure_mono (sdiff_subset_sdiff hGU (hKB.trans hBA))).trans_lt hdiff
    exact (ENNReal.add_lt_add h₁ h₂).trans_eq (ENNReal.add_halves ε)
  · intro h
    apply nullMeasurableSet_of_forall_exists_isOpen
    intro ε he
    obtain ⟨G, hG, herr⟩ := h (ε / 2) (by simpa using he)
    have h₁ := lt_of_le_of_lt (self_le_add_right (volume (A \ G)) _) herr
    have h₂ := lt_of_le_of_lt (self_le_add_left (volume (G \ A)) _) herr
    obtain ⟨V, hV, ho, hμV⟩ := (A \ G).exists_isOpen_lt_of_lt _ h₁
    refine ⟨G ∪ V, ?_, (intervals_open hG).union ho, ?_⟩
    · intro x hx
      by_cases hGx : x ∈ G
      · exact Or.inl hGx
      · exact Or.inr (hV ⟨hx, hGx⟩)
    · have hsub : (G ∪ V) \ A ⊆ (G \ A) ∪ V := by grind
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans
        ((add_le_add h₂.le hμV.le).trans_eq (ENNReal.add_halves ε)))

end Real
