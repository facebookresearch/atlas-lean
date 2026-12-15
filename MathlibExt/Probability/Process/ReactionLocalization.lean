/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionCoupledPrefix

/-! # Local rate bounds along the split path, without globally bounded intensities -/

@[expose] public section

open Set
open scoped NNReal

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

/-- **Finite state image on a compact horizon.** Let $X:[0,\infty)\to\mathbb R^d$ be càdlàg
and lattice-valued, meaning $X(t)\in\mathbb Z^d$ for every $t\geq 0$. Then $X([0,T])$ is
finite for every $T\geq 0$.

Source: derived here from finiteness of the discontinuity set and constancy between jumps. -/
theorem finite_lattice_image_Icc {d : ℕ} (X : ReactionPath d)
    (hX : ∀ t, X t ∈ range (integerVector d)) (T : ℝ≥0) :
    (X.toFun '' Icc 0 T).Finite := by
  let D := {t ∈ Icc (0 : ℝ≥0) T | ¬ ContinuousAt X.toFun t}
  have hD : D.Finite := finite_discontinuities_on_Icc X hX T
  refine ((hD.image X.toFun).insert (X 0)).subset ?_
  rintro _ ⟨t, ht, rfl⟩
  let A := D ∩ Iic t
  have hA : A.Finite := hD.subset inter_subset_left
  by_cases he : A.Nonempty
  · obtain ⟨u, hmax⟩ := hA.exists_maximal he
    have hu : u ∈ A := hmax.1
    have hut : u ≤ t := hu.2
    have hcont (v : ℝ≥0) (hv : v ∈ Ioc u t) : ContinuousAt X.toFun v := by
      by_contra hn
      have hvD : v ∈ D := ⟨⟨zero_le, hv.2.trans ht.2⟩, hn⟩
      have hvA : v ∈ A := ⟨hvD, hv.2⟩
      exact hv.1.not_ge (hmax.le_of_ge hvA hv.1.le)
    rw [lattice_path_eq_of_no_discontinuity X hX hut hcont]
    exact mem_insert_of_mem _ (mem_image_of_mem _ hu.1)
  · have hcont (v : ℝ≥0) (hv : v ∈ Ioc 0 t) : ContinuousAt X.toFun v := by
      by_contra hn
      exact he ⟨v, ⟨⟨hv.1.le, hv.2.trans ht.2⟩, hn⟩, hv.2⟩
    rw [lattice_path_eq_of_no_discontinuity X hX zero_le hcont]
    exact mem_insert _ _

-- The maximum of the rates at the initial state and all one-jump neighbours.
noncomputable def neighbourRateBound {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    (r : ι → E → ℝ≥0) (ζ : ι → E) (x : E) : ℝ≥0 :=
  Finset.univ.sup (fun i ↦ max (r i x) (Finset.univ.sup fun j ↦ r i (x + ζ j)))

lemma ratesBoundAtNeighbours_of_neighbourRateBound {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    (r : ι → E → ℝ≥0) (ζ : ι → E) (x : E) {M : ℝ≥0}
    (hM : neighbourRateBound r ζ x ≤ M) : RatesBoundAtNeighbours r ζ x M := by
  intro i
  have hi : max (r i x) (Finset.univ.sup fun j ↦ r i (x + ζ j)) ≤ M :=
    (Finset.le_sup (f := fun i ↦ max (r i x) (Finset.univ.sup fun j ↦ r i (x + ζ j)))
      (Finset.mem_univ i)).trans hM
  refine ⟨(le_max_left _ _).trans hi, fun j ↦ ?_⟩
  exact (Finset.le_sup (f := fun j ↦ r i (x + ζ j)) (Finset.mem_univ j)).trans
    ((le_max_right _ _).trans hi)

-- A bound for the two separate rates and the joint split rates at one pair of states.
noncomputable def commonNeighbourBound {d R : ℕ} (r r' : Fin R → (Fin d → ℝ) → ℝ≥0)
    (ζ : Fin R → Fin d → ℤ) (x z : Fin d → ℤ) : ℝ≥0 :=
  max (neighbourRateBound (fun i v ↦ r i (integerVector d v)) ζ x)
    (max (neighbourRateBound (fun i v ↦ r' i (integerVector d v)) ζ z)
      (neighbourRateBound (fun i v ↦ jointSplitRate r r' i (integerVector (d + d) v))
        (jointSplitJump ζ) (jointState x z)))

lemma hasCellRateEnvelope_of_commonNeighbourBound {d R : ℕ}
    (r r' : Fin R → (Fin d → ℝ) → ℝ≥0) (ζ : Fin R → Fin d → ℤ) (x z : Fin d → ℤ)
    {M : ℝ≥0} (h : commonNeighbourBound r r' ζ x z ≤ M) :
    HasCellRateEnvelope r r' ζ x z M := by
  unfold commonNeighbourBound at h
  simp only [max_le_iff] at h
  exact ⟨ratesBoundAtNeighbours_of_neighbourRateBound _ _ _ h.1,
    ratesBoundAtNeighbours_of_neighbourRateBound _ _ _ h.2.1,
    ratesBoundAtNeighbours_of_neighbourRateBound _ _ _ h.2.2⟩

-- A single finite rate bound suffices along a compact split-path segment. The bound can include
-- the possible one-jump neighbours without assuming that the rates are globally bounded.
--
-- Source: derived here by maximizing over the finite lattice state images of the two paths.
theorem exists_commonNeighbourBound_on_Icc {d R : ℕ}
    (X Z : ReactionPath d) (hX : ∀ t, X t ∈ range (integerVector d))
    (hZ : ∀ t, Z t ∈ range (integerVector d)) (r r' : Fin R → (Fin d → ℝ) → ℝ≥0)
    (ζ : Fin R → Fin d → ℤ) (T : ℝ≥0) :
    ∃ M : ℕ, ∀ t ≤ T, HasCellRateEnvelope r r' ζ (readIntegerState d (X t))
      (readIntegerState d (Z t)) (M : ℝ≥0) := by
  classical
  let A := (readIntegerState d) '' (X.toFun '' Icc 0 T)
  let B := (readIntegerState d) '' (Z.toFun '' Icc 0 T)
  have hA : A.Finite := (finite_lattice_image_Icc X hX T).image _
  have hB : B.Finite := (finite_lattice_image_Icc Z hZ T).image _
  let f (xz : (Fin d → ℤ) × (Fin d → ℤ)) := commonNeighbourBound r r' ζ xz.1 xz.2
  let S := (hA.prod hB).toFinset
  obtain ⟨M, hM⟩ := exists_nat_ge (S.sup f)
  refine ⟨M, fun t ht ↦ hasCellRateEnvelope_of_commonNeighbourBound r r' ζ _ _ ?_⟩
  have ht' : t ∈ Icc (0 : ℝ≥0) T := ⟨zero_le, ht⟩
  have he : (readIntegerState d (X t), readIntegerState d (Z t)) ∈ S :=
    (hA.prod hB).mem_toFinset.mpr ⟨mem_image_of_mem _ (mem_image_of_mem _ ht'),
      mem_image_of_mem _ (mem_image_of_mem _ ht')⟩
  exact (Finset.le_sup (f := f) he).trans hM

end ProbabilityTheory.ReactionTimeChange
