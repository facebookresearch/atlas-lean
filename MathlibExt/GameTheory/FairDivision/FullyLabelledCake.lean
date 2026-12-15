/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.CutAndChoose
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Topology
import MathlibExt.Probability.CdfContinuityPoints
import Mathlib.Order.Interval.Set.Union
import Mathlib.Tactic

/-!
# Approximately envy-free cake divisions from a fully labelled simplex

A vertex is a vector of piece lengths; its ordered partial sums are cuts in the unit interval.
Owners color the vertices, while the labels name their favorite pieces. The two maps need not
agree. The conclusion concerns an already fully labelled cell, not the existence of such a cell.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§11.1.1, Assumption 11.1.5 and Theorem 11.1.7, pp. 195–197. With continuous cumulative values and
positive value on every positive-length interval, a fully labelled cell in a sufficiently fine
subdivision gives an approximately envy-free division at each vertex. Here the owners and favorite
labels on one small cell are hypotheses; the conditional result for atomless laws requires no
strict increase.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.FullyLabelledCake

open Set MeasureTheory ProbabilityTheory RobertsonWebb

variable {N : ℕ}

/-- **Cake cut.** For a vector of $N$ piece lengths, the cut after the first $k$ pieces is the
sum of the coordinates with zero-based indices less than $k$.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§11.1.1.1, p. 195, uses prefix sums of nonnegative lengths totaling one as endpoints. The
zero-based sum for any real vector and any natural prefix index is defined here. -/
noncomputable def cut (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) : ℝ :=
  ∑ j : Fin N with j.val < k, x j

/-- **Cake piece.** Piece $j$ is the closed interval between the cuts after $j$ and $j+1$
pieces, with indices starting at zero. Neighboring pieces may share an endpoint.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§11.1.1.1, p. 195, describes pieces between successive prefix sums of simplex coordinates. This
definition uses closed intervals and is defined even for vectors not representing a partition. -/
noncomputable def piece (x : EuclideanSpace ℝ (Fin N)) (j : Fin N) : Set ℝ :=
  Icc (cut x j.val) (cut x (j.val + 1))

private theorem cut_mono {x : EuclideanSpace ℝ (Fin N)} (hx : ∀ i, 0 ≤ x i) : Monotone (cut x) := by
  intro j k hjk
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hx i)
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans_le hjk⟩

private theorem cut_mem {x : EuclideanSpace ℝ (Fin N)} (hx : ∀ i, 0 ≤ x i)
    (hs : ∑ i, x i = 1) (k : ℕ) : cut x k ∈ Icc 0 1 := by
  refine ⟨Finset.sum_nonneg (fun i _ => hx i), ?_⟩
  rw [← hs]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun i _ _ => hx i)

private theorem cut_dist_le (x y : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    dist (cut x k) (cut y k) ≤ N * dist x y := by
  let s := Finset.univ.filter (fun i : Fin N => i.val < k)
  calc
    _ ≤ ∑ i ∈ s, dist (x i) (y i) := dist_sum_sum_le s _ _
    _ ≤ ∑ _i ∈ s, dist x y := Finset.sum_le_sum fun i _ => PiLp.dist_apply_le x y i
    _ = (s.card : ℝ) * dist x y := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin N))) dist_nonneg

private theorem piece_value {x : EuclideanSpace ℝ (Fin N)} (hx : ∀ i, 0 ≤ x i)
    (V : RWValuation) (j : Fin N) : V.measure.real (piece x j) =
      cdf V.measure (cut x (j.val + 1)) - cdf V.measure (cut x j.val) := by
  have := V.probability
  rw [piece, V.measureReal_Icc, RWValuation.eval, measureReal_def,
    MathlibExt.Probability.CdfContinuityPoints.measure_Ioc_eq_ofReal_cdf,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((cdf V.measure).mono (cut_mono hx (Nat.le_succ _))))]

private theorem cover {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, 0 ≤ x i)
    (hs : ∑ i, x i = 1) : (⋃ j, piece x j) = Icc 0 1 := by
  have hstart : cut x 0 = 0 := by simp [cut]
  have hend : cut x (n + 1) = 1 := by
    rw [cut, Finset.filter_true_of_mem (fun i _ => i.isLt)]
    exact hs
  refine Subset.antisymm (iUnion_subset fun j => Icc_subset_Icc (cut_mem hx hs _).1
    (cut_mem hx hs _).2) ?_
  intro z hz
  rcases hz.1.eq_or_lt with he | hp
  · refine mem_iUnion.mpr ⟨0, ?_⟩
    subst z
    exact ⟨hstart.le, (cut_mem hx hs _).1⟩
  · have hz' : z ∈ Ioc (cut x 0) (cut x (n + 1)) := ⟨hstart ▸ hp, hend ▸ hz.2⟩
    obtain ⟨j, hj, hjz⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc (n + 1) (cut x) hz')
    exact mem_iUnion.mpr ⟨⟨j, Finset.mem_range.mp hj⟩, hjz.1.le, hjz.2⟩

private theorem overlap {x : EuclideanSpace ℝ (Fin N)} (hx : ∀ i, 0 ≤ x i) {j k : Fin N}
    (h : j < k) : (piece x j ∩ piece x k).Subsingleton := by
  have hcut := cut_mono hx (show j.val + 1 ≤ k.val from h)
  intro a ha b hb
  exact (le_antisymm (ha.1.2.trans hcut) ha.2.1).trans
    (le_antisymm (hb.1.2.trans hcut) hb.2.1).symm

/-- **A fully labelled small simplex gives approximately envy-free divisions.** Let $N=n+1$
players have nonatomic probability valuations on the unit cake. For every $\varepsilon>0$ there
is $\eta>0$ such that the following holds for any $n$-simplex of Euclidean diameter below
$\eta$ whose vertices are nonnegative length vectors summing to one. Suppose the vertex owners
are distinct, every piece occurs as a label, and each label names a favorite piece of the owner
at that vertex. There is one permutation assigning each owner its label. At every vertex its
assigned intervals cover $[0,1]$, intersect pairwise in at most one point, and no player values
another player's interval more than $\varepsilon$ above its own.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §11.1.1, Theorem 11.1.7 (p. 196), pp. 195–197. The cell-local form, without strict positivity on intervals once the labels are given, and the explicit cover and overlap properties are proved here. -/
theorem fully_labelled_simplex_envy_bound {n : ℕ} (V : Fin (n + 1) → RWValuation)
    {ε : ℝ} (hε : 0 < ε) : ∃ η > 0,
    ∀ (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (n + 1))) n),
      (∀ v j, 0 ≤ S.points v j) → (∀ v, ∑ j, S.points v j = 1) →
      Metric.diam S.closedInterior < η →
      ∀ owner label : Fin (n + 1) → Fin (n + 1), Function.Injective owner →
        Function.Surjective label →
        (∀ v j, (V (owner v)).measure.real (piece (S.points v) j) ≤
          (V (owner v)).measure.real (piece (S.points v) (label v))) →
        ∃ π : Equiv.Perm (Fin (n + 1)), (∀ v, π (owner v) = label v) ∧
          ∀ w, (⋃ j, piece (S.points w) (π j)) = Icc 0 1 ∧
            (∀ i j, i ≠ j → (piece (S.points w) (π i) ∩ piece (S.points w) (π j)).Subsingleton) ∧
            ∀ i j, (V i).measure.real (piece (S.points w) (π j)) ≤
              (V i).measure.real (piece (S.points w) (π i)) + ε := by
  let F (x : ℝ) (i : Fin (n + 1)) := cdf (V i).measure x
  have hc : Continuous F := by
    refine continuous_pi fun i => continuous_iff_continuousAt.mpr fun x => ?_
    have := (V i).probability
    exact (MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero
      (V i).measure x).2 ((V i).nullSingleton.measure_singleton x)
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) 1) hc.continuousOn)
    (ε / 4) (by positivity)
  have hN : (0 : ℝ) < n + 1 := by positivity
  refine ⟨δ / (n + 1), div_pos hδ hN, ?_⟩
  intro S hnonneg hsum hdiam owner label howner hlabel hfav
  let O := Equiv.ofBijective owner ⟨howner, Finite.injective_iff_surjective.mp howner⟩
  let L := Equiv.ofBijective label ⟨Finite.injective_iff_surjective.mpr hlabel, hlabel⟩
  let π := O.symm.trans L
  have hπ (v) : π (owner v) = label v := L.congr_arg (O.symm_apply_apply v)
  refine ⟨π, hπ, fun w => ?_⟩
  have closeCut (v k i) : |F (cut (S.points w) k) i - F (cut (S.points v) k) i| < ε / 4 := by
    have hdist := (Metric.dist_le_diam_of_mem S.isCompact_closedInterior.isBounded
      (S.point_mem_closedInterior w) (S.point_mem_closedInterior v)).trans_lt hdiam
    have hcut := cut_dist_le (S.points w) (S.points v) k
    rw [Nat.cast_add, Nat.cast_one, mul_comm] at hcut
    have hlt := hcut.trans_lt ((lt_div_iff₀ hN).mp hdist)
    exact (dist_le_pi_dist _ _ i).trans_lt (hmod _ (cut_mem (hnonneg w) (hsum w) k)
      _ (cut_mem (hnonneg v) (hsum v) k) hlt)
  have closePiece (v j i) : |(V i).measure.real (piece (S.points w) j) -
      (V i).measure.real (piece (S.points v) j)| < ε / 2 := by
    rw [piece_value (hnonneg w), piece_value (hnonneg v)]
    change |(F _ i - F _ i) - (F _ i - F _ i)| < ε / 2
    obtain ⟨hl, hu⟩ := abs_lt.mp (closeCut v j.val i)
    obtain ⟨hl', hu'⟩ := abs_lt.mp (closeCut v (j.val + 1) i)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨(π.surjective.iUnion_comp _).trans (cover (hnonneg w) (hsum w)), ?_, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne (π.injective.ne hij) with h | h
    · exact overlap (hnonneg w) h
    · rw [inter_comm]; exact overlap (hnonneg w) h
  · intro i j
    obtain ⟨v, rfl⟩ := (Finite.injective_iff_surjective.mp howner) i
    have h := hfav v (π j)
    rw [← hπ v] at h
    have h₁ := (abs_lt.mp (closePiece v (π j) (owner v))).2
    have h₂ := (abs_lt.mp (closePiece v (π (owner v)) (owner v))).1
    change (V (owner v)).measure.real _ ≤ (V (owner v)).measure.real _ + ε
    linarith

end MathlibExt.GameTheory.FairDivision.FullyLabelledCake
