/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

/-!
# A residual bound from a labelled simplex

A decreasing coordinate supplies a vertex label. When every coordinate occurs, the cell
certifies approximate fixed points without extracting any subsequence.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§5.2, proof of Theorem 5.2.7 and Remark 5.2.8, pp. 103–105. With the least decreasing
coordinate as label, the remark bounds the residual at the vertex labelled zero by $n(n+1)c$,
where $c=\varepsilon+\omega(\varepsilon)$. The $\sqrt{n(n+1)}c$ Euclidean bound at every
vertex for any decreasing-coordinate labelling is proved here.
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.LabelledFixedPointError

open Convexity Set

variable {n : ℕ}

/-- **Euclidean realization of a probability vector.** The $n+1$ weights of a point of the
standard $n$-simplex are its coordinates in $\mathbb R^{n+1}$ with the Euclidean norm.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§5.2, Theorem 5.2.7 and Remark 5.2.8, pp. 103–105, use coordinates on the standard geometric
simplex. This map from the library's probability simplex to Euclidean coordinates is defined
here. -/
noncomputable def coordinates (x : StdSimplex ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 x.weights

private abbrev Δ (n : ℕ) := StdSimplex ℝ (Fin (n + 1))

private theorem continuous_coordinates : Continuous (coordinates (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous

/-- **Euclidean modulus on the simplex.** For $r\ge0$, this is the largest distance between
two images of points at distance at most $r$. Both distances use the Euclidean coordinates.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§5.2, Remark 5.2.8, p. 104, uses the maximum image distance at pairs separated by at most the
mesh tolerance. Here the Euclidean modulus of a continuous simplex self-map is defined by a
supremum and attainment is proved for nonnegative radii. -/
noncomputable def simplexModulus (T : C(StdSimplex ℝ (Fin (n + 1)), StdSimplex ℝ (Fin (n + 1))))
    (r : ℝ) : ℝ :=
  sSup ((fun p : StdSimplex ℝ (Fin (n + 1)) × StdSimplex ℝ (Fin (n + 1)) =>
    dist (coordinates (T p.1)) (coordinates (T p.2))) ''
    {p | dist (coordinates p.1) (coordinates p.2) ≤ r})

private theorem modulus_isGreatest (T : C(Δ n, Δ n)) {r : ℝ} (hr : 0 ≤ r) :
    IsGreatest ((fun p : Δ n × Δ n => dist (coordinates (T p.1)) (coordinates (T p.2))) ''
      {p | dist (coordinates p.1) (coordinates p.2) ≤ r}) (simplexModulus T r) := by
  let K := {p : Δ n × Δ n | dist (coordinates p.1) (coordinates p.2) ≤ r}
  have hk : IsCompact K := (isClosed_le ((continuous_coordinates.comp continuous_fst).dist
    (continuous_coordinates.comp continuous_snd)) continuous_const).isCompact
  have hne : K.Nonempty := ⟨(.single 0, .single 0), by simpa [K] using hr⟩
  have ht := continuous_coordinates.comp T.continuous
  exact (hk.image ((ht.comp continuous_fst).dist (ht.comp continuous_snd))).isGreatest_sSup
    (hne.image _)

private theorem zero_sum_estimate (d : EuclideanSpace ℝ (Fin (n + 1))) {c : ℝ} (hc : 0 ≤ c)
    (hsum : ∑ i, d i = 0) (hupper : ∀ i, d i ≤ c) :
    (∀ i, -(n : ℝ) * c ≤ d i) ∧ ‖d‖ ≤ Real.sqrt (n * (n + 1 : ℝ)) * c := by
  have hlower (i : Fin (n + 1)) : -(n : ℝ) * c ≤ d i := by
    have hrest : ∑ j ∈ Finset.univ.erase i, d j ≤ (n : ℝ) * c := calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, c := Finset.sum_le_sum fun j _ => hupper j
      _ = _ := by simp
    have htotal := Finset.sum_erase_add Finset.univ (fun j => d j) (Finset.mem_univ i)
    rw [hsum] at htotal
    linarith
  refine ⟨hlower, ?_⟩
  have hsq (i : Fin (n + 1)) : (d i) ^ 2 ≤ (1 - n : ℝ) * c * d i + n * c ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hupper i)) (sub_nonneg.mpr (hlower i))]
  have hsumSq : ‖d‖ ^ 2 ≤ n * (n + 1 : ℝ) * c ^ 2 := calc
    _ = ∑ i, (d i) ^ 2 := EuclideanSpace.real_norm_sq_eq d
    _ ≤ ∑ i : Fin (n + 1), ((1 - n : ℝ) * c * d i + n * c ^ 2) :=
      Finset.sum_le_sum fun i _ => hsq i
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]; simp; ring
  rw [← Real.sqrt_sq (norm_nonneg d)]
  calc
    _ ≤ Real.sqrt (n * (n + 1 : ℝ) * c ^ 2) := Real.sqrt_le_sqrt hsumSq
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc]

/-- **Every vertex of a fully labelled cell has a bounded fixed-point residual.** Let $T$ be a
continuous self-map of the standard $n$-simplex. Suppose points $z_v$ realize the vertices of an
$n$-simplex of Euclidean diameter at most $\varepsilon$. Each vertex has a label $i$ for which
$T_i(z_v)<(z_v)_i$, and all labels occur. Put $c=\varepsilon+\omega_T(\varepsilon)$ using the
Euclidean modulus. At every vertex the coordinate residuals $T_i(z_v)-(z_v)_i$ lie between
$-nc$ and $c$, and the Euclidean residual norm is at most $\sqrt{n(n+1)}\,c$.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§5.2, proof of Theorem 5.2.7 and Remark 5.2.8, pp. 104–105. At the vertex labelled zero the
book gives coordinate bounds $-nc$ and $c$, and a norm bound $n(n+1)c$, for
$c=\varepsilon+\omega(\varepsilon)$ and least-decreasing-coordinate labels. The quantified
result for each vertex, unrestricted choice of decreasing label, and improved Euclidean bound
$\sqrt{n(n+1)}c$ are proved here. -/
theorem labelled_simplex_residual_bound (T : C(StdSimplex ℝ (Fin (n + 1)),
    StdSimplex ℝ (Fin (n + 1)))) (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (n + 1))) n)
    (z : Fin (n + 1) → StdSimplex ℝ (Fin (n + 1))) (hz : ∀ v, coordinates (z v) = S.points v)
    {ε : ℝ} (hmesh : Metric.diam S.closedInterior ≤ ε) (label : Fin (n + 1) → Fin (n + 1))
    (hfull : Function.Surjective label)
    (hdrop : ∀ v, (T (z v)).weights (label v) < (z v).weights (label v)) :
    let c := ε + simplexModulus T ε
    ∀ v, (∀ i, -(n : ℝ) * c ≤ (T (z v)).weights i - (z v).weights i ∧
        (T (z v)).weights i - (z v).weights i ≤ c) ∧
      ‖coordinates (T (z v)) - coordinates (z v)‖ ≤ Real.sqrt (n * (n + 1 : ℝ)) * c := by
  intro c v
  have hε := Metric.diam_nonneg.trans hmesh
  have hmod := modulus_isGreatest T hε
  have hdist (a b) : dist (coordinates (z a)) (coordinates (z b)) ≤ ε := by
    rw [hz, hz]
    exact (Metric.dist_le_diam_of_mem S.isCompact_closedInterior.isBounded
      (S.point_mem_closedInterior _) (S.point_mem_closedInterior _)).trans hmesh
  have hmap (a b) : dist (coordinates (T (z a))) (coordinates (T (z b))) ≤ simplexModulus T ε :=
    hmod.2 ⟨(z a, z b), hdist a b, rfl⟩
  let d := coordinates (T (z v)) - coordinates (z v)
  have hu (i) : d i ≤ c := by
    obtain ⟨w, hw⟩ := hfull i
    have h₁ := (PiLp.dist_apply_le (coordinates (T (z v))) (coordinates (T (z w))) i).trans
      (hmap v w)
    have h₂ := (PiLp.dist_apply_le (coordinates (z w)) (coordinates (z v)) i).trans (hdist w v)
    change |(T (z v)).weights i - (T (z w)).weights i| ≤ _ at h₁
    change |(z w).weights i - (z v).weights i| ≤ _ at h₂
    have h₃ := hdrop w
    rw [hw] at h₃
    change (T (z v)).weights i - (z v).weights i ≤ ε + simplexModulus T ε
    linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).2, h₃]
  have hs : ∑ i, d i = 0 := by
    change ∑ i, ((T (z v)).weights i - (z v).weights i) = 0
    rw [Finset.sum_sub_distrib, StdSimplex.total_of_fintype, StdSimplex.total_of_fintype, sub_self]
  obtain ⟨hl, hn⟩ := zero_sum_estimate d (add_nonneg hε (dist_nonneg.trans (hmap v v))) hs hu
  exact ⟨fun i => ⟨hl i, hu i⟩, hn⟩

end MathlibExt.Analysis.Convex.LabelledFixedPointError
