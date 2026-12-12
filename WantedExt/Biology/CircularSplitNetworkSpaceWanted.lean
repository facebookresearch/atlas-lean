/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.CircularSplitModuli

/-! # Combinatorial and geometric results for circular split network space

The normalized link has no three-taxon point. Results about its connected geometry,
non-CAT(0) cone, and the moduli-space embedding start at four taxa. The enumeration
of full chambers and ridges below uses the paper's range of more than four taxa.

Source: Devadoss and Petti, <https://doi.org/10.1137/16M1103129>;
<https://arxiv.org/abs/1607.06978v1>, Theorems 2, 3, 7, 9, 12 and Propositions 4–6, 13.
-/

@[expose] public section

open Set Topology
open Cslib.Bioinformatics.Phylogenetics.Splits (Compatible)
open MathlibExt.Geometry.CATZeroSpaceShared (IsCATZero)

namespace Domains.Biology.Phylogenetics.CircularSplitNetworks

/-- A metric dissimilarity may assign distance zero to distinct points, but it has
zero diagonal, is nonnegative and symmetric, and satisfies the triangle inequality.

Derived here: weighted sums of split cuts have all these properties.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §2.2 and Theorem 2. -/
def IsMetricDissimilarity {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, 0 ≤ d x y ∧ d x y = d y x) ∧
    ∀ x y z, d x z ≤ d x y + d y z

/-- A metric dissimilarity is the nonnegative weighted sum of the displayed split
cuts of the given order exactly when it satisfies the Kalmanson inequalities in that
order. Trivial splits are allowed. For merely symmetric nonnegative dissimilarities
this form is not true (negative pendant weights can satisfy the four-label test).

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Theorem 2 and its
circular-decomposable metric discussion, citing Bandelt and Dress [1]. -/
theorem_wanted kalmanson_iff_splitDistance {n : ℕ} (π : CircularOrder n)
    {d : Fin (n + 1) → Fin (n + 1) → ℝ} (hd : IsMetricDissimilarity d) :
    IsKalmanson π d ↔ ∃ w : Split n → ℝ,
      (∀ s, 0 ≤ w s ∧ (0 < w s → Displays π s.val)) ∧ d = splitDistance w

/-- For at least three taxa, the chamber of any order has exactly the number of
internal diagonals of its polygon.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §3.2 and Proposition 4. -/
theorem_wanted card_chamber {n : ℕ} (hn : 2 ≤ n) (π : CircularOrder n) :
    (chamber π).card = diagonalCount n

/-- With at least four taxa the normalized network space is path connected. It is
realized by the simplicial complex whose nonempty faces are the images of circular
split sets in the standard basis. The largest face size is the diagonal count, so
its dimension is one less than that count.

Derived here: equal faces from different presentations are counted only once.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Proposition 5. -/
theorem_wanted link_simplicial_connected {n : ℕ} (hn : 3 ≤ n) :
    IsPathConnected (link n) ∧
    (∃ K : Geometry.SimplicialComplex ℝ (InternalSplit n → ℝ),
      K.faces = (fun S : Finset (InternalSplit n) => S.map (vertexEmbedding n)) '' faces n ∧
      K.space = link n) ∧
    (∀ S ∈ faces n, S.card ≤ diagonalCount n) ∧ ∃ S ∈ faces n, S.card = diagonalCount n

/-- The cone with the intrinsic, segmented Euclidean orthant distance admits a
metric structure, and with that distance it is not CAT(0), for at least four taxa.
The inherited coordinate-space distance is not used for this assertion.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Proposition 6 and Fig. 10. -/
theorem_wanted cone_intrinsic_not_CAT0 {n : ℕ} (hn : 3 ≤ n) :
    ∃ g : MetricSpace (cone n),
      (∀ x y : cone n, @dist _ g.toDist x y = coneDist x y) ∧ ¬ @IsCATZero (cone n) g

/-- For more than four taxa, there are `n!/2` maximal chambers, all of dimension
`diagonalCount n - 1`. The number of distinct ridges is the chamber count times
`diagonalCount n`. The vertex and edge counts are proved separately.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Theorem 7. -/
theorem_wanted link_chamber_ridge_counts {n : ℕ} (hn : 4 ≤ n) :
    Nat.card (chambers n) = n.factorial / 2 ∧
      (∀ C ∈ chambers n, C.card = diagonalCount n) ∧
      Nat.card (ridges n) = (n.factorial / 2) * diagonalCount n

/-- Two distinct chambers share at most `(n-2)(n-1)/2` splits, so their common face
has dimension at most one less than that number.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Theorem 9. -/
theorem_wanted chamber_inter_card_le {n : ℕ} (A B : Finset (InternalSplit n))
    (hA : A ∈ chambers n) (hB : B ∈ chambers n) (hne : A ≠ B) :
    (A ∩ B).card ≤ (n - 2) * (n - 1) / 2

/-- Starting with an order displaying a split system, a second order displays it
exactly when obtainable by finitely many noncrossing twists and dihedral changes of
presentation. Twists may cut along diagonals absent from the split system.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Theorem 3 and its Remark. -/
theorem_wanted compatibility_iff_twists {n : ℕ} (S : Finset (InternalSplit n))
    (π ρ : CircularOrder n) (hπ : S ⊆ chamber π) :
    S ⊆ chamber ρ ↔ Relation.ReflTransGen (TwistMove S) π ρ

/-- Every noncrossing associahedral face has at least one refining triangulation.
In particular the denominator of its face-barycenter formula is nonzero for a
polygon with at least four sides.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §5.3 and Proposition 13. -/
theorem_wanted face_has_refinement {n : ℕ} (hn : 3 ≤ n) (π : CircularOrder n)
    (F : Finset (InternalSplit n)) (hF : IsAssociahedralFace π F) : (refinements π F).Nonempty

/-- For a face barycenter a crossing diagonal has coordinate zero. If a displayed
new diagonal is noncrossing, its coordinate is `1/(n-2)` times the Catalan ratio
for the two pieces of the region that it splits.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Proposition 13, (6.1). -/
theorem_wanted faceBarycenter_crossing_and_catalan {n : ℕ} (hn : 3 ≤ n)
    (π : CircularOrder n) (F : Finset (InternalSplit n)) (hF : IsAssociahedralFace π F) :
    (∀ d, (∃ e ∈ F, ¬ Compatible d.val e.val) → faceBarycenter π F d = 0) ∧
    ∀ d i j, RepresentsChord π d i j → d ∉ F → (∀ e ∈ F, Compatible d.val e.val) →
      let R := containingRegion π F i j
      let s := (R ∩ Finset.Icc i j).card
      let t := (R \ Finset.Ioo i j).card
      faceBarycenter π F d = (1 / (n - 2 : ℕ) : ℝ) *
        ((catalan (s - 2) : ℝ) * (catalan (t - 2) : ℝ) / (catalan (s + t - 4) : ℝ))

/-- For at least four labels, the affine extensions of the face-barycenter map agree
on the associahedral identifications and give a topological embedding of the real
moduli space in its tiled model into the normalized network space.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Theorem 10,
Proposition 11 and Theorem 12. -/
theorem_wanted realModuliTiles_embedding {n : ℕ} (hn : 3 ≤ n) :
    ∃ Φ : RealModuliTiles n → link n, IsEmbedding Φ ∧
      ∀ a : AssociahedralCharts n, (Φ (Quot.mk _ a)).val = chartImage a

end Domains.Biology.Phylogenetics.CircularSplitNetworks
