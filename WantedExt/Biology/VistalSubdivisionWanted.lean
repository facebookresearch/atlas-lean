/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted
public import Mathlib.Analysis.Convex.Exposed

@[expose] public section

namespace WantedExt.Biology.VistalSubdivisionWanted

open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted

/-- A split is represented by its side excluding the distinguished leaf `0`. -/
abbrev Split (n : ℕ) := Finset (Fin (n + 1))

/-- Ambient coordinates `Split n → ℝ`: one real coordinate for each split `e`, given by its side
`e : Finset (Fin (n + 1))` excluding the leaf `0`. -/
abbrev Coordinates (n : ℕ) := Split n → ℝ

/-- The coordinatewise squaring map from BHV tree space. -/
def square {n : ℕ} (X : TreeSpace n) : Coordinates n := fun e => X.1 e ^ 2

/-- Squared BHV tree space, embedded in the ambient split-coordinate vector space. -/
def squaredTreeSpace (n : ℕ) : Set (Coordinates n) := Set.range (square (n := n))

/-- The splits indexing a natural orthant are thick and pairwise compatible. -/
def IsOrthant {n : ℕ} (E : Finset (Split n)) : Prop :=
  (∀ e ∈ E, IsThick n e) ∧ ∀ e ∈ E, ∀ f ∈ E, Compatible e f

/-- A maximal natural orthant: an orthant index set `E` that no larger orthant index set
contains. -/
def IsMaximalOrthant {n : ℕ} (E : Finset (Split n)) : Prop :=
  IsOrthant E ∧ ∀ D : Finset (Split n), IsOrthant D → E ⊆ D → D = E

/-- The closed natural orthant with coordinates indexed by `E`. -/
def orthant {n : ℕ} (E : Finset (Split n)) : Set (Coordinates n) :=
  {ξ | (∀ e, 0 ≤ ξ e) ∧ ∀ e, e ∉ E → ξ e = 0}

/-- Sum of squared edge lengths when `ξ` is a squared-coordinate vector. -/
def mass {n : ℕ} (ξ : Coordinates n) (A : Finset (Split n)) : ℝ := ∑ e ∈ A, ξ e

/-- Positive-ratio support blocks `A = (A₁, …, A_k)`, `B = (B₁, …, B_k)` for the source tree `T`
and the orthant index set `E`: every block is nonempty; the `A i` together are the splits
`e ∈ E` incompatible with some split `f` of positive length in `T`; the `B i` together are the
splits `f` of positive length in `T` incompatible with some `e ∈ E`; the `A i` are pairwise
disjoint, and so are the `B i`; and (P1): for `j < i`, every split of `A i` is compatible with
every split of `B j` (Miller–Owen–Provan, Theorem 1.2 and Remark 1.5, arXiv numbering). -/
def IsPositiveSupport {n k : ℕ} (T : TreeSpace n) (E : Finset (Split n))
    (A B : Fin k → Finset (Split n)) : Prop :=
  (∀ i, (A i).Nonempty ∧ (B i).Nonempty) ∧
    (∀ e, (∃ i, e ∈ A i) ↔ e ∈ E ∧ ∃ f, 0 < T.1 f ∧ ¬ Compatible e f) ∧
    (∀ f, (∃ i, f ∈ B i) ↔ 0 < T.1 f ∧ ∃ e ∈ E, ¬ Compatible e f) ∧
    (∀ i j, i ≠ j → Disjoint (A i) (A j) ∧ Disjoint (B i) (B j)) ∧
    ∀ i j, j < i → ∀ e ∈ A i, ∀ f ∈ B j, Compatible e f

/-- Strict (P2) in squared coordinates: for `i < j`,
`mass (square T) (B j) * mass ξ (A i) < mass (square T) (B i) * mass ξ (A j)`, the source
masses coming from the fixed tree `T`. -/
def IsStrictP2 {n k : ℕ} (T : TreeSpace n) (ξ : Coordinates n)
    (A B : Fin k → Finset (Split n)) : Prop :=
  ∀ i j, i < j → mass (square T) (B j) * mass ξ (A i) <
    mass (square T) (B i) * mass ξ (A j)

/-- (P3): for each block `i` and subsets `I ⊆ A i`, `J ⊆ B i` such that every split of `I` is
compatible with every split of `J`,
`mass (square T) J * mass ξ I ≤ mass (square T) (B i \ J) * mass ξ (A i \ I)`, strictly when
`I`, `A i \ I`, `J` and `B i \ J` are all nonempty (Miller–Owen–Provan, Proposition 3.5,
arXiv numbering). -/
def IsStrictP3 {n k : ℕ} (T : TreeSpace n) (ξ : Coordinates n)
    (A B : Fin k → Finset (Split n)) : Prop :=
  ∀ i, ∀ I ⊆ A i, ∀ J ⊆ B i, (∀ e ∈ I, ∀ f ∈ J, Compatible e f) →
    mass (square T) J * mass ξ I ≤ mass (square T) (B i \ J) * mass ξ (A i \ I) ∧
      (I.Nonempty → (A i \ I).Nonempty → J.Nonempty → (B i \ J).Nonempty →
        mass (square T) J * mass ξ I < mass (square T) (B i \ J) * mass ξ (A i \ I))

/-- The vistal facet of `T`, `E`, `A`, `B`: the closure of the set of `ξ` in `orthant E` with
`ξ e > 0` for `e ∈ E` such that `A`, `B` is a positive support satisfying strict (P2) and (P3)
at `ξ` (Miller–Owen–Provan, Definitions 3.3–3.4, arXiv numbering). -/
def vistalFacet {n k : ℕ} (T : TreeSpace n) (E : Finset (Split n))
    (A B : Fin k → Finset (Split n)) : Set (Coordinates n) :=
  closure {ξ | ξ ∈ orthant E ∧ (∀ e ∈ E, 0 < ξ e) ∧ IsPositiveSupport T E A B ∧
    IsStrictP2 T ξ A B ∧ IsStrictP3 T ξ A B}

/-- The vistal cells of `T`: the exposed faces `F` (the empty face included) of the nonempty
vistal facets `vistalFacet T E A B` over maximal orthant index sets `E` and blocks `A`, `B`
(Miller–Owen–Provan, Theorems 3.25 and 3.30, arXiv numbering). -/
def vistalCells {n : ℕ} (T : TreeSpace n) : Set (Set (Coordinates n)) :=
  {F | ∃ E : Finset (Split n), IsMaximalOrthant E ∧
    ∃ (k : ℕ) (A B : Fin k → Finset (Split n)),
      (vistalFacet T E A B).Nonempty ∧ IsExposed ℝ (vistalFacet T E A B) F}

/-- The multivistal cells of the sources `T i`: the empty set, and the sets
`orthant E ∩ ⋂ i, V i` for an orthant index set `E` and vistal cells `V i ∈ vistalCells (T i)`.
For `r = 0` the intersection over the sources is the whole space, so the cells are the natural
orthants and the empty set. -/
def multivistalCells {n r : ℕ} (T : Fin r → TreeSpace n) : Set (Set (Coordinates n)) :=
  {C | C = ∅ ∨ ∃ E : Finset (Split n), IsOrthant E ∧
    ∃ V : Fin r → Set (Coordinates n), (∀ i, V i ∈ vistalCells (T i)) ∧
      C = orthant E ∩ ⋂ i, V i}

/-- A polyhedral cone is cut out by finitely many homogeneous linear inequalities.
The empty face is allowed. -/
def IsPolyhedralCone {n : ℕ} (C : Set (Coordinates n)) : Prop :=
  C = ∅ ∨ ∃ (m : ℕ) (L : Fin m → Coordinates n →ₗ[ℝ] ℝ),
    C = {ξ | ∀ i, 0 ≤ L i ξ}

/-- A finite polyhedral subdivision of squared BHV space: finitely many cells, each a polyhedral
cone; their union is `squaredTreeSpace n`; every exposed face of a cell is a cell; the
intersection of two cells is an exposed face of each; and every cell lies in some natural
orthant `orthant E` (Miller–Owen–Provan, Definitions 3.27–3.29, arXiv numbering). -/
def IsVistalSubdivision {n : ℕ} (cells : Set (Set (Coordinates n))) : Prop :=
  cells.Finite ∧
    (∀ C ∈ cells, IsPolyhedralCone C) ∧
    ⋃₀ cells = squaredTreeSpace n ∧
    (∀ C ∈ cells, ∀ F, IsExposed ℝ C F → F ∈ cells) ∧
    (∀ C ∈ cells, ∀ D ∈ cells, IsExposed ℝ C (C ∩ D) ∧ IsExposed ℝ D (C ∩ D)) ∧
    ∀ C ∈ cells, ∃ E : Finset (Split n), IsOrthant E ∧ C ⊆ orthant E

/-- **Vistal and multivistal polyhedral subdivisions of BHV tree space.** For each fixed
source tree, vistal cells form a finite polyhedral subdivision in squared coordinates,
refining the natural orthants. For every finite source family, intersections in common
orthants, together with the empty face, form a subdivision with the same properties.

The model uses interior splits on `Fin (n + 1)`, including distinguished leaf `0`.
Common splits and splits compatible with the other tree are treated by linear interpolation;
positive-ratio blocks satisfy (P1)–(P3). Taking all faces includes the support signatures and
zero-coordinate strata. The empty face and the empty source family are allowed; the latter
has the natural orthant complex including the empty face.

Source: Ezra Miller, Megan Owen and J. Scott Provan, "Polyhedral computational geometry for
averaging metric phylogenetic trees", Advances in Applied Mathematics 68 (2015), 51–91,
doi:10.1016/j.aam.2015.04.002; preprint arXiv:1211.7046, Theorem 1.2, Remark 1.5, Definitions
3.3–3.4, Theorems 3.25 and 3.30, and Corollary 3.34, in the preprint's numbering. -/
public theorem_wanted vistal_polyhedral_subdivision (n : ℕ) :
    (∀ T : TreeSpace n, IsVistalSubdivision (vistalCells T)) ∧
      ∀ (r : ℕ) (T : Fin r → TreeSpace n), IsVistalSubdivision (multivistalCells T)

end WantedExt.Biology.VistalSubdivisionWanted
