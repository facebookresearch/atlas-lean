/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.CircularSplitNetworkSpace
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Topology.Constructions

/-! # Twists and the barycentric associahedral model

The model of the real compactified moduli space is its associahedral tiling. On each
chart, positive barycentric coefficients are indexed by a chain of faces. Boundary
identifications use twists along diagonals present in every face of that chain.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §§2.4, 5–6.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.CircularSplitNetworks

open Cslib.Bioinformatics.Phylogenetics.Splits (Compatible)

/-- Two sides are adjacent when their positions are neighbors modulo the polygon size.
This does not choose a direction around the polygon.

Derived here to characterize dihedral equivalence by the cyclic adjacency relation.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §3.2. -/
def adjacent {n : ℕ} (π : CircularOrder n) (x y : Fin (n + 1)) : Prop :=
  ((π.symm x).val + 1) % (n + 1) = (π.symm y).val ∨
  ((π.symm y).val + 1) % (n + 1) = (π.symm x).val

/-- Two presentations of a polygon order are the same up to rotation and reflection
when they give the same unordered side adjacencies.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §§2.4 and 3.2. -/
def DihedralEq {n : ℕ} (π ρ : CircularOrder n) : Prop := ∀ x y, adjacent π x y ↔ adjacent ρ x y

/-- Reflect the block of side positions `[i,j]` and fix every other position.

Derived here: reflecting a cut-off subpolygon reverses the order of its side labels.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §2.4 and Fig. 5. -/
def reflectWindow {n : ℕ} (i j k : Fin (n + 1)) : Fin (n + 1) :=
  if h : i ≤ k ∧ k ≤ j then ⟨i.val + j.val - k.val, by
    have hi : i.val ≤ k.val := h.1
    have hk := j.isLt
    omega⟩ else k

/-- A twist across a displayed diagonal that is noncrossing with every diagonal of
`S`. The cutting diagonal need not belong to `S`.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Theorem 3 and its Remark. -/
def IsTwist {n : ℕ} (S : Finset (InternalSplit n)) (d : InternalSplit n)
    (π ρ : CircularOrder n) : Prop :=
  (∀ s ∈ S, Compatible d.val s.val) ∧
    ∃ i j, (d.val = window π i j ∨ d.val = (window π i j)ᶜ) ∧
      ∀ k, ρ k = π (reflectWindow i j k)

/-- One move for comparing compatible polygon orders is a dihedral change of
presentation or a twist along a diagonal noncrossing with the entire split system.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Theorem 3 and its Remark. -/
def TwistMove {n : ℕ} (S : Finset (InternalSplit n)) (π ρ : CircularOrder n) : Prop :=
  DihedralEq π ρ ∨ ∃ d, IsTwist S d π ρ

/-- An associahedral face is specified by a noncrossing subset of the diagonals
of a fixed polygon. Including more diagonals makes the associahedral face smaller.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §§5.1 and 5.3. -/
def IsAssociahedralFace {n : ℕ} (π : CircularOrder n) (F : Finset (InternalSplit n)) : Prop :=
  F ⊆ chamber π ∧ ∀ d ∈ F, ∀ e ∈ F, Compatible d.val e.val

/-- The triangulations refining the given face: its noncrossing extensions with
`n-2` diagonals in a polygon with `n+1` sides.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §5.3, (5.3)–(5.4). -/
noncomputable def refinements {n : ℕ} (π : CircularOrder n) (F : Finset (InternalSplit n)) :
    Finset (Finset (InternalSplit n)) := by
  classical
  letI := Fintype.ofFinite (InternalSplit n)
  exact (chamber π).powersetCard (n - 2) |>.filter fun T =>
    F ⊆ T ∧ IsAssociahedralFace π T

/-- On a genuine face with a nonempty refinement set and at least four taxa, the
image coordinate is the fraction of refining triangulations containing the diagonal,
divided by the triangulation size.

Derived here by averaging the coordinates of the incident vertices. If the refinement
set is empty or `n - 2 = 0`, real division by zero returns zero; this is not a
normalized face barycenter.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, (5.3)–(5.4), Proposition 13. -/
noncomputable def faceBarycenter {n : ℕ} (π : CircularOrder n) (F : Finset (InternalSplit n))
    (d : InternalSplit n) : ℝ := by
  classical
  let T := refinements π F
  exact ((T.filter (fun s => d ∈ s)).card : ℝ) / (T.card * (n - 2 : ℕ) : ℝ)

/-- If the diagonal is already present and the face has a refining triangulation,
its barycentric coordinate is `1/(n-2)` for a polygon with `n+1` sides and `n ≥ 3`.

Derived here because every refining triangulation contains the original face.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Proposition 13, first case. -/
theorem faceBarycenter_of_present {n : ℕ} (hn : 3 ≤ n) (π : CircularOrder n)
    {F : Finset (InternalSplit n)} {d : InternalSplit n} (hd : d ∈ F)
    (hT : (refinements π F).Nonempty) : faceBarycenter π F d = 1 / (n - 2 : ℕ) := by
  classical
  have hsub (s : Finset (InternalSplit n)) (hs : s ∈ refinements π F) : d ∈ s := by
    unfold refinements at hs
    exact (Finset.mem_filter.mp hs).2.1 hd
  have hfilter : (refinements π F).filter (fun s => d ∈ s) = refinements π F :=
    Finset.filter_true_of_mem hsub
  have hc : ((refinements π F).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr hT)
  have hn' : ((n - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - 2 ≠ 0 by omega)
  dsimp [faceBarycenter]
  rw [hfilter]
  field_simp

/-- A chord with endpoints `i<j` cuts off the sides with positions in `[i,j)`.
The distinguished label may be on either side of this chord.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §§2.2–2.3. -/
def RepresentsChord {n : ℕ} (π : CircularOrder n) (d : InternalSplit n)
    (i j : Fin (n + 1)) : Prop :=
  i < j ∧ let A := (Finset.Ico i j).map π.toEmbedding; d.val = A ∨ d.val = Aᶜ

/-- The vertices of the region of a noncrossing face containing the proposed chord.
For each cut, keep the closed side containing both endpoints of the proposed chord.
This is used for a chord absent from the face that does not cross any of its chords.

Derived here to count the two polygon sizes in the Catalan formula.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Proposition 13, third case. -/
noncomputable def containingRegion {n : ℕ} (π : CircularOrder n)
    (F : Finset (InternalSplit n)) (i j : Fin (n + 1)) : Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter fun v => ∀ d ∈ F, ∀ a b, RepresentsChord π d a b →
    ((i ∈ Finset.Icc a b ∧ j ∈ Finset.Icc a b) → v ∈ Finset.Icc a b) ∧
    ((i ∉ Finset.Ioo a b ∧ j ∉ Finset.Ioo a b) → v ∉ Finset.Ioo a b)

/-- Barycentric subdivision of a labelled associahedron: nonnegative weights of
sum one, supported on a chain of noncrossing faces of one polygon.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §5.3, Proposition 11. -/
def IsFlagPoint {n : ℕ} (π : CircularOrder n) (weights : Finset (InternalSplit n) → ℝ) : Prop := by
  classical
  letI := Fintype.ofFinite (InternalSplit n)
  exact (∀ F, 0 ≤ weights F) ∧ (∑ F, weights F) = 1 ∧
    (∀ F, 0 < weights F → IsAssociahedralFace π F) ∧
    ∀ F G, 0 < weights F → 0 < weights G → F ⊆ G ∨ G ⊆ F

/-- The disjoint union of the barycentrically subdivided associahedral tiles,
retaining a presentation of the circular order on each tile.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Theorem 10 and Proposition 11. -/
abbrev AssociahedralCharts (n : ℕ) :=
  Σ π : CircularOrder n, {w : Finset (InternalSplit n) → ℝ // IsFlagPoint π w}

/-- The gluing relation on subdivided tiles: keep the same barycentric face weights,
and identify polygon orders related by dihedral re-presentation and twists across
cuts that belong to every positively weighted face.

Derived here: at a subdivision point, a twist must be available on its entire flag support.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Theorems 10 and 12. -/
def ModuliGlue {n : ℕ} (a b : AssociahedralCharts n) : Prop :=
  a.2.val = b.2.val ∧
    Relation.ReflTransGen (fun π ρ : CircularOrder n => DihedralEq π ρ ∨
      ∃ d, (∀ F, 0 < a.2.val F → d ∈ F) ∧
        ∀ F, 0 < a.2.val F → IsTwist F d π ρ) a.1 b.1

/-- The associahedral model of the compactified real genus-zero moduli space.
The quotient topology is inherited from the disjoint union of subdivided tiles.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Theorem 10. -/
abbrev RealModuliTiles (n : ℕ) := Quot (@ModuliGlue n)

/-- Extend the face-barycenter map affinely on each flag simplex, using its barycentric
weights. Each coordinate is indexed by the same global split throughout the tiles.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, (5.4), Proposition 11. -/
noncomputable def chartImage {n : ℕ} (a : AssociahedralCharts n) (d : InternalSplit n) : ℝ := by
  classical
  letI := Fintype.ofFinite (InternalSplit n)
  exact ∑ F, a.2.val F * faceBarycenter a.1 F d

end Domains.Biology.Phylogenetics.CircularSplitNetworks
