/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Topology.TDA.RipsCech
public import MathlibExt.Topology.TDA.PersistenceModule
public import MathlibExt.AlgebraicTopology.Barcodes.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.Homotopy.Basic

/-!
# Functorial Dowker persistence of two finite point clouds

A simplex on one side of a distance matrix needs a *single* witness on the other side.
Interchanging rows and columns changes the complexes, but preserves their persistent homology.
We use the real scale line, extending the filtration by the empty complex below zero. This lets
finite bars and essential bars be read as intervals of the usual real-indexed persistence module.

Source: B. J. Stolz et al., *Relational Persistent Homology for Multispecies Data with
Application to the Tumor Microenvironment*, Bulletin of Mathematical Biology (2024), §§3–4,
Definition 4 and Theorem 2, doi:10.1007/s11538-024-01353-6.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open MathlibExt.Topology.TDA MetaMathlibExt

universe u

namespace MathlibExt.Topology.DowkerPersistence

/-- The row complex of a cross-distance matrix at a closed threshold. By `mem_nerve`, its faces
are the nonempty finite sets `s` for which some `v` satisfies `d u v ≤ r` for *every* `u ∈ s`.
In particular even a singleton must have a witness. The column complex uses the transpose. -/
def rowComplex {U V : Type u} (d : U → V → ℝ) (r : ℝ) : PreAbstractSimplicialComplex U :=
  MathlibExt.Topology.TDA.nerve fun u => {v | d u v ≤ r}

theorem mem_rowComplex_of_le {U V : Type u} {d : U → V → ℝ} {r s : ℝ} {σ : Finset U}
    (hrs : r ≤ s) (hσ : σ ∈ rowComplex d r) : σ ∈ rowComplex d s := by
  obtain ⟨hne, v, hv⟩ := hσ
  exact ⟨hne, v, fun u hu => le_trans (hv u hu) hrs⟩

/-- Barycentric realization: a probability vector on the finite potential vertex set belongs to
`|K|` precisely when the support of its weights is a face. The topology is the subspace topology
of the real standard simplex; a vertex not belonging to any face contributes no points. -/
abbrev realization {U : Type u} (K : PreAbstractSimplicialComplex U) :=
  {p : Convexity.StdSimplex ℝ U // p.weights.support ∈ K}

/-- The realized Dowker filtration. Each structure map is the actual subspace inclusion:
it preserves every barycentric coordinate and only changes the proof of face membership. -/
noncomputable def rowFiltration {U V : Type u} [Fintype U] (d : U → V → ℝ) : ℝ ⥤ TopCat.{u} where
  obj r := TopCat.of (realization (rowComplex d r))
  map {r s} h := TopCat.ofHom
    ⟨fun p => ⟨p.val, mem_rowComplex_of_le (d := d) (leOfHom h) p.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  map_id _ := by apply TopCat.ext; intro p; rfl
  map_comp _ _ := by apply TopCat.ext; intro p; rfl

/-- The support `[birth, death)` of a persistence bar, also when `death = ⊤`. -/
def lifespan (b : PersistenceBar) : Set ℝ :=
  {r | b.birth ≤ r ∧ (r : WithTop ℝ) < b.death}

/-- `D` lists exactly the bars of a finite interval decomposition of `P` in degree `k`.
Enumeration by `Fin n` retains multiplicity, including repeated endpoints. The isomorphism is
in the functor category, not a collection of vector-space isomorphisms at individual scales. -/
def IsDegreeDiagram {F : Type u} [Field F] (P : ℝ ⥤ ModuleCat.{u} F) (k : ℕ) (D : Barcode) : Prop :=
  ∃ (n : ℕ) (b : Fin n → PersistenceBar) (hI : ∀ i, (lifespan (b i)).OrdConnected),
    D = (Finset.univ : Finset (Fin n)).val.map b ∧ (∀ i, (b i).degree = k) ∧
      Nonempty (P ≅ ∐ fun i => intervalModule F (lifespan (b i)) (hI i))

/-- **Functorial Dowker theorem for finite point clouds.** Let `X` and `Y` be the realized row
and column filtrations of the same cross-distance matrix. There are homotopy inverse maps at
each scale. Their forward maps commute up to homotopy with *every* scale inclusion. In every
degree and over every field those same maps induce the components of a natural isomorphism of
persistent homology modules. Both modules have the same unique persistence diagram, as a
multiset of positive-length birth–death intervals, including intervals of infinite length. -/
theorem_wanted functorialDowkerPersistence {M : Type u} [MetricSpace M] (U V : Finset M) :
    let d : (↥U) → (↥V) → ℝ := fun u v => dist (u : M) (v : M)
    let X := rowFiltration d
    let Y := rowFiltration (fun v u => d u v)
    ∃ (f : ∀ r, X.obj r ⟶ Y.obj r) (g : ∀ r, Y.obj r ⟶ X.obj r),
      (∀ r, (f r ≫ g r).hom.Homotopic (ContinuousMap.id (X.obj r)) ∧
        (g r ≫ f r).hom.Homotopic (ContinuousMap.id (Y.obj r))) ∧
      (∀ (r s : ℝ) (hrs : r ≤ s),
        (X.map (homOfLE hrs) ≫ f s).hom.Homotopic (f r ≫ Y.map (homOfLE hrs)).hom) ∧
      ∀ (F : Type u) [Field F] (k : ℕ),
        let H : TopCat.{u} ⥤ ModuleCat.{u} F :=
          (singularHomologyFunctor (ModuleCat.{u} F) k).obj (ModuleCat.of F F)
        (∃ e : (X ⋙ H) ≅ (Y ⋙ H), ∀ r, e.hom.app r = H.map (f r)) ∧
        ∃ D : Barcode, ∀ E : Barcode,
          (IsDegreeDiagram (X ⋙ H) k E ↔ E = D) ∧ (IsDegreeDiagram (Y ⋙ H) k E ↔ E = D)

end MathlibExt.Topology.DowkerPersistence
