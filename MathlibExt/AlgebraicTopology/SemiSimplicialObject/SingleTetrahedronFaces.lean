/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import Mathlib.Tactic

/-! # The ordered face quotient of a single tetrahedron -/
public noncomputable section

open Function Set Topology CategoryTheory Convexity
namespace SingleTetrahedron
local notation "Par" k:arg => StdSimplex ℝ (Fin (k + 1))
local notation "Emb" k:arg => Fin (k + 1) ↪o Fin 4
local notation "skip" j:arg => Fin.succAboveOrderEmb j
-- Pair corresponding ordered subfaces, not arbitrary faces of the same dimension.
inductive Pair {k : ℕ} : Emb k → Emb k → Prop
  | first (e : Fin (k + 1) ↪o Fin 3) :
    Pair (e.trans (skip (0 : Fin 4))) (e.trans (skip (1 : Fin 4)))
  | last (e : Fin (k + 1) ↪o Fin 3) :
    Pair (e.trans (skip (2 : Fin 4))) (e.trans (skip (3 : Fin 4)))

abbrev Cell (k : ℕ) :=
  Quot (@Pair k)

@[expose]
def project {k : ℕ} (e : Emb k) : Cell k :=
  Quot.mk _ e

lemma project_onto (k : ℕ) : Surjective (@project k) :=
  Quot.exists_rep

def restrict {k n : ℕ} (g : Fin (k + 1) ↪o Fin (n + 1)) : Cell n → Cell k :=
  Quot.lift (fun e ↦ project (g.trans e))
    (by
      intro a b h
      cases h with
      | first e => exact Quot.sound (Pair.first (g.trans e))
      | last e => exact Quot.sound (Pair.last (g.trans e)))

lemma restrict_project {k n : ℕ} (g : Fin (k + 1) ↪o Fin (n + 1)) (e : Emb n) :
    restrict g (project e) = project (g.trans e) := by unfold restrict project; rfl

@[expose]
def cells : CategoryTheory.SemiSimplicialObject (Type) where
  obj a := Cell a.unop.len
  map f := ↾(restrict (SemiSimplexCategory.homEquiv f.unop))
  map_id a := by
    apply ConcreteCategory.hom_ext; intro p
    obtain ⟨e, rfl⟩ := project_onto _ p; change restrict _ (project e) = project e
    rw [restrict_project]; rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro p
    obtain ⟨e, rfl⟩ := project_onto _ p
    change
      restrict (SemiSimplexCategory.homEquiv (f ≫ g).unop) (project e) =
        restrict _ (restrict _ (project e))
    rw [unop_comp, SemiSimplexCategory.homEquiv_comp, restrict_project,
      restrict_project, restrict_project]
    rfl

inductive Gluing : Par 3 → Par 3 → Prop
  | first (w : Par 2) : Gluing (w.map (skip (0 : Fin 4))) (w.map (skip (1 : Fin 4)))
  | last (w : Par 2) : Gluing (w.map (skip (2 : Fin 4))) (w.map (skip (3 : Fin 4)))

abbrev Space :=
  Quot Gluing

@[expose]
def point : C(Par 3, Space) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

lemma point_onto : Surjective point :=
  Quot.exists_rep

lemma face_pairs (w : Par 2) :
    point (w.map (skip (0 : Fin 4))) = point (w.map (skip (1 : Fin 4))) ∧
      point (w.map (skip (2 : Fin 4))) = point (w.map (skip (3 : Fin 4))) :=
  ⟨Quot.sound (Gluing.first w), Quot.sound (Gluing.last w)⟩

private def rawChart {k : ℕ} (e : Emb k) : C(Par k, Space) :=
  point.comp ⟨StdSimplex.map e, StdSimplex.continuous_map ℝ e⟩

private lemma map_twice {l k : ℕ} (g : Fin (l + 1) ↪o Fin (k + 1)) (e : Emb k)
    (w : Par l) : w.map (g.trans e) = (w.map g).map e :=
  StdSimplex.map_comp w g e

def chart {k : ℕ} (c : Cell k) : C(Par k, Space) :=
  Quot.lift rawChart
    (by
      intro a b h; apply ContinuousMap.ext; intro w
      cases h with
      | first e =>
        change
          point (w.map (e.trans (skip (0 : Fin 4)))) =
            point (w.map (e.trans (skip (1 : Fin 4))))
        rw [map_twice, map_twice]; exact (face_pairs _).1
      | last e =>
        change
          point (w.map (e.trans (skip (2 : Fin 4)))) =
            point (w.map (e.trans (skip (3 : Fin 4))))
        rw [map_twice, map_twice]; exact (face_pairs _).2)
    c

lemma chart_project {k : ℕ} (e : Emb k) (w : Par k) :
    chart (project e) w = point (w.map e) := by unfold chart project rawChart; rfl

lemma chart_restrict {k n : ℕ} (c : Cell n) (g : Fin (k + 1) ↪o Fin (n + 1))
    (w : Par k) : chart (restrict g c) w = chart c (w.map g) := by
  obtain ⟨e, rfl⟩ := project_onto _ c
  rw [restrict_project, chart_project, chart_project, map_twice]

@[expose]
def top : Cell 3 :=
  project (.refl _)

lemma top_point (w : Par 3) : chart top w = point w := by
  rw [top, chart_project]
  exact congrArg point (StdSimplex.map_id w)

local notation "Pieces" => (Σ k, Σ _ : Cell k, Par k)
inductive Boundary : Pieces → Pieces → Prop
  | face {k n : ℕ} (c : Cell n) (e : Fin (k + 1) ↪o Fin (n + 1)) (w : Par k) :
    Boundary ⟨k, restrict e c, w⟩ ⟨n, c, w.map e⟩

abbrev Realization :=
  Quot Boundary

def piece {k : ℕ} (c : Cell k) (w : Par k) : Realization :=
  Quot.mk _ ⟨k, c, w⟩

lemma piece_face {k n : ℕ} (c : Cell n) (e : Fin (k + 1) ↪o Fin (n + 1))
    (w : Par k) : piece (restrict e c) w = piece c (w.map e) :=
  Quot.sound (Boundary.face c e w)

private def read : C(Realization, Space) := by
  let f : C(Pieces, Space) :=
    ⟨fun p ↦ chart p.2.1 p.2.2,
      continuous_sigma (fun _ ↦ continuous_sigma (fun c ↦ (chart c).continuous))⟩
  exact
    ⟨Quot.lift f
        (fun a b h ↦ by
          cases h with
          | face c e w => exact chart_restrict c e w),
      continuous_quot_lift _ f.continuous⟩

private lemma restrict_top {k : ℕ} (e : Emb k) : restrict e top = project e := rfl

private lemma glueTop (w : Par 2) (i j : Fin 4)
    (h : project (skip i) = project (skip j)) :
    piece top (w.map (skip i)) = piece top (w.map (skip j)) := by
  rw [← piece_face, ← piece_face, restrict_top, restrict_top, h]

private def writeBack : C(Space, Realization) := by
  let f : C(Par 3, Realization) :=
    ⟨piece top, continuous_quot_mk.comp (continuous_sigmaMk.comp continuous_sigmaMk)⟩
  exact
    ⟨Quot.lift f
        (fun a b h ↦ by
          cases h with
          | first w => exact glueTop w 0 1 (Quot.sound (Pair.first (.refl _)))
          | last w => exact glueTop w 2 3 (Quot.sound (Pair.last (.refl _)))),
      continuous_quot_lift _ f.continuous⟩

/-- **The face-label realization is the tetrahedron with the two face pairs glued.**

In the ordered tetrahedron, pair faces $023$ and $123$ and pair $012$ and $013$, preserving
the vertex order in each pair. Realize the resulting semisimplicial labels by taking one
standard simplex per label and identifying its faces by the order-preserving injections.
This realization is homeomorphic to the topological quotient of the single tetrahedron
by the two generating face identifications.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 7, printed p. 131. -/
def realizationHomeo : Realization ≃ₜ Space where
  toFun := read
  invFun := writeBack
  left_inv z := by
    obtain ⟨⟨k, c, w⟩, rfl⟩ := Quot.exists_rep z
    obtain ⟨e, rfl⟩ := project_onto _ c
    change writeBack (chart (project e) w) = piece (project e) w; rw [chart_project]
    exact (piece_face top e w).symm
  right_inv z := by obtain ⟨w, rfl⟩ := point_onto z; exact top_point w
  continuous_toFun := read.continuous
  continuous_invFun := writeBack.continuous

lemma realization_piece {k : ℕ} (c : Cell k) (w : Par k) :
    realizationHomeo (piece c w) = chart c w := by
  unfold realizationHomeo read piece; rfl

end SingleTetrahedron
