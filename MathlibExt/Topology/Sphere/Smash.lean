/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SpectraSource.CategoryTheory.Category.Pointed.Smash.Basic
public import Mathlib.Topology.Compactification.OnePoint.Sphere
-- Reuse the open-set collapse and the chart at a prescribed pole used for the cubical model.
import all MathlibExt.Topology.Homotopy.CubeBoundarySphere

/-! # The smash product of two marked spheres

The carrier is the pointed smash quotient on main. The topology is coinduced by its pair map;
no general topological smash functor or category of based spaces is defined here.
-/

noncomputable section

open Topology Set OnePoint Metric
open scoped OnePoint

universe u

namespace AlgebraicTopology.SphereSmash

section Product

variable {X Y : Type u}

private def pair : OnePoint X × OnePoint Y → OnePoint (X × Y) := fun w ↦
  w.1.elim ∞ (fun x ↦ w.2.elim ∞ (fun y ↦ ↑(x, y)))

private lemma pair_right (x : OnePoint X) : pair (x, (∞ : OnePoint Y)) = ∞ := by cases x <;> rfl

private abbrev put (z : X × Y) : OnePoint X × OnePoint Y := (↑z.1, ↑z.2)

variable [TopologicalSpace X] [TopologicalSpace Y]

private lemma cont_pair [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y] :
    Continuous (pair (X := X) (Y := Y)) := by
  let j := put (X := X) (Y := Y)
  let U := Set.range j
  have hj : IsOpenEmbedding j := OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe
  let e := hj.isEmbedding.toHomeomorph
  let f := Cube.collapseOutside U hj.isOpen_range
  let g := e.symm.onePointCongr
  have he (z : OnePoint X × OnePoint Y) : g (f z) = pair z := by
    classical
    by_cases hz : z ∈ U
    · obtain ⟨v, rfl⟩ := hz
      have h : f (j v) = (↑(e v) : OnePoint U) := by
        change (if hv : j v ∈ U then OnePoint.some (⟨j v, hv⟩ : U) else ∞) = _
        rw [dite_eq_left (show j v ∈ U from ⟨v, rfl⟩)]
        rfl
      rw [h]
      change OnePoint.some (e.symm (e v)) = pair (put v)
      rw [e.symm_apply_apply]
      rfl
    · have h : f z = ∞ := by
        change (if hm : z ∈ U then OnePoint.some (⟨z, hm⟩ : U) else ∞) = _
        rw [dite_eq_right hz]
      rw [h]
      change ∞ = pair z
      obtain ⟨x, y⟩ := z
      cases x with
      | infty => rfl
      | coe x => cases y with
        | infty => rfl
        | coe y => exact (hz ⟨(x, y), rfl⟩).elim
  exact (g.continuous.comp f.continuous).congr he

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]

private abbrev mk (a : A) (b : B) (z : A × B) :=
  Pointed.smash.mk (X := Pointed.of a) (Y := Pointed.of b) z.1 z.2

private def Q (a : A) (b : B) := (Pointed.smash (Pointed.of a) (Pointed.of b)).X

private instance (a : A) (b : B) : TopologicalSpace (Q a b) := .coinduced (mk a b) inferInstance

private lemma qmap (a : A) (b : B) : IsQuotientMap (X := A × B) (Y := Q a b) (mk a b) :=
  ⟨⟨rfl⟩, Pointed.smash.mk_surjective⟩

variable (p : OnePoint X ≃ₜ A) (q : OnePoint Y ≃ₜ B) {a : A} {b : B}
  (ha : p ∞ = a) (hb : q ∞ = b)

private def desc : Q a b → OnePoint (X × Y) :=
  (Pointed.smash.lift (X := Pointed.of a) (Y := Pointed.of b)
    (Z := Pointed.of (∞ : OnePoint (X × Y)))
    (fun x y ↦ pair (p.symm x, q.symm y)) (fun y ↦ by
      change pair (p.symm a, _) = ∞
      rw [← ha, p.symm_apply_apply]
      rfl) (fun x ↦ by
      change pair (_, q.symm b) = ∞
      rw [← hb, q.symm_apply_apply]
      apply pair_right)).toFun

private lemma normalized (x : OnePoint X) (y : OnePoint Y) :
    desc p q ha hb (mk a b (p x, q y)) = pair (x, y) := by
  unfold desc mk
  rw [Pointed.smash.lift_mk]
  dsimp only
  rw [p.symm_apply_apply, q.symm_apply_apply]

private def inverse : OnePoint (X × Y) → Q a b := fun z ↦
  z.elim (mk a b (a, b)) (fun v ↦ mk a b (p ↑v.1, q ↑v.2))

private def equiv : Q a b ≃ OnePoint (X × Y) where
  toFun := desc p q ha hb
  invFun := inverse p q
  left_inv z := by
    obtain ⟨⟨i, j⟩, rfl⟩ := (qmap a b).surjective z
    obtain ⟨x, rfl⟩ := p.surjective i
    obtain ⟨y, rfl⟩ := q.surjective j
    rw [normalized]
    cases x with
    | infty =>
      change mk a b (a, b) = mk a b (p ∞, q y)
      rw [ha]
      exact (Pointed.smash.mk_point_left _).trans (Pointed.smash.mk_point_left _).symm
    | coe x => cases y with
      | infty =>
        change mk a b (a, b) = mk a b (p ↑x, q ∞)
        rw [hb]
        exact (Pointed.smash.mk_point_right _).trans (Pointed.smash.mk_point_right _).symm
      | coe y => rfl
  right_inv z := by
    cases z with
    | infty =>
      have h := normalized p q ha hb ∞ ∞
      rw [ha, hb] at h
      exact h
    | coe v => exact normalized p q ha hb ↑v.1 ↑v.2

private def homeo [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y] :
    Q a b ≃ₜ OnePoint (X × Y) := by
  have : CompactSpace A := p.compactSpace
  have : CompactSpace B := q.compactSpace
  have : CompactSpace (Q a b) := (qmap a b).surjective.compactSpace (qmap a b).continuous
  apply Continuous.homeoOfEquivCompactToT2 (f := equiv p q ha hb)
  apply (qmap a b).continuous_iff.mpr
  have h : (equiv p q ha hb) ∘ mk a b = pair ∘ Prod.map p.symm q.symm := by
    funext z
    obtain ⟨i, j⟩ := z
    obtain ⟨x, rfl⟩ := p.surjective i
    obtain ⟨y, rfl⟩ := q.surjective j
    exact (normalized p q ha hb x y).trans (by simp)
  rw [h]
  exact cont_pair.comp (p.symm.continuous.prodMap q.symm.continuous)

/-- **One-point compactification of a product as a smash quotient.**

For locally compact Hausdorff spaces, the smash of their one-point compactifications, marked
at infinity and equipped with the quotient topology, is homeomorphic to the one-point
compactification of their product. Empty or already compact factors are allowed.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=154),
§6.10, Corollary 6.36, printed p. 137, for spheres. The compactification statement is derived
here. -/
public def compactificationHomeomorph [T2Space X] [LocallyCompactSpace X] [T2Space Y]
    [LocallyCompactSpace Y] :
    @Homeomorph (Pointed.smash (Pointed.of (∞ : OnePoint X)) (Pointed.of (∞ : OnePoint Y))).X
      (OnePoint (X × Y)) (.coinduced (fun z : OnePoint X × OnePoint Y ↦ Pointed.smash.mk
        (X := Pointed.of (∞ : OnePoint X)) (Y := Pointed.of (∞ : OnePoint Y)) z.1 z.2)
        inferInstance) inferInstance :=
  homeo (Homeomorph.refl _) (Homeomorph.refl _) rfl rfl

/-- **Finite pairs keep their coordinates in the compactified product.**

The compactification comparison sends a pair of ordinary points to that same ordered pair
in the finite part of the compactified product. In particular distinct finite pairs remain
distinct, even when either original space is compact.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=154),
§6.10, Corollary 6.36, printed p. 137, for spheres; the finite-pair formula is derived here. -/
public theorem compactificationHomeomorph_mk [T2Space X] [LocallyCompactSpace X] [T2Space Y]
    [LocallyCompactSpace Y] (x : X) (y : Y) :
    compactificationHomeomorph (Pointed.smash.mk (X := Pointed.of (∞ : OnePoint X))
      (Y := Pointed.of (∞ : OnePoint Y)) (↑x) (↑y)) = (↑(x, y) : OnePoint (X × Y)) :=
  normalized (Homeomorph.refl (OnePoint X)) (Homeomorph.refl (OnePoint Y)) rfl rfl ↑x ↑y

/-- **The collapsed wedge is the point at infinity.**

In the compactification comparison, the basepoint of the smash quotient corresponds to
infinity in the compactification of the product, including when one original space is empty.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=154),
§6.10, Corollary 6.36, printed p. 137, for spheres; the compactification normalization is derived
here. -/
public theorem compactificationHomeomorph_point [T2Space X] [LocallyCompactSpace X] [T2Space Y]
    [LocallyCompactSpace Y] : compactificationHomeomorph
      (Pointed.smash (Pointed.of (∞ : OnePoint X)) (Pointed.of (∞ : OnePoint Y))).point =
      (∞ : OnePoint (X × Y)) := by
  rw [Pointed.smash.point_def]
  exact normalized (Homeomorph.refl _) (Homeomorph.refl _) rfl rfl ∞ ∞

end Product

private abbrev E (n : ℕ) := Fin n → ℝ
local notation "𝕊(" n ")" => sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- **Compactified Euclidean coordinates at a chosen sphere pole.**

For a marked unit $n$-sphere, its complement of the marked point has an $n$-coordinate
Euclidean chart, completed by sending infinity to that point. Coordinates use a choice of
orthonormal basis; no orientation is prescribed.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=154),
§6.10, Corollary 6.36, printed p. 137. The chosen coordinates implementing the comparison are
from the ATLAS cubical sphere model and Mathlib’s stereographic homeomorphism. -/
public def poleChart {n : ℕ} (a : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    OnePoint (Fin n → ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  Cube.euclideanPoleHomeo a

/-- **Infinity in compactified sphere coordinates is the specified pole.**

Completing the Euclidean chart of a unit sphere sends its one added point to the chosen
mark, not to a pole selected independently of that mark.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=154),
§6.10, Corollary 6.36, printed p. 137; the pole normalization is derived from the chart used here.
-/
public theorem poleChart_infty {n : ℕ} (a : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    poleChart a ∞ = a := by exact Eq.refl _

/-- **The smash of two marked spheres is a sphere of their summed dimensions.**

For any $i,j\geq0$, collapse both marked coordinate axes in $S^i\times S^j$ to a single
point. This quotient, with its ordinary quotient topology, is homeomorphic to $S^{i+j}$,
sending the collapsed point to any prescribed target pole. This is a based homeomorphism,
not only a homotopy equivalence. The zero-dimensional sphere is included.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=154),
§6.10, Corollary 6.36, printed p. 137, for the smash of spheres. The explicit comparison in the
three chosen pole charts is derived here. -/
public def sphereHomeomorph {i j : ℕ} (a : sphere (0 : EuclideanSpace ℝ (Fin (i + 1))) 1)
    (b : sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1)
    (c : sphere (0 : EuclideanSpace ℝ (Fin ((i + j) + 1))) 1) :
    @Homeomorph (Pointed.smash (Pointed.of a) (Pointed.of b)).X
      (sphere (0 : EuclideanSpace ℝ (Fin ((i + j) + 1))) 1)
      (.coinduced (fun z : 𝕊(i) × 𝕊(j) ↦ Pointed.smash.mk (X := Pointed.of a)
        (Y := Pointed.of b) z.1 z.2) inferInstance) inferInstance :=
  ((homeo (poleChart a) (poleChart b) (poleChart_infty a) (poleChart_infty b)).trans
    (Fin.appendHomeomorph i j).onePointCongr).trans (poleChart c)

private lemma sphere_pair {i j : ℕ} (a : 𝕊(i)) (b : 𝕊(j)) (c : 𝕊(i + j))
    (x : OnePoint (E i)) (y : OnePoint (E j)) :
    sphereHomeomorph a b c (mk a b (poleChart a x, poleChart b y)) =
      poleChart c ((Fin.appendHomeomorph i j).onePointCongr (pair (x, y))) :=
  congrArg (fun z ↦ poleChart c ((Fin.appendHomeomorph i j).onePointCongr z))
    (normalized (poleChart a) (poleChart b) (poleChart_infty a) (poleChart_infty b) x y)

/-- **Smashing two finite sphere coordinates concatenates their blocks.**

Away from the two marked axes, write the first sphere point in $i$ Euclidean coordinates
and the second in $j$. The smash comparison takes their class to the target chart with the
first block followed by the second. Swapping factors therefore swaps the coordinate blocks.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=154),
§6.10, Corollary 6.36, printed p. 137; the ordered block formula is derived here. -/
public theorem sphereHomeomorph_finite {i j : ℕ} (a : 𝕊(i)) (b : 𝕊(j)) (c : 𝕊(i + j))
    (x : Fin i → ℝ) (y : Fin j → ℝ) :
    sphereHomeomorph a b c (Pointed.smash.mk (X := Pointed.of a) (Y := Pointed.of b)
      (poleChart a ↑x) (poleChart b ↑y)) = poleChart c ↑(Fin.append x y) :=
  sphere_pair a b c x y

/-- **The smash homeomorphism preserves the prescribed basepoints.**

The distinguished class of the two marked axes maps to the chosen mark on the unit sphere
of dimension $i+j$. In particular, for $i=1$ this is the based reduced suspension of $S^j$.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=154),
§6.10, Definition 6.34, Proposition 6.35 (suspension clause) and Corollary 6.36, printed p. 137. -/
public theorem sphereHomeomorph_point {i j : ℕ} (a : 𝕊(i)) (b : 𝕊(j)) (c : 𝕊(i + j)) :
    sphereHomeomorph a b c (Pointed.smash (Pointed.of a) (Pointed.of b)).point = c := by
  have h := sphere_pair a b c ∞ ∞
  rw [poleChart_infty, poleChart_infty] at h
  exact ((congrArg (sphereHomeomorph a b c) (Pointed.smash.mk_point_left b)).symm.trans h).trans
    (poleChart_infty c)

/-- **Exactly the marked axes map to the target sphere pole.**

A pair of sphere points has image the target pole in the smash homeomorphism if and only if
the first point is its mark or the second point is its mark. All other pair classes stay off
the pole, also when one or both spheres have dimension zero.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=154),
§6.10, Corollary 6.36, printed p. 137; the exact pole fiber follows here from the smash quotient. -/
public theorem sphereHomeomorph_eq_pole_iff {i j : ℕ} (a : 𝕊(i)) (b : 𝕊(j)) (c : 𝕊(i + j))
    (x : 𝕊(i)) (y : 𝕊(j)) : sphereHomeomorph a b c
      (Pointed.smash.mk (X := Pointed.of a) (Y := Pointed.of b) x y) = c ↔ x = a ∨ y = b := by
  let e : Q a b ≃ₜ 𝕊(i + j) := sphereHomeomorph a b c
  have hp : e (Pointed.smash (Pointed.of a) (Pointed.of b)).point = c :=
    sphereHomeomorph_point a b c
  change e (mk a b (x, y)) = c ↔ _
  constructor
  · intro h
    exact Pointed.smash.mk_eq_point_iff.mp (e.injective (h.trans hp.symm))
  · intro h
    exact (congrArg e (Pointed.smash.mk_eq_point_iff.mpr h)).trans hp


/-- **The map from the product of two spheres onto their smash sphere is quotient.**

For any two nonnegative sphere dimensions, the map on pairs obtained by the marked sphere
comparison is a quotient map onto the target unit sphere. Thus the target has precisely the
topology of the product with its marked axes collapsed, not just the same underlying set.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=154),
§6.10, Corollary 6.36, printed p. 137; the quotient-map form follows here from the comparison. -/
public theorem isQuotientMap_sphereProduct {i j : ℕ} (a : 𝕊(i)) (b : 𝕊(j)) (c : 𝕊(i + j)) :
    IsQuotientMap (fun z : 𝕊(i) × 𝕊(j) ↦ sphereHomeomorph a b c
      (Pointed.smash.mk (X := Pointed.of a) (Y := Pointed.of b) z.1 z.2)) := by
  let e : Q a b ≃ₜ 𝕊(i + j) := sphereHomeomorph a b c
  exact e.isQuotientMap.comp (qmap a b)

end AlgebraicTopology.SphereSmash
