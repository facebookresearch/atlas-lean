/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/cube.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.GeometryLemmas
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Reduction of the colouring problem to cubic maps

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`cube.v`).

For a hypermap `G`, the hypermap `G.cube` splits every dart `x` of `G` into six darts
`(o, x)`, `o : CubeTag`. It is plain and cubic, it has one face for each edge, node and face of
`G`, and it has the genus of `G`; it is bridgeless exactly when `G` is, and a four-colouring of
`G.cube` restricts to one of `G`. This reduces the four colour theorem for hypermaps to plain
cubic hypermaps.

## Main definitions

* `CubeTag`: the six copies of a dart (Gonthier's `cube_tag`).
* `Hypermap.cube`: the cubic map of `G`.

## Main statements

* `Hypermap.plain_cube`, `Hypermap.cubic_cube`.
* `Hypermap.genus_cube`, `Hypermap.planar_cube`: `G.cube` has the genus of `G`.
* `Hypermap.bridgeless_cube`: `G.cube` is bridgeless exactly when `G` is.
* `Hypermap.cube_colorable`: a four-colouring of `G.cube` gives one of `G`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- The six copies of a dart in the cubic map (Gonthier's `cube_tag`, constructors
`CTn, CTen, CTf, CTnf, CTe, CTfe`). -/
inductive CubeTag where
  /-- The copy `CTn`. -/
  | n
  /-- The copy `CTen`. -/
  | en
  /-- The copy `CTf`. -/
  | f
  /-- The copy `CTnf`. -/
  | nf
  /-- The copy `CTe`. -/
  | e
  /-- The copy `CTfe`. -/
  | fe
  deriving DecidableEq, Repr

/-- The six tags, enumerated. -/
instance : Fintype CubeTag where
  elems := {.n, .en, .f, .nf, .e, .fe}
  complete x := by cases x <;> simp

/-- There are six cube tags. -/
theorem card_cubeTag : Fintype.card CubeTag = 6 := rfl

namespace Hypermap

variable (G : Hypermap)

/-- The edge permutation of the cubic map (Gonthier's `cube_edge`). -/
def cubeEdge : CubeTag × G.Dart → CubeTag × G.Dart
  | (.n, x) => (.fe, x)
  | (.en, x) => (.nf, G.edge x)
  | (.f, x) => (.e, G.node (G.face x))
  | (.nf, x) => (.en, G.node (G.face x))
  | (.e, x) => (.f, G.edge x)
  | (.fe, x) => (.n, x)

/-- The node permutation of the cubic map (Gonthier's `cube_node`). -/
def cubeNode : CubeTag × G.Dart → CubeTag × G.Dart
  | (.n, x) => (.en, G.node x)
  | (.en, x) => (.fe, x)
  | (.f, x) => (.nf, G.edge x)
  | (.nf, x) => (.e, G.node (G.face x))
  | (.e, x) => (.f, x)
  | (.fe, x) => (.n, G.face (G.edge x))

/-- The face permutation of the cubic map (Gonthier's `cube_face`). -/
def cubeFace : CubeTag × G.Dart → CubeTag × G.Dart
  | (.n, x) => (.en, x)
  | (.en, x) => (.f, x)
  | (.f, x) => (.nf, x)
  | (.nf, x) => (.n, G.face x)
  | (.e, x) => (.e, G.edge x)
  | (.fe, x) => (.fe, G.node x)

/-- The cubic map of `G` (Gonthier's `cube`): darts `CubeTag × G.Dart`, with `edge`, `node` and
`face` given by `cubeEdge`, `cubeNode` and `cubeFace`. -/
abbrev cube : Hypermap where
  Dart := CubeTag × G.Dart
  edge := G.cubeEdge
  node := G.cubeNode
  face := G.cubeFace
  node_face_edge u := by
    rcases u with ⟨o, x⟩
    cases o <;> simp [cubeEdge, cubeNode, cubeFace, face_edge_node, edge_node_face,
      G.node_face_edge]

@[simp] theorem cube_edge (u : G.cube.Dart) : G.cube.edge u = G.cubeEdge u := rfl

@[simp] theorem cube_node (u : G.cube.Dart) : G.cube.node u = G.cubeNode u := rfl

@[simp] theorem cube_face (u : G.cube.Dart) : G.cube.face u = G.cubeFace u := rfl

/-- The cubic map `G.cube` is plain. -/
theorem plain_cube : G.cube.Plain := by
  intro u
  change G.cubeEdge (G.cubeEdge u) = u ∧ G.cubeEdge u ≠ u
  rcases u with ⟨o, x⟩
  cases o <;> simp [cubeEdge, edge_node_face, G.node_face_edge]

/-- The cubic map `G.cube` is cubic. -/
theorem cubic_cube : G.cube.Cubic := by
  intro u
  change G.cubeNode (G.cubeNode (G.cubeNode u)) = u ∧ G.cubeNode u ≠ u
  rcases u with ⟨o, x⟩
  cases o <;> simp [cubeNode, face_edge_node, edge_node_face, G.node_face_edge]

/-- A four-colouring of `G.cube` restricts to `G` along the copy `CTnf`. -/
theorem cube_colorable (h : G.cube.FourColorable) : G.FourColorable := by
  obtain ⟨k, hE, hF⟩ := h
  refine ⟨fun x => k (.nf, x), fun x => ?_, fun x => ?_⟩
  · have h1 : k (.en, x) ≠ k (.nf, G.edge x) := by
      have := hE (.nf, G.edge x)
      simpa [cubeEdge, G.node_face_edge] using this
    have h2 : k (.en, x) = k (.nf, x) := (hF (.en, x)).symm.trans (hF (.f, x)).symm
    rw [h2] at h1
    exact fun h => h1 h.symm
  · exact (hF (.f, _)).trans ((hF (.en, _)).trans ((hF (.n, _)).trans (hF (.nf, x))))

/-! ### Face orbits of the cubic map -/

/-- The orbit classes of `G` indexing the faces of `G.cube`: edge orbits, node orbits and face
orbits. -/
noncomputable abbrev CubeOrbit : Type :=
  Quotient (Equiv.Perm.SameCycle.setoid G.edgePerm) ⊕
    (Quotient (Equiv.Perm.SameCycle.setoid G.nodePerm) ⊕
      Quotient (Equiv.Perm.SameCycle.setoid G.facePerm))

/-- The orbit of `G` corresponding to the face of a dart of `G.cube`: the edge orbit of `x`
for `(CTe, x)`, the node orbit of `x` for `(CTfe, x)`, and the face orbit of `x` otherwise. -/
noncomputable def cubeOrbit : CubeTag × G.Dart → G.CubeOrbit
  | (.e, x) => .inl ⟦x⟧
  | (.fe, x) => .inr (.inl ⟦x⟧)
  | (_, x) => .inr (.inr ⟦x⟧)

/-- `cubeOrbit` is invariant under the face permutation of `G.cube`. -/
theorem cubeOrbit_face (u : G.cube.Dart) : G.cubeOrbit (G.cube.facePerm u) = G.cubeOrbit u := by
  rcases u with ⟨o, x⟩
  cases o
  · rfl
  · rfl
  · rfl
  · exact congrArg (fun q => Sum.inr (Sum.inr q))
      (Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)))
  · exact congrArg Sum.inl
      (Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)))
  · exact congrArg (fun q => Sum.inr (Sum.inl q))
      (Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)))

/-- On darts tagged `e`, the `k`-th power of the face permutation of `G.cube` is the `k`-th power of
the edge permutation of `G`. -/
theorem cubeFace_pow_e (k : ℕ) (y : G.Dart) :
    (G.cube.facePerm ^ k) (.e, y) = (.e, (G.edgePerm ^ k) y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, pow_succ, Equiv.Perm.mul_apply]
    exact ih _

/-- On darts tagged `fe`, the `k`-th power of the face permutation of `G.cube` is the `k`-th power
of the node permutation of `G`. -/
theorem cubeFace_pow_fe (k : ℕ) (y : G.Dart) :
    (G.cube.facePerm ^ k) (.fe, y) = (.fe, (G.nodePerm ^ k) y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, pow_succ, Equiv.Perm.mul_apply]
    exact ih _

/-- On darts tagged `nf`, the `4k`-th power of the face permutation of `G.cube` is the `k`-th power
of the face permutation of `G`. -/
theorem cubeFace_pow_nf (k : ℕ) (y : G.Dart) :
    (G.cube.facePerm ^ (4 * k)) (.nf, y) = (.nf, (G.facePerm ^ k) y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, pow_succ, Equiv.Perm.mul_apply]
    exact ih _

/-- For a tag `o` other than `e` and `fe`, the dart `(o, x)` of `G.cube` lies in the face of `(nf,
x)`. -/
theorem cube_cface_nf (o : CubeTag) (ho : o ≠ .e ∧ o ≠ .fe) (x : G.Dart) :
    G.cube.cface (o, x) (.nf, x) := by
  cases o
  · exact sameCycle_of_pow_eq 3 rfl
  · exact sameCycle_of_pow_eq 2 rfl
  · exact sameCycle_of_pow_eq 1 rfl
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact absurd rfl ho.1
  · exact absurd rfl ho.2

/-- Two darts of `G.cube` lie in the same face exactly when they have the same orbit of `G`. -/
theorem cube_cface_iff (u v : G.cube.Dart) :
    G.cube.cface u v ↔ G.cubeOrbit u = G.cubeOrbit v := by
  refine ⟨fun h => h.eq_of_invariant _ G.cubeOrbit_face, fun h => ?_⟩
  rcases u with ⟨o, x⟩
  rcases v with ⟨o', y⟩
  have hF : ∀ o o', (o ≠ .e ∧ o ≠ .fe) → (o' ≠ .e ∧ o' ≠ .fe) →
      G.facePerm.SameCycle x y → G.cube.cface (o, x) (o', y) := by
    intro o o' ho ho' hxy
    obtain ⟨i, rfl⟩ := hxy.exists_nat_pow_eq
    exact ((G.cube_cface_nf o ho x).trans
      (sameCycle_of_pow_eq (4 * i) (G.cubeFace_pow_nf i x))).trans
      (G.cube_cface_nf o' ho' _).symm
  cases o <;> cases o' <;> simp only [cubeOrbit, reduceCtorEq, Sum.inr.injEq,
    Sum.inl.injEq] at h
  all_goals first
    | exact hF _ _ (by decide) (by decide) (Quotient.exact h)
    | (obtain ⟨i, rfl⟩ := (Quotient.exact h : G.edgePerm.SameCycle x y).exists_nat_pow_eq
       exact sameCycle_of_pow_eq i (G.cubeFace_pow_e i x))
    | (obtain ⟨i, rfl⟩ := (Quotient.exact h : G.nodePerm.SameCycle x y).exists_nat_pow_eq
       exact sameCycle_of_pow_eq i (G.cubeFace_pow_fe i x))

/-- `G.cube` is bridgeless exactly when `G` is. -/
theorem bridgeless_cube : G.cube.Bridgeless ↔ G.Bridgeless := by
  constructor
  · intro h x hx
    apply h (.en, x)
    rw [cube_cface_iff]
    exact congrArg (fun q => Sum.inr (Sum.inr q)) (Quotient.sound hx)
  · rintro h ⟨o, x⟩ hx
    rw [cube_cface_iff] at hx
    cases o <;> simp only [cubeEdge, cubeOrbit, reduceCtorEq, Sum.inr.injEq] at hx
    · exact h x (Quotient.exact hx)
    · have := (Quotient.exact hx : G.facePerm.SameCycle x (G.node (G.face x))).symm
      apply h (G.node (G.face x))
      rwa [edge_node_face]

/-! ### Counting orbits and components -/

/-- `G.cube` has six times as many darts as `G`. -/
theorem card_cube : Nat.card G.cube.Dart = 6 * Nat.card G.Dart := by
  change Nat.card (CubeTag × G.Dart) = _
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := CubeTag), card_cubeTag]

/-- `G.cube` has three edges for each dart of `G`. -/
theorem numOrbits_cube_edge : numOrbits G.cube.edgePerm = 3 * Nat.card G.Dart := by
  have := card_eq_two_mul_numOrbits G.cube.edgePerm (fun x => G.plain_cube x)
  rw [card_cube] at this
  omega

/-- `G.cube` has two nodes for each dart of `G`. -/
theorem numOrbits_cube_node : numOrbits G.cube.nodePerm = 2 * Nat.card G.Dart := by
  have := card_eq_three_mul_numOrbits G.cube.nodePerm (fun x => G.cubic_cube x)
  rw [card_cube] at this
  omega

/-- The faces of `G.cube` correspond to the edges, nodes and faces of `G`. -/
noncomputable def cubeFaceOrbitEquiv :
    Quotient (Equiv.Perm.SameCycle.setoid G.cube.facePerm) ≃ G.CubeOrbit :=
  Equiv.ofBijective
    (Quotient.lift G.cubeOrbit fun _ _ h => (G.cube_cface_iff _ _).1 h)
    ⟨fun p q => by
      induction p using Quotient.inductionOn
      induction q using Quotient.inductionOn
      exact fun h => Quotient.sound ((G.cube_cface_iff _ _).2 h),
     fun q => by
      rcases q with q | q | q <;> induction q using Quotient.inductionOn
      · exact ⟨⟦(.e, _)⟧, rfl⟩
      · exact ⟨⟦(.fe, _)⟧, rfl⟩
      · exact ⟨⟦(.n, _)⟧, rfl⟩⟩

/-- The faces of `G.cube` correspond to the edges, nodes and faces of `G`: their number is the sum
of those three numbers. -/
theorem numOrbits_cube_face :
    numOrbits G.cube.facePerm = numOrbits G.edgePerm + numOrbits G.nodePerm +
      numOrbits G.facePerm := by
  rw [numOrbits, Nat.card_congr G.cubeFaceOrbitEquiv, Nat.card_sum, Nat.card_sum, numOrbits,
    numOrbits, numOrbits, add_assoc]

private theorem eqvGen_of_cube_glink {u v : G.cube.Dart} (h : G.cube.glink u v) :
    Relation.EqvGen G.glink u.2 v.2 := by
  rcases u with ⟨o, x⟩
  have hE : Relation.EqvGen G.glink x (G.edge x) := .rel _ _ (Or.inl rfl)
  have hN : Relation.EqvGen G.glink x (G.node x) := .rel _ _ (Or.inr (Or.inl rfl))
  have hF : ∀ y, Relation.EqvGen G.glink y (G.face y) := fun y => .rel _ _ (Or.inr (Or.inr rfl))
  have hNF : Relation.EqvGen G.glink x (G.node (G.face x)) :=
    (hF x).trans _ _ _ (.rel _ _ (Or.inr (Or.inl rfl)))
  have hFE : Relation.EqvGen G.glink x (G.face (G.edge x)) := hE.trans _ _ _ (hF _)
  rcases h with rfl | rfl | rfl <;> cases o <;>
    first
    | exact .refl _
    | exact hE
    | exact hN
    | exact hF x
    | exact hNF
    | exact hFE

private theorem cube_eqvGen_copy (o : CubeTag) (x : G.Dart) :
    Relation.EqvGen G.cube.glink (o, x) (.n, x) := by
  have r : ∀ u, Relation.EqvGen G.cube.glink u (G.cube.face u) := fun u =>
    .rel _ _ (Or.inr (Or.inr rfl))
  have hen : Relation.EqvGen G.cube.glink (.n, x) (.en, x) := r (.n, x)
  have hf : Relation.EqvGen G.cube.glink (.n, x) (.f, x) := hen.trans _ _ _ (r (.en, x))
  have hnf : Relation.EqvGen G.cube.glink (.n, x) (.nf, x) := hf.trans _ _ _ (r (.f, x))
  have hfe : Relation.EqvGen G.cube.glink (.fe, x) (.n, x) := .rel _ _ (Or.inl rfl)
  have he : Relation.EqvGen G.cube.glink (.e, x) (.f, x) := .rel _ _ (Or.inr (Or.inl rfl))
  cases o
  · exact .refl _
  · exact hen.symm
  · exact hf.symm
  · exact hnf.symm
  · exact he.trans _ _ _ hf.symm
  · exact hfe

private theorem cube_eqvGen_of_glink {x y : G.Dart} (h : G.glink x y) :
    Relation.EqvGen G.cube.glink (.n, x) (.n, y) := by
  rcases h with rfl | rfl | rfl
  · have e : Relation.EqvGen G.cube.glink (.en, x) (.nf, G.edge x) :=
      .rel _ _ (Or.inl rfl)
    exact ((G.cube_eqvGen_copy .en x).symm.trans _ _ _ e).trans _ _ _
      (G.cube_eqvGen_copy .nf _)
  · have e : Relation.EqvGen G.cube.glink (.n, x) (.en, G.node x) :=
      .rel _ _ (Or.inr (Or.inl rfl))
    exact e.trans _ _ _ (G.cube_eqvGen_copy .en _)
  · have e : Relation.EqvGen G.cube.glink (.nf, x) (.n, G.face x) :=
      .rel _ _ (Or.inr (Or.inr rfl))
    exact (G.cube_eqvGen_copy .nf x).symm.trans _ _ _ e

/-- The components of `G.cube` correspond to those of `G`. -/
noncomputable def cubeComponentEquiv :
    Quotient (Relation.EqvGen.setoid G.cube.glink) ≃ Quotient (Relation.EqvGen.setoid G.glink) :=
  Equiv.ofBijective
    (Quotient.lift (fun u : G.cube.Dart => (⟦u.2⟧ : Quotient (Relation.EqvGen.setoid G.glink)))
      fun u v h => Quotient.sound (by
        induction h with
        | rel a b hab => exact G.eqvGen_of_cube_glink hab
        | refl a => exact .refl _
        | symm a b _ ih => exact ih.symm
        | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂))
    ⟨fun p q => by
      induction p using Quotient.inductionOn with
      | h u =>
      induction q using Quotient.inductionOn with
      | h v =>
      intro h
      rcases u with ⟨o, x⟩
      rcases v with ⟨o', y⟩
      have h' : Relation.EqvGen G.glink x y := Quotient.exact h
      clear h
      apply Quotient.sound
      change Relation.EqvGen G.cube.glink (o, x) (o', y)
      have key : Relation.EqvGen G.cube.glink (.n, x) (.n, y) := by
        induction h' with
        | rel a b hab => exact G.cube_eqvGen_of_glink hab
        | refl a => exact .refl _
        | symm a b _ ih => exact ih.symm
        | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
      exact ((G.cube_eqvGen_copy o x).trans _ _ _ key).trans _ _ _
        (G.cube_eqvGen_copy o' y).symm,
     fun q => by
      induction q using Quotient.inductionOn with
      | h x => exact ⟨⟦(.n, x)⟧, rfl⟩⟩

/-- `G.cube` has as many connected components as `G`. -/
theorem numComponents_cube : G.cube.numComponents = G.numComponents :=
  Nat.card_congr G.cubeComponentEquiv

/-- `G.cube` has the genus of `G`. -/
theorem genus_cube : G.cube.genus = G.genus := by
  have hc := G.numComponents_cube
  have hE := G.numOrbits_cube_edge
  have hN := G.numOrbits_cube_node
  have hF := G.numOrbits_cube_face
  have hcard : Fintype.card G.cube.Dart = 6 * Fintype.card G.Dart := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_cube]
  rw [Nat.card_eq_fintype_card] at hE hN
  simp only [genus, eulerLhs, eulerRhs, hc, hE, hN, hF, hcard]
  omega

/-- `G.cube` is planar exactly when `G` is. -/
theorem planar_cube : G.cube.Planar ↔ G.Planar := by
  rw [Planar, Planar, genus_cube]

end Hypermap

end MetaMathlibExt.FourColor
