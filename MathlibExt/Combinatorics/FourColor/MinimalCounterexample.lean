/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/coloring.v` in https://github.com/math-comp/fourcolor:
(c) Copyright 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Chromogram
public import MathlibExt.Combinatorics.FourColor.Geometry

/-!
# Colourings, minimal counterexamples and configurations

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`coloring.v`): the definitions of that file, which the rest of the proof states its results with.

For a hypermap `G`, a *colouring* `k : G.Dart → Color` gives the same colour to the darts of a
face and different colours to the two ends of each edge. A *minimal counterexample* is a
planar, bridgeless, plain, precubic hypermap that is not four-colourable while every such
hypermap with fewer darts is. A *configuration* with ring `r` is *embeddable* when it satisfies
the geometric conditions checked by the quiz construction, and a *contract* `cc` is *valid* for it
when it is a small sparse set of edges off the ring. The configuration is *C-reducible* for `cc`
when every ring trace of a contract colouring can be reached, by Kempe changes, from a ring trace
of a colouring of the configuration.

## Main definitions

* `Hypermap.Coloring`, `Hypermap.RingTrace`, `Hypermap.GraphColoring`,
  `Hypermap.GraphFourColorable`.
* `Hypermap.CcColoring`, `Hypermap.CcColorable`, `Hypermap.CcRingTrace`: contract colourings.
* `Hypermap.MinimalCounterExample`.
* `Hypermap.GoodRingArity`, `Hypermap.AtRadius2`, `Hypermap.Radius2`, `Hypermap.Embeddable`.
* `Hypermap.Sparse`, `Hypermap.Triad`, `Hypermap.ValidContract`, `Hypermap.CReducible`.
* `Hypermap.edgeCentral`, `Hypermap.Preembedding`.

## Main statements

* `Hypermap.fourColorable_iff_exists_coloring`: `FourColorable G` holds exactly when `G` has a
  colouring with values in `Color`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace Color

/-- The number `i : Fin 4` of the colour `cᵢ`. -/
def toFin : Color → Fin 4
  | c0 => 0 | c1 => 1 | c2 => 2 | c3 => 3

/-- The colour `cᵢ` of the number `i : Fin 4`. -/
def ofFin (i : Fin 4) : Color :=
  match i with
  | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3

@[simp] theorem ofFin_toFin (c : Color) : ofFin (toFin c) = c := by cases c <;> rfl

@[simp] theorem toFin_ofFin (i : Fin 4) : toFin (ofFin i) = i := by revert i; decide

theorem toFin_injective : Function.Injective toFin :=
  Function.LeftInverse.injective ofFin_toFin

theorem ofFin_injective : Function.Injective ofFin :=
  Function.LeftInverse.injective toFin_ofFin

end Color

namespace Hypermap

variable {G : Hypermap}

/-- A map colouring of `G` (Gonthier's `coloring`): `k (edge x) ≠ k x` and `k (face x) = k x`
for every dart `x`, so `k` is constant on faces and separates the two faces of each edge. -/
def Coloring (k : G.Dart → Color) : Prop :=
  (∀ x, k (G.edge x) ≠ k x) ∧ ∀ x, k (G.face x) = k x

/-- `et` is a ring trace of `r` (Gonthier's `ring_trace`): `et = trace (r.map k)` for some
colouring `k` of `G`. -/
def RingTrace (r : List G.Dart) (et : Colseq) : Prop :=
  ∃ k : G.Dart → Color, Coloring k ∧ et = trace (r.map k)

variable (G) in
/-- `G` has a map colouring with values in `Color`; equivalent to `FourColorable G`
(`fourColorable_iff_exists_coloring`). -/
theorem fourColorable_iff_exists_coloring :
    G.FourColorable ↔ ∃ k : G.Dart → Color, Coloring k := by
  constructor
  · rintro ⟨k, hE, hF⟩
    exact ⟨Color.ofFin ∘ k, fun x h => hE x (Color.ofFin_injective h),
      fun x => congrArg Color.ofFin (hF x)⟩
  · rintro ⟨k, hE, hF⟩
    exact ⟨Color.toFin ∘ k, fun x h => hE x (Color.toFin_injective h),
      fun x => congrArg Color.toFin (hF x)⟩

/-- A graph colouring of `G` (Gonthier's `graph_coloring`): `k (edge x) ≠ k x` and
`k (node x) = k x` for every dart `x`; it colours the nodes of `G` as graph vertices. -/
def GraphColoring (k : G.Dart → Color) : Prop :=
  (∀ x, k (G.edge x) ≠ k x) ∧ ∀ x, k (G.node x) = k x

variable (G) in
/-- `G` has a graph colouring (Gonthier's `graph_four_colorable`). -/
def GraphFourColorable : Prop := ∃ k : G.Dart → Color, GraphColoring k

/-- A contract colouring for `cc` (Gonthier's `cc_coloring`): for every dart `x`,
`k (edge x) = k x` holds exactly when `x ∈ insertE cc`, and `k (face x) = k x`. -/
def CcColoring (cc : List G.Dart) (k : G.Dart → Color) : Prop :=
  (∀ x, k (G.edge x) = k x ↔ x ∈ G.insertE cc) ∧ ∀ x, k (G.face x) = k x

/-- `G` has a contract colouring for `cc` (Gonthier's `cc_colorable`). -/
def CcColorable (cc : List G.Dart) : Prop := ∃ k : G.Dart → Color, CcColoring cc k

/-- `et` is a contract ring trace of `r` for `cc` (Gonthier's `cc_ring_trace`):
`et = trace (r.map k)` for some contract colouring `k` for `cc`. -/
def CcRingTrace (cc r : List G.Dart) (et : Colseq) : Prop :=
  ∃ k : G.Dart → Color, CcColoring cc k ∧ et = trace (r.map k)

/-- A minimal counterexample to the four colour theorem for hypermaps (Gonthier's
`minimal_counter_example`): `G` is planar, bridgeless, plain and precubic and not
four-colourable, while every planar, bridgeless, plain, precubic hypermap with fewer darts is
four-colourable. -/
structure MinimalCounterExample (G : Hypermap) : Prop extends G.PlanarBridgelessPlainPrecubic where
  /-- `G` is not four-colourable. -/
  noncolorable : ¬ G.FourColorable
  /-- Every planar, bridgeless, plain, precubic hypermap with fewer darts is
  four-colourable. -/
  minimal : ∀ G' : Hypermap, G'.PlanarBridgelessPlainPrecubic →
    Fintype.card G'.Dart < Fintype.card G.Dart → G'.FourColorable

/-! ### Configurations -/

/-- A dart has good ring arity (Gonthier's `good_ring_arity`) when its face has between three
and six darts: `3 ≤ arity x ≤ 6`. -/
def GoodRingArity (x : G.Dart) : Prop := 3 ≤ G.arity x ∧ G.arity x ≤ 6

/-- `x` and `y` are at radius two in `A` (Gonthier's `at_radius2`): some `z ∈ A` satisfies
`adj y z` and `adj x z`. -/
def AtRadius2 (A : Set G.Dart) (x y : G.Dart) : Prop := ∃ z ∈ A, G.adj y z ∧ G.adj x z

/-- `A` has radius two (Gonthier's `radius2`): some `x ∈ A` is at radius two in `A` from every
`y ∈ A`. -/
def Radius2 (A : Set G.Dart) : Prop := ∃ x ∈ A, ∀ y ∈ A, AtRadius2 A x y

/-- `G` is an embeddable configuration with ring `r` (Gonthier's `embeddable`): `G` is planar,
bridgeless, connected and plain, quasicubic for the face-simple node cycle `r`; every face on
`r` has between three and six darts; and the kernel of `r` has radius two. -/
structure Embeddable (r : List G.Dart) : Prop
    extends G.ScyclePlanarBridgelessPlainQuasicubicConnected r where
  /-- Every dart of the ring has good ring arity. -/
  ring_arity : ∀ x ∈ r, GoodRingArity x
  /-- The kernel of the ring has radius two. -/
  kernel_radius2 : Radius2 {x | G.kernel r x}

/-- `p` is sparse (Gonthier's `sparse`) when no two of its entries lie in the same node:
`p.Pairwise (fun x y => ¬ cnode x y)`. -/
def Sparse (p : List G.Dart) : Prop := p.Pairwise fun x y => ¬ G.cnode x y

/-- `x` is a triad for `p` (Gonthier's `triad`): more than two darts `y` of the face of `x` have
`edge y` in the face band of `p`, while some entry of `p` is not adjacent to `x`. -/
def Triad (p : List G.Dart) (x : G.Dart) : Prop :=
  2 < Nat.card {y // G.cface x y ∧ G.fband p (G.edge y)} ∧ ¬ ∀ y ∈ p, G.adj x y

/-- `cc` is a valid contract for the ring `r` (Gonthier's `valid_contract`): `insertE cc` is
disjoint from `r` and sparse, `cc` has between one and four entries, and when it has four, some
dart of the kernel of `r` is a triad for `insertE cc`. -/
structure ValidContract (r cc : List G.Dart) : Prop where
  /-- The edges of the contract avoid the ring. -/
  off_ring : ∀ x ∈ r, x ∉ G.insertE cc
  /-- The edges of the contract are sparse. -/
  sparse : Sparse (G.insertE cc)
  /-- The contract has between one and four edges. -/
  size_pos : 0 < cc.length
  /-- The contract has between one and four edges. -/
  size_le : cc.length ≤ 4
  /-- A contract of size four has a triad in the kernel. -/
  triad : cc.length = 4 → ∃ x, G.kernel r x ∧ Triad (G.insertE cc) x

/-- `G` is C-reducible with ring `r` and contract `cc` (Gonthier's `C_reducible`): `cc` is a
valid contract for `r`, and every contract ring trace of `r.reverse` for `cc` lies in the Kempe
co-closure of the set of ring traces of `r.reverse`. -/
structure CReducible (r cc : List G.Dart) : Prop extends ValidContract r cc where
  /-- Contract ring traces lie in the Kempe co-closure of the ring traces. -/
  coclosure : ∀ et, CcRingTrace cc r.reverse et → KempeCoclosure (RingTrace r.reverse) et

/-! ### Preembeddings -/

/-- The darts at which `h : G.Dart → G'.Dart` commutes with `edge` (Gonthier's
`edge_central`): `h (edge x) = edge (h x)`. -/
def edgeCentral {G' : Hypermap} (h : G.Dart → G'.Dart) : Set G.Dart :=
  {x | h (G.edge x) = G'.edge (h x)}

/-- `h : G.Dart → G'.Dart` is a preembedding of `A` (Gonthier's `preembedding`): on `A`, `h`
commutes with `face` and preserves arity; every face meeting `A` contains a dart of
`edgeCentral h`; and `A ∩ edgeCentral h` is `rlink`-connected. -/
structure Preembedding {G' : Hypermap} (A : Set G.Dart) (h : G.Dart → G'.Dart) : Prop where
  /-- `h` commutes with `face` on `A`. -/
  face : ∀ x ∈ A, h (G.face x) = G'.face (h x)
  /-- `h` preserves arity on `A`. -/
  arity : ∀ x ∈ A, G'.arity (h x) = G.arity x
  /-- The faces of `A` are covered by `edgeCentral h`. -/
  cover : ∀ x ∈ A, ∃ y, G.cface x y ∧ y ∈ edgeCentral h
  /-- `A ∩ edgeCentral h` is `rlink`-connected. -/
  rlinked : G.RlinkConnected (A ∩ edgeCentral h)

end Hypermap

end MetaMathlibExt.FourColor
