/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/geometry.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Hypermap
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Geometry of hypermaps

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`geometry.v`).

This file gives the geometric interpretation of hypermaps used in the statement and proof of the
four colour theorem: face bands and kernels of dart sequences, face-simple paths and cycles,
`rlink` paths (rings), adjacency of faces, precubic and quasicubic maps, the edge closure
`insertE` of a sequence, and the bundles of geometric hypotheses used across the proof.

## Main definitions

* `Hypermap.arity`: the size of the face orbit of a dart.
* `Hypermap.Precubic`, `Hypermap.Quasicubic`, `Hypermap.Pentagonal`.
* `Hypermap.fband`, `Hypermap.kernel`, `Hypermap.Simple`, `Hypermap.SCycle`.
* `Hypermap.rlink`, `Hypermap.srcycle`, `Hypermap.RlinkConnected`, `Hypermap.adj`,
  `Hypermap.Chordless`, `Hypermap.insertE`.
* The hypothesis bundles, such as `Hypermap.PlanarBridgelessPlainPrecubic` and
  `Hypermap.ScyclePlanarBridgelessPlainQuasicubicConnected`.

## References

* math-comp/fourcolor, `theories/proof/geometry.v`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- `CyclePath e p` (Gonthier's `cycle`): the list `p` is `e`-cyclic, i.e. `p = []`, or
`p = x :: q` and `x :: q ++ [x]` is an `e`-chain. This is Mathlib's `Cycle.Chain e p` on lists
(`cyclePath_iff_cycle_chain`), kept in list form for the ported proofs. -/
def CyclePath {α : Type*} (e : α → α → Prop) : List α → Prop
  | [] => True
  | x :: q => List.IsChain e (x :: q ++ [x])

/-- `UCycle e p` (Gonthier's `ucycle`): `p` is `e`-cyclic and duplicate-free. -/
def UCycle {α : Type*} (e : α → α → Prop) (p : List α) : Prop := CyclePath e p ∧ p.Nodup

/-- `CyclePath R l` is Mathlib's `Cycle.Chain R l`, unfolded on lists. -/
lemma cyclePath_iff_cycle_chain {α : Type*} (R : α → α → Prop) (l : List α) :
    CyclePath R l ↔ Cycle.Chain R (l : Cycle α) := by
  cases l with
  | nil => simp [CyclePath]
  | cons a l => exact (Cycle.chain_coe_cons R a l).symm

/-- `UCycle R l` is Mathlib's `Cycle.Chain R l` together with `Cycle.Nodup l`. -/
lemma uCycle_iff {α : Type*} (R : α → α → Prop) (l : List α) :
    UCycle R l ↔ Cycle.Chain R (l : Cycle α) ∧ (l : Cycle α).Nodup := by
  rw [UCycle, cyclePath_iff_cycle_chain, Cycle.nodup_coe_iff]

namespace Hypermap

variable (G : Hypermap)

/-- The arity of a dart: the size of its face orbit, `minimalPeriod face x`. -/
noncomputable def arity (x : G.Dart) : ℕ := Function.minimalPeriod G.face x

/-- `G` is precubic when every node orbit has at most three darts:
`minimalPeriod node x ≤ 3` for every dart `x`. -/
def Precubic : Prop := ∀ x, Function.minimalPeriod G.node x ≤ 3

/-- `G` is quasicubic with respect to `r` when every node orbit that avoids `r` has size three:
`node (node (node x)) = x` and `node x ≠ x` for every dart `x ∉ r`. -/
def Quasicubic (r : List G.Dart) : Prop :=
  ∀ x, x ∉ r → G.node (G.node (G.node x)) = x ∧ G.node x ≠ x

/-- `G` is pentagonal when every face has at least five darts: `4 < arity x` for all `x`. -/
def Pentagonal : Prop := ∀ x, 4 < G.arity x

/-- The face band of `p`: the darts `x` with `cface x y` for some `y ∈ p`. -/
def fband (p : List G.Dart) (x : G.Dart) : Prop := ∃ y ∈ p, G.cface x y

/-- The kernel of `p`: the darts outside the face band of `p`, `¬ fband p x`. -/
def kernel (p : List G.Dart) (x : G.Dart) : Prop := ¬ G.fband p x

/-- A canonical dart of the face of `x` (Gonthier's `froot face x`): the chosen representative
of the class of `x` for `cface`. -/
noncomputable def faceRoot (x : G.Dart) : G.Dart :=
  (⟦x⟧ : Quotient (Equiv.Perm.SameCycle.setoid G.facePerm)).out

open Classical in
/-- Gonthier's `fproj p x`: the first dart of `p` in the face of `x`, or `faceRoot x` if there
is none. -/
noncomputable def fproj (p : List G.Dart) (x : G.Dart) : G.Dart :=
  (p.find? fun y => decide (G.cface x y)).getD (G.faceRoot x)

/-- `p` is face-simple when no two of its entries lie in the same face:
`List.Pairwise (fun x y => ¬ cface x y) p` (Gonthier's `simple`, the uniqueness of the face
roots of `p`). -/
def Simple (p : List G.Dart) : Prop := p.Pairwise fun x y => ¬ G.cface x y

/-- `SCycle e p`: `p` is face-simple and `e`-cyclic. -/
def SCycle (e : G.Dart → G.Dart → Prop) (p : List G.Dart) : Prop :=
  CyclePath e p ∧ G.Simple p

/-- `rlink x y` holds when `y` lies in the face of `edge x`: `cface (edge x) y`. -/
def rlink (x y : G.Dart) : Prop := G.cface (G.edge x) y

/-- A set `A` is `rlink`-connected when for all `x y ∈ A` there is a list `p ⊆ A` such that
`node (face x) :: p ++ [y]` is an `rlink`-chain. -/
def RlinkConnected (A : Set G.Dart) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∃ p : List G.Dart,
    List.IsChain G.rlink (G.node (G.face x) :: (p ++ [y])) ∧ ∀ z ∈ p, z ∈ A

/-- `adj x y` holds when the faces of `x` and `y` are adjacent: `cface x z` and `rlink z y`
for some dart `z`. -/
def adj (x y : G.Dart) : Prop := ∃ z, G.cface x z ∧ G.rlink z y

/-- `srpath x₀ x p` (Gonthier's `srpath`): `x :: p` is a face-simple `rlink` path closing back
to the face of `x₀`. For `p = []` it means `cface (edge x) x₀`; for `p = y :: p'` it means
`cface (edge x) y`, no entry of `p'` lies in the face of `x`, and `srpath x₀ y p'`. -/
def srpath (x₀ : G.Dart) : G.Dart → List G.Dart → Prop
  | x, [] => G.cface (G.edge x) x₀
  | x, y :: p => G.cface (G.edge x) y ∧ (∀ z ∈ p, ¬ G.cface x z) ∧ srpath x₀ y p

/-- `srcycle r`: `r` is a face-simple `rlink` cycle (a ring); `srcycle [] = True` and
`srcycle (x :: p) = srpath x x p`. -/
def srcycle : List G.Dart → Prop
  | [] => True
  | x :: p => G.srpath x x p

/-- `r` is chordless when two entries of `r` lie in adjacent faces only if they are neighbours
in the cycle `r`: for `x, y ∈ r`, `adj x y` implies `y = prev r x` or `y = next r x`. -/
def Chordless (r : List G.Dart) : Prop :=
  ∀ x (hx : x ∈ r), ∀ y ∈ r, G.adj x y → y = r.prev x hx ∨ y = r.next x hx

/-- The edge closure of a list: `insertE [x₁, …, xₙ] = [x₁, edge x₁, …, xₙ, edge xₙ]`. -/
def insertE : List G.Dart → List G.Dart
  | [] => []
  | x :: p => x :: G.edge x :: insertE p

lemma rlink_edge (x : G.Dart) : G.rlink x (G.edge x) := Equiv.Perm.SameCycle.refl _ _

lemma adj_of_rlink {x y : G.Dart} (h : G.rlink x y) : G.adj x y :=
  ⟨x, Equiv.Perm.SameCycle.refl _ _, h⟩

lemma adj_edge (x : G.Dart) : G.adj x (G.edge x) := G.adj_of_rlink (G.rlink_edge x)

@[simp] lemma length_insertE (p : List G.Dart) : (G.insertE p).length = 2 * p.length := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [insertE, List.length_cons, ih]; omega

lemma quasicubic_of_cubic (h : G.Cubic) (r : List G.Dart) : G.Quasicubic r :=
  fun x _ => h x

/-! ### Mirror symmetry of the special geometries -/

/-- `mirror G` is precubic iff `G` is precubic. -/
theorem precubic_mirror : Precubic G.mirror ↔ Precubic G := by
  have h : ∀ x, Function.minimalPeriod G.mirror.node x = Function.minimalPeriod G.node x :=
    fun x => minimalPeriod_inv G.nodePerm x
  simp only [Precubic, h]

/-- `mirror G` has the arities of `G`: `arity (mirror G) x = arity G x`. -/
lemma arity_mirror (x : G.Dart) : G.mirror.arity x = G.arity x :=
  minimalPeriod_inv G.facePerm x

private lemma cubic_inv {σ : Equiv.Perm G.Dart} (h : ∀ x, σ (σ (σ x)) = x ∧ σ x ≠ x) :
    ∀ x, σ⁻¹ (σ⁻¹ (σ⁻¹ x)) = x ∧ σ⁻¹ x ≠ x := by
  intro x
  refine ⟨?_, fun e => (h x).2 ?_⟩
  · have := (h (σ⁻¹ (σ⁻¹ (σ⁻¹ x)))).1
    simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
    exact this.symm
  · conv_lhs => rw [← e]
    simp

/-- `mirror G` is cubic iff `G` is cubic. -/
theorem cubic_mirror : Cubic G.mirror ↔ Cubic G := by
  have hC : ∀ H : Hypermap, H.Cubic ↔
      ∀ x, H.nodePerm (H.nodePerm (H.nodePerm x)) = x ∧ H.nodePerm x ≠ x := fun H => Iff.rfl
  rw [hC, hC, mirror_nodePerm]
  constructor
  · intro h
    have := G.cubic_inv h
    rwa [inv_inv] at this
  · exact G.cubic_inv

/-! ### Hypothesis bundles -/

/-- `G` is planar and bridgeless. -/
structure PlanarBridgeless : Prop where
  planar : G.Planar
  bridgeless : G.Bridgeless

/-- `G` is plain and cubic. -/
structure PlainCubic : Prop where
  plain : G.Plain
  cubic : G.Cubic

/-- `G` is plain, cubic and connected. -/
structure PlainCubicConnected : Prop extends G.PlainCubic where
  connected : G.Connected

/-- `G` is planar, plain, cubic and connected. -/
structure PlanarPlainCubicConnected : Prop extends G.PlainCubicConnected where
  planar : G.Planar

/-- `G` is plain, cubic and pentagonal. -/
structure PlainCubicPentagonal : Prop extends G.PlainCubic where
  pentagonal : G.Pentagonal

/-- `G` is planar, bridgeless and plain. -/
structure PlanarBridgelessPlain : Prop extends G.PlanarBridgeless where
  plain : G.Plain

/-- `G` is planar, bridgeless, plain and connected. -/
structure PlanarBridgelessPlainConnected : Prop extends G.PlanarBridgelessPlain where
  connected : G.Connected

/-- `G` is planar, bridgeless, plain and precubic. -/
structure PlanarBridgelessPlainPrecubic : Prop extends G.PlanarBridgelessPlain where
  precubic : G.Precubic

/-- `G` is plain and quasicubic with respect to `r`. -/
structure PlainQuasicubic (r : List G.Dart) : Prop where
  plain : G.Plain
  quasicubic : G.Quasicubic r

/-- `G` is plain and quasicubic with respect to `r`, and `r` is a duplicate-free node cycle:
`UCycle (fun x y => node x = y) r`. -/
structure UcyclePlainQuasicubic (r : List G.Dart) : Prop extends G.PlainQuasicubic r where
  ucycle : UCycle (fun x y => G.node x = y) r

/-- `UcyclePlainQuasicubic r`, and `G` is planar. -/
structure UcyclePlanarPlainQuasicubic (r : List G.Dart) : Prop
    extends G.UcyclePlainQuasicubic r where
  planar : G.Planar

/-- `UcyclePlainQuasicubic r`, and `G` is connected. -/
structure UcyclePlainQuasicubicConnected (r : List G.Dart) : Prop
    extends G.UcyclePlainQuasicubic r where
  connected : G.Connected

/-- `UcyclePlainQuasicubicConnected r`, `r` is face-simple, and `G` is planar and bridgeless. -/
structure ScyclePlanarBridgelessPlainQuasicubicConnected (r : List G.Dart) : Prop
    extends G.UcyclePlainQuasicubicConnected r where
  simple : G.Simple r
  planar : G.Planar
  bridgeless : G.Bridgeless

end Hypermap

end MetaMathlibExt.FourColor
