/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.DeckTransformations
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer

/-! # Regular subcovers and their deck groups

Let a covering projection restrict to another covering on subspaces of its source and target.
A path-connected subcover is a path component of the full inverse image, but need not be that
whole inverse image. An ambient covering transformation that brings one of its points back
preserves the entire subcover. This gives a group of transformations by restriction, with the
same composition order as the ambient action.

## References

* O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov, *Elementary Topology*
  ([author’s copy](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf)),
  §41x, Exercise 41.16x, printed p. 211.
-/

noncomputable section

namespace RegularSubcover

open Function Set Topology MulAction
open scoped Topology Pointwise unitInterval

variable {E B G : Type*} [TopologicalSpace E] [TopologicalSpace B] [Group G] [MulAction G E]
  {p : E → B} {D : Set E} {C : Set B}

private lemma reached (pc : IsCoveringMap p) (hd : MapsTo p D C)
    (hq : IsCoveringMap (hd.restrict p D C)) {x y : E} (hx : x ∈ D)
    (hy : JoinedIn (p ⁻¹' C) x y) : y ∈ D := by
  obtain ⟨r, hr⟩ := hy
  let q := hd.restrict p D C
  let u : C(I, C) := ⟨fun t ↦ ⟨p (r t), hr t⟩, (pc.continuous.comp r.continuous).subtype_mk _⟩
  let e : D := ⟨x, hx⟩
  have h₀ : u 0 = q e := Subtype.ext (congrArg p r.source)
  let l := hq.liftPath u e h₀
  have heq : (fun t ↦ (l t).val) = r := by
    refine pc.eq_of_comp_eq (continuous_subtype_val.comp l.continuous) r.continuous ?_ 0 ?_
    · exact funext fun t ↦ congrArg Subtype.val (congrFun (hq.liftPath_lifts u e h₀) t)
    · exact (congrArg Subtype.val (hq.liftPath_zero u e h₀)).trans r.source.symm
  have h := (congrFun heq 1).trans r.target
  rw [← h]; exact (l 1).property

/-- **A path-connected covering subspace is a path component of the full preimage.**

Let $p:E\to B$ be a covering map restricting to a covering map $D\to C$ on subspaces.
If $D$ is path-connected and $x\in D$, then $D$ is precisely the path component of $x$ inside
$p^{-1}(C)$. The ambient covering need not be regular.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.16x, printed p. 211, for regularity of a covering submap of a regular cover.
This path-component identification, also for nonregular coverings, is derived here. -/
public theorem component_eq (pc : IsCoveringMap p) (hd : MapsTo p D C)
    (hq : IsCoveringMap (hd.restrict p D C)) [PathConnectedSpace D] (x : D) :
    pathComponentIn (p ⁻¹' C) x.val = D := by
  have hD : IsPathConnected D := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  exact le_antisymm (fun _ ↦ reached pc hd hq x.property)
    (hD.subset_pathComponentIn x.property hd)

variable (hp : IsQuotientCoveringMap p G) (hd : MapsTo p D C)
  (hq : IsCoveringMap (hd.restrict p D C))

include hp hq in
private lemma maps (g : G) [PathConnectedSpace D] {x : E} (hx : x ∈ D) (hg : g • x ∈ D) :
    MapsTo (g • ·) D D := by
  intro y hy
  let r := PathConnectedSpace.somePath (⟨x, hx⟩ : D) ⟨y, hy⟩
  apply reached hp.isCoveringMap hd hq hg
  refine ⟨r.map ((hp.continuous_const_smul g).comp continuous_subtype_val), fun t ↦ ?_⟩
  change p (g • (r t).val) ∈ C
  rw [hp.map_smul]; exact hd (r t).property

include hp hq in
/-- **Distinct translates of a path-connected subcover are disjoint.**

Let $G$ give a quotient covering $p:E\to B$ and suppose the restriction from a path-connected
subspace $D$ to a base subspace $C$ is a covering. Then $D$ is a block for $G$: any two
translates of $D$ either coincide or are disjoint.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.16x, printed p. 211, for regularity of the subcover. The block assertion
is derived here. -/
public theorem isBlock [PathConnectedSpace D] : IsBlock G D := by
  apply isBlock_iff_smul_eq_of_mem.mpr
  intro g x hx hg
  apply le_antisymm (smul_set_subset_iff.mpr (maps hp hd hq g hx hg))
  rw [← inv_inv g, ← smul_set_subset_iff_subset_inv_smul_set]
  exact smul_set_subset_iff.mpr (maps hp hd hq g⁻¹ hg (by simpa using hx))

include hp in
/-- **The translates of a surjective subcover exhaust the full preimage.**

For a quotient covering $p:E\to B$ by $G$, if $D$ maps onto the base subset $C$, then the
union of its translates is exactly $p^{-1}(C)$. No connectedness of either subset is required.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.16x, printed p. 211, for regularity of a covering submap. This union identity
for a subset mapping onto its image is derived here. -/
public theorem iUnion_smul_eq_preimage (hs : Surjective (hd.restrict p D C)) :
    (⋃ g : G, g • D) = p ⁻¹' C := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨g, y, hy, rfl⟩
    change p (g • y) ∈ C
    rw [hp.map_smul]; exact hd hy
  · intro hx
    obtain ⟨y, hy⟩ := hs ⟨p x, hx⟩
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp (congrArg Subtype.val hy).symm
    exact ⟨g, y.val, y.property, hg⟩

include hp hq in
private lemma orbit [PathConnectedSpace D] (x y : D) :
    hd.restrict p D C x = hd.restrict p D C y ↔ x ∈ MulAction.orbit (stabilizer G D) y := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp (congrArg Subtype.val h)
    have hmem : g • y.val ∈ D := by rw [show g • y.val = x.val from hg]; exact x.property
    exact ⟨⟨g, (isBlock hp hd hq).smul_eq_of_mem y.property hmem⟩, Subtype.ext hg⟩
  · rintro ⟨g, rfl⟩; exact Subtype.ext (hp.map_smul g.val)

include hp in
private lemma ccs : ContinuousConstSMul (stabilizer G D) D where
  continuous_const_smul g :=
    ((hp.continuous_const_smul g.val).comp continuous_subtype_val).subtype_mk _

include hp hq in
/-- **The setwise stabilizer acts as a covering group on the subcover.**

Suppose $G$ gives a quotient covering $p:E\to B$ and the restriction $D\to C$ is a surjective
covering with $D$ path-connected. The subgroup of $G$ carrying the entire set $D$ to itself
acts on $D$ as a covering group of this restricted projection.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.16x, printed p. 211, for regularity of the subcover. The specification of
the acting subgroup as the setwise stabilizer is derived here. -/
public theorem stabilizer_covering [PathConnectedSpace D] (hs : Surjective (hd.restrict p D C)) :
    IsQuotientCoveringMap (hd.restrict p D C) (stabilizer G D) := by
  have := hp.isCancelSMul
  apply (isQuotientCoveringMap_iff_isCoveringMap_and _ _).mpr
  refine ⟨hq, hs, ccs hp, ⟨?_⟩, orbit hp hd hq _ _⟩
  intro g h x he
  exact Subtype.ext (IsCancelSMul.right_cancel g.val h.val x.val (congrArg Subtype.val he))

private def res : stabilizer G D →* deck (hd.restrict p D C) := by
  letI := ccs (D := D) hp
  exact
    { toFun := fun g ↦ ⟨Homeomorph.smul g, funext fun x ↦ Subtype.ext (hp.map_smul g.val)⟩
      map_one' := Subtype.ext (Homeomorph.ext fun x ↦ one_smul (stabilizer G D) x)
      map_mul' := fun a b ↦ Subtype.ext (Homeomorph.ext fun x ↦ mul_smul a b x) }

/-- **Restriction identifies the setwise stabilizer with the full subcover deck group.**

Suppose $p:E\to B$ is a quotient covering by $G$ and restricts on the path-connected subspace
$D$ to a covering $D\to C$. Restricting the action gives a group isomorphism from the subgroup
preserving $D$ onto all deck transformations of $D\to C$. It is the stabilizer of a set, not
the subgroup fixing one point of a fiber.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.16x, printed p. 211, for regular subcovers. The full deck group identification
by restriction is derived here. -/
public def deckEquiv [PathConnectedSpace D] : stabilizer G D ≃* deck (hd.restrict p D C) := by
  let x := Classical.choice (inferInstance : Nonempty D)
  refine MulEquiv.ofBijective (res hp hd) ⟨?_, ?_⟩
  · intro g h he
    have := hp.isCancelSMul
    exact Subtype.ext (IsCancelSMul.right_cancel g.val h.val x.val
      (congrArg (fun d : deck (hd.restrict p D C) ↦ (d • x).val) he))
  · intro d
    obtain ⟨g, hg⟩ := (orbit hp hd hq (d • x) x).mp (deck.proj_smul d x)
    exact ⟨g, hq.deck_eq_of_smul_eq hg⟩

/-- **The deck-group identification acts by the ambient translation.**

For a covering submap on a path-connected subspace of a quotient covering with acting
group $G$, the deck map associated to $g\in G$ preserving that subspace sends each point $x$
to $gx$ in the ambient total space.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.16x, printed p. 211, for regularity. This normalization of the restriction
isomorphism is derived here. -/
public theorem deckEquiv_apply [PathConnectedSpace D] (g : stabilizer G D) (x : D) :
    (deckEquiv hp hd hq g • x).val = g.val • x.val := by exact Eq.refl _

/-- **Deck transformations act transitively on each nonempty fiber of a path-connected subcover.**

Let $p:E\to B$ be a surjective covering with connected total space, whose deck transformations
act transitively on every fiber. If its restriction $D\to C$ is a covering and $D$ is
path-connected, its deck group acts transitively on each nonempty fiber. When $D\to C$ is
surjective, it is therefore a regular covering in the textbook sense.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.16x, printed p. 211, for regularity of a surjective covering submap; see
also the definition of covering on p. 179 and the deck criterion on p. 210. The path-connected
subcover formulation allowing empty fibers is derived here. -/
public theorem regular_of_submap [PreconnectedSpace E] [PathConnectedSpace D] (pc : IsCoveringMap p)
    (hs : Surjective p) (hn : ∀ x y : E, p x = p y → ∃ g : deck p, g • x = y)
    (hd : MapsTo p D C) (hq : IsCoveringMap (hd.restrict p D C)) :
    ∀ x y : D, hd.restrict p D C x = hd.restrict p D C y →
      ∃ g : deck (hd.restrict p D C), g • x = y := by
  let hc := pc.isQuotientCoveringMap_deck hs hn
  intro x y h
  obtain ⟨k, hk⟩ := (orbit hc hd hq y x).mp h.symm
  exact ⟨deckEquiv hc hd hq k, Subtype.ext ((deckEquiv_apply hc hd hq k x).trans
    (congrArg Subtype.val hk))⟩

end RegularSubcover
