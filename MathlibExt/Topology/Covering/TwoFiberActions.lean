/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Covering.DeckTransformations
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Instances.AddCircle.Real
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PiOneMapComposition
import Mathlib.GroupTheory.Exponent

/-!
# The two loop actions on a universal-cover fiber

The terminal-to-initial transport around a loop is not the restriction of the deck
transformation which takes the marked sheet to the *forward* endpoint. We use the
opposite of categorical loop multiplication for the common domain: this is the order
of traversal of loops. Inversion of sheet labels intertwines the two actions, although
equality with the original labels is much stronger.

## References

A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, pp. 69, 71–72 (Proposition 1.39), Exercise 27, p. 82.
-/

public noncomputable section
open Set Function MulOpposite Topology
namespace CoveringFiberActions
variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X} {x : X}

/-- **Terminal-to-initial loop transport.** For a covering $p:E\to X$ and a loop class
at $x$, send the terminal sheet of any lift to its initial sheet. With loops multiplied
in order of traversal this assignment is a homomorphism to the permutations of the
fiber. It does not require a chosen point of the fiber.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, p. 69 and Exercise 27, p. 82. -/
def backward (hp : IsCoveringMap p) (x : X) : (FundamentalGroup X x)ᵐᵒᵖ →*
    Equiv.Perm (p ⁻¹' {x}) := (hp.monodromyPerm x).comp (MulEquiv.inv' _).symm.toMonoidHom

/-- **The loop permutation chosen by a marked sheet.** In a quotient covering by a
group $G$, mark a sheet $e$ over $x$. A loop determines the unique element of $G$
taking $e$ to the forward endpoint of the lifted loop from $e$. Restrict that element's
left action to the whole fiber. Loops are multiplied in order of traversal.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Proposition 1.39, pp. 71–72 and Exercise 27, p. 82,
for the deck action of a universal cover. This quotient-cover version is derived here. -/
def marked (hq : IsQuotientCoveringMap p G) (e : p ⁻¹' {x}) : (FundamentalGroup X x)ᵐᵒᵖ →*
    Equiv.Perm (p ⁻¹' {x}) where
  toFun a := hq.toPermFiber x (hq.fundamentalGroupToMulOpposite e a.unop).unop
  map_one' := by simp
  map_mul' a b := by simp

variable (hq : IsQuotientCoveringMap p G) (e : p ⁻¹' {x})

-- These evaluation equations expose the conventions without unfolding either action.
theorem marked_at_mark (a : (FundamentalGroup X x)ᵐᵒᵖ) :
    marked hq e a e = hq.isCoveringMap.monodromyPerm x a.unop e :=
  Subtype.ext hq.unop_fundamentalGroupToMulOpposite_smul

theorem backward_lift (hp : IsCoveringMap p) (γ : Path x x) (Γ : C(unitInterval, E))
    (hΓ : p ∘ Γ = γ) (v w : p ⁻¹' {x}) (hv : Γ 0 = v.val) (hw : Γ 1 = w.val) :
    backward hp x (op (.fromPath (.mk γ))) w = v := by
  let a : FundamentalGroup X x := .fromPath (.mk γ)
  change hp.monodromyPerm x a⁻¹ w = v
  rw [map_inv]; apply (hp.monodromyPerm x a).symm_apply_eq.mpr
  exact Subtype.ext ((hp.monodromy_eq_apply_one hΓ hv).trans hw).symm

private abbrev lab (a : (FundamentalGroup X x)ᵐᵒᵖ) :=
  (hq.fundamentalGroupToMulOpposite e a.unop).unop

private lemma smul_coord (g : G) (v : p ⁻¹' {x}) :
    hq.fiberEquivGroup e (hq.toPermFiber x g v) = g * hq.fiberEquivGroup e v := by
  apply (hq.fiberEquivGroup_eq_iff ..).mpr
  rw [mul_smul, hq.fiberEquivGroup_smul_self]; rfl

private lemma fwd_coord (a : FundamentalGroup X x) (v : p ⁻¹' {x}) :
    hq.fiberEquivGroup e (hq.isCoveringMap.monodromyPerm x a v) =
      hq.fiberEquivGroup e v * (hq.fundamentalGroupToMulOpposite e a).unop := by
  obtain ⟨g, rfl⟩ := hq.exists_toPermFiber_eq e v
  change hq.fiberEquivGroup e (hq.isCoveringMap.monodromy a.asHom _) = _
  rw [hq.monodromy_toPermFiber, smul_coord, smul_coord, hq.fiberEquivGroup_self, mul_one]
  rfl

/-- **The two actions in marked sheet coordinates.** Label the sheets of a quotient
cover by $G$ using a marked sheet. If a loop has forward endpoint labeled $g$ there,
its marked permutation takes $k$ to $gk$, whereas its backward transport takes $k$ to
$kg^{-1}$. These are formulas for the actual permutations, not just their images as
abstract subgroups.

Source: This coordinate comparison is derived here from A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, p. 69, Proposition 1.39, pp. 71–72, and Exercise 27, p. 82. -/
theorem coordinates (a : (FundamentalGroup X x)ᵐᵒᵖ) (v : p ⁻¹' {x}) :
    let g := (hq.fundamentalGroupToMulOpposite e a.unop).unop
    hq.fiberEquivGroup e (marked hq e a v) = g * hq.fiberEquivGroup e v ∧
    hq.fiberEquivGroup e (backward hq.isCoveringMap x a v) = hq.fiberEquivGroup e v * g⁻¹ := by
  refine ⟨smul_coord .., ?_⟩
  change hq.fiberEquivGroup e (hq.isCoveringMap.monodromyPerm x a.unop⁻¹ v) = _
  rw [fwd_coord, map_inv, unop_inv]

/-- **Agreement on an individual sheet.** With respect to a marked sheet, write $g$ for
the forward endpoint label of a loop and $k$ for the label of the sheet under test.
Its backward transport and marked permutation agree there exactly when $kg^{-1}=gk$.
They agree somewhere if and only if $g$ is conjugate to its inverse.

Source: This sheetwise refinement is derived here from the two actions compared in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 27, p. 82. -/
theorem coincidence (a : (FundamentalGroup X x)ᵐᵒᵖ) :
    let g := (hq.fundamentalGroupToMulOpposite e a.unop).unop
    (∀ v, marked hq e a v = backward hq.isCoveringMap x a v ↔
      g * hq.fiberEquivGroup e v = hq.fiberEquivGroup e v * g⁻¹) ∧
    ((∃ v, marked hq e a v = backward hq.isCoveringMap x a v) ↔ IsConj g g⁻¹) := by
  let g := lab hq e a
  have eq (v : p ⁻¹' {x}) : marked hq e a v = backward hq.isCoveringMap x a v ↔
      g * hq.fiberEquivGroup e v = hq.fiberEquivGroup e v * g⁻¹ := by
    rw [← (hq.fiberEquivGroup e).injective.eq_iff, (coordinates hq e a v).1,
      (coordinates hq e a v).2]
  refine ⟨eq, ?_⟩; rw [isConj_iff]; constructor
  · rintro ⟨v, h⟩; let k := hq.fiberEquivGroup e v; refine ⟨k⁻¹, ?_⟩
    change k⁻¹ * g * (k⁻¹)⁻¹ = g⁻¹
    rw [inv_inv, mul_assoc, show g * k = k * g⁻¹ from (eq v).mp h, inv_mul_cancel_left]
  · rintro ⟨c, h⟩; obtain ⟨v, hv⟩ := (hq.fiberEquivGroup e).surjective c⁻¹
    refine ⟨v, (eq v).mpr ?_⟩; rw [hv, ← h, ← mul_assoc, inv_mul_cancel_left]

/-- **Which loops agree on every sheet.** For a marked quotient covering, the two
permutations assigned to a loop are equal if and only if its forward endpoint label
belongs to the center of the acting group and its square is the identity. Agreement at
the marked sheet alone does not impose centrality.

Source: The universal-cover equality question is posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 27, p. 82. The criterion for each loop is derived here. -/
theorem perm_eq_iff (a : (FundamentalGroup X x)ᵐᵒᵖ) :
    marked hq e a = backward hq.isCoveringMap x a ↔
      let g := (hq.fundamentalGroupToMulOpposite e a.unop).unop
      g ∈ Subgroup.center G ∧ g ^ 2 = 1 := by
  let g := lab hq e a
  have eq := (coincidence hq e a).1
  constructor
  · intro h
    have E (k : G) : g * k = k * g⁻¹ := by
      obtain ⟨v, rfl⟩ := (hq.fiberEquivGroup e).surjective k
      exact (eq v).mp (DFunLike.congr_fun h v)
    have hg : g = g⁻¹ := by simpa using E 1
    exact ⟨Subgroup.mem_center_iff.mpr (fun k ↦ by simpa only [← hg] using (E k).symm),
      by simpa only [pow_two] using eq_inv_iff_mul_eq_one.mp hg⟩
  · rintro ⟨hc, hs⟩; apply Equiv.ext; intro v; apply (eq v).mpr
    have hi : g = g⁻¹ := eq_inv_iff_mul_eq_one.mpr (by simpa only [pow_two] using hs)
    rw [← hi]; exact (Subgroup.mem_center_iff.mp hc _).symm

/-- **When backward and marked actions coincide.** On a quotient cover with
path-connected total space, the two loop actions on a marked fiber are the same
homomorphism precisely when every element of the acting group has square one,
including the possibility of the trivial group.

Source: The universal-cover case is posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 27, p. 82. This regular-cover criterion is derived here. -/
theorem actions_eq_iff [PathConnectedSpace E] : marked hq e = backward hq.isCoveringMap x ↔
    ∀ g : G, g ^ 2 = 1 := by
  constructor
  · intro h g
    obtain ⟨a, ha⟩ := hq.fundamentalGroupToMulOpposite_surjective e (op g)
    have H := ((perm_eq_iff hq e (op a)).mp (DFunLike.congr_fun h _)).2
    simpa [ha] using H
  · intro hs; ext a : 1; apply (perm_eq_iff hq e a).mpr
    exact ⟨Subgroup.mem_center_iff.mpr fun k ↦
      (Commute.of_orderOf_dvd_two (fun g ↦ orderOf_dvd_iff_pow_eq_one.mpr (hs g)) k _).eq, hs _⟩

/-- **Inverting sheet labels.** A choice of mark in a quotient-covering fiber gives a
permutation of the fiber taking the sheet labeled $k$ to the sheet labeled $k^{-1}$.
It fixes the mark and is an involution.

Source: This relabeling is derived here for the comparison posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 27, p. 82. -/
def mirror : Equiv.Perm (p ⁻¹' {x}) := (hq.fiberEquivGroup e).permCongr.symm (Equiv.inv G)

theorem mirror_coord (v : p ⁻¹' {x}) : hq.fiberEquivGroup e (mirror hq e v) =
    (hq.fiberEquivGroup e v)⁻¹ := by simp [mirror]

theorem mirror_mark : mirror hq e e = e := (hq.fiberEquivGroup e).injective (by
  rw [mirror_coord, hq.fiberEquivGroup_self, inv_one])

theorem mirror_involutive : Involutive (mirror hq e) := fun v ↦ (hq.fiberEquivGroup e).injective
  (by rw [mirror_coord, mirror_coord, inv_inv])

/-- **Marked sheet inversion intertwines the two actions.** Inverting the sheet label
after applying the marked permutation of a loop gives the same sheet as first inverting
the label and then applying backward transport. Thus the actions are always conjugate
by a permutation fixing the mark, even when they are unequal as homomorphisms.

Source: This conjugacy is derived here from the comparison posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 27, p. 82. -/
theorem mirror_intertwines (a : (FundamentalGroup X x)ᵐᵒᵖ) (v : p ⁻¹' {x}) :
    mirror hq e (marked hq e a v) = backward hq.isCoveringMap x a (mirror hq e v) := by
  apply (hq.fiberEquivGroup e).injective
  rw [mirror_coord, (coordinates ..).1, (coordinates ..).2, mirror_coord, mul_inv_rev]

/-- **The unique mark-fixing relabeling.** On a quotient covering with path-connected
total space, label inversion is the only map of the fiber to itself fixing the mark and
intertwining every marked action with backward transport. Continuity and bijectivity
of the proposed map do not need to be assumed.

Source: This uniqueness statement is derived here in the setting of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 27, p. 82. -/
theorem mirror_unique [PathConnectedSpace E] (f : (p ⁻¹' {x}) → (p ⁻¹' {x})) (hf : f e = e)
    (h : ∀ a v, f (marked hq e a v) = backward hq.isCoveringMap x a (f v)) :
    f = mirror hq e := by
  funext v
  obtain ⟨g, hg⟩ := hq.exists_toPermFiber_eq e v
  obtain ⟨a, ha⟩ := hq.fundamentalGroupToMulOpposite_surjective e (op g)
  have reach : marked hq e (op a) e = v := by change hq.toPermFiber x _ e = v; simpa [ha] using hg
  rw [← reach, h, mirror_intertwines, hf, mirror_mark]

section Universal
variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] (hp : IsCoveringMap p)
    (hs : Surjective p) (e : p ⁻¹' {x})

/-- **Equality of the two actions of a universal covering.** For a surjective covering
with simply connected, locally path-connected total space, mark one sheet over $x$.
Backward transport equals the marked deck action on all sheets for every loop exactly
when every element of the fundamental group at $x$ has square the identity. This is an
elementwise equality of the actions, not merely an isomorphism between them.

Source: The comparison is posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 27, p. 82; the loop and deck conventions are on pp. 69, 71–72. -/
theorem universal_iff :
    marked (hp.isQuotientCoveringMap_deck_of_simplyConnectedSpace hs) e = backward hp x ↔
      ∀ a : FundamentalGroup X x, a ^ 2 = 1 := by
  let q := hp.isQuotientCoveringMap_deck_of_simplyConnectedSpace hs
  let φ := hp.fundamentalGroupMulEquivDeck hs e
  rw [show marked q e = backward hp x ↔ ∀ d : deck p, d ^ 2 = 1 from actions_eq_iff q e]
  constructor
  · intro h a; apply φ.injective; rw [map_pow, map_one]
    exact unop_injective (by simpa using h (φ a).unop)
  · intro h d; obtain ⟨a, he⟩ := φ.surjective (op d)
    have H := congrArg φ (h a); rw [map_pow, map_one, he] at H
    simpa using congrArg unop H
end Universal

section UniversalComparison
variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] (hp : IsCoveringMap p)
    (hs : Surjective p) (e : p ⁻¹' {x})

/-- **Coincidence sheets for a universal cover.** There is a sheet on which backward
transport and the marked deck permutation of a loop agree if and only if the loop
class in the fundamental group is conjugate to its inverse. This criterion does not
require choosing an isomorphism with any presented group.

Source: This single-loop refinement is derived here for the question posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 27, p. 82. -/
theorem universal_some_sheet (a : FundamentalGroup X x) :
    (∃ v, marked (hp.isQuotientCoveringMap_deck_of_simplyConnectedSpace hs) e (op a) v =
      backward hp x (op a) v) ↔ IsConj a a⁻¹ := by
  let q := hp.isQuotientCoveringMap_deck_of_simplyConnectedSpace hs
  let R := (q.fundamentalGroupEquiv e).trans (MulEquiv.inv' _).symm
  rw [(coincidence q e (op a)).2]
  change IsConj (q.fundamentalGroupToMulOpposite e a).unop (R a) ↔ IsConj a a⁻¹
  rw [isConj_comm (g := _) (h := R a)]
  have hh : (q.fundamentalGroupToMulOpposite e a).unop = R a⁻¹ := by
    rw [map_inv]; change _ = (_⁻¹)⁻¹; rw [inv_inv]; rfl
  rw [hh]; constructor
  · intro h; have k := R.symm.toMonoidHom.map_isConj h
    change IsConj (R.symm (R a)) (R.symm (R a⁻¹)) at k
    simpa only [R.symm_apply_apply] using k
  · exact R.toMonoidHom.map_isConj
end UniversalComparison

/-- **A circle retract separates the actions on every sheet.** Suppose a circle maps
into $X$ with a continuous left inverse. For a universal covering of $X$, based over
the image of zero on that circle, a loop exists whose two permutations disagree at
every sheet. The marked lift over the base point can be chosen arbitrarily.

Source: This retract criterion is derived here for the torus and two-circle wedge
examples posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 27, p. 82; §1.1, Theorem 1.7, p. 29, for the circle’s fundamental group. -/
theorem circle_retract [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) (hs : Surjective p) (i : C(UnitAddCircle, X)) (r : C(X, UnitAddCircle))
    (hr : LeftInverse r i) (e : p ⁻¹' {i 0}) : ∃ a : FundamentalGroup X (i 0), ∀ v,
      marked (hp.isQuotientCoveringMap_deck_of_simplyConnectedSpace hs) e (op a) v ≠
        backward hp (i 0) (op a) v := by
  let w := AddCircle.windingNumberIso (0 : UnitAddCircle)
  let l := w.symm (Multiplicative.ofAdd (1 : ℤ))
  let a := FundamentalGroup.mapOfEq i (rfl : i 0 = i 0) l
  let f := FundamentalGroup.mapOfEq r (hr 0)
  have ha : f a = l := by
    have hcomp := FundamentalGroup.mapOfEq_comp i r rfl (hr 0) (hr 0)
    have hi : r.comp i = ContinuousMap.id UnitAddCircle := ContinuousMap.ext (fun z ↦ hr z)
    have eq := FundamentalGroup.mapOfEq_congr hi (hr 0) rfl
    exact (DFunLike.congr_fun hcomp.symm l).trans ((DFunLike.congr_fun eq l).trans
      (DFunLike.congr_fun (FundamentalGroup.mapOfEq_id _ rfl) l))
  refine ⟨a, fun v h ↦ ?_⟩
  have hh := (w.toMonoidHom.comp f).map_isConj ((universal_some_sheet hp hs e a).mp ⟨v, h⟩)
  rw [isConj_iff_eq, map_inv, MonoidHom.comp_apply, ha] at hh
  change w (w.symm _) = (w (w.symm _))⁻¹ at hh
  rw [w.apply_symm_apply] at hh
  have := congrArg Multiplicative.toAdd hh
  exact (by decide : (1 : ℤ) ≠ -1) this

local notation "T" => UnitAddCircle
local notation "Rose" => Subtype (fun z : T × T ↦ Prod.fst z = 0 ∨ Prod.snd z = 0)

/-- **The two actions differ for the torus.** On a universal cover of the product of
two circles, at the origin and with any marked lift, there is a loop whose backward
transport agrees with its marked deck permutation on no sheet. In particular the
abelianness of the torus fundamental group does not make the actions equal.

Source: Posed in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 27, p. 82. Disagreement on every sheet for one
loop is the refinement derived here. -/
theorem torus [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → T × T}
    (hp : IsCoveringMap p) (hs : Surjective p) (e : p ⁻¹' {(0, 0)}) :
    ∃ a : FundamentalGroup (T × T) (0, 0), ∀ v,
      marked (hp.isQuotientCoveringMap_deck_of_simplyConnectedSpace hs) e (op a) v ≠
        backward hp (0, 0) (op a) v :=
  circle_retract hp hs ⟨fun t ↦ (t, 0), continuous_id.prodMk continuous_const⟩ .fst (fun _ ↦ rfl) e

/-- **The two actions differ for the wedge of two circles.** Realize the wedge as the
two coordinate circles in their product, with common origin. For a universal cover
and any lift chosen above the origin, some loop acts differently by terminal-to-initial
transport and by the marked deck permutation at every sheet.

Source: Posed in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 27, p. 82. The every-sheet conclusion and the
coordinate-circle model are used here. -/
theorem wedge [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → Rose}
    (hp : IsCoveringMap p) (hs : Surjective p) (e : p ⁻¹' {⟨(0, 0), Or.inl rfl⟩}) :
    ∃ a : FundamentalGroup Rose ⟨(0, 0), Or.inl rfl⟩, ∀ v,
      marked (hp.isQuotientCoveringMap_deck_of_simplyConnectedSpace hs) e (op a) v ≠
        backward hp _ (op a) v := by
  let i : C(T, Rose) := ⟨fun t ↦ ⟨(t, 0), Or.inr rfl⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩
  let r : C(Rose, T) := ⟨fun v ↦ v.val.1, continuous_fst.comp continuous_subtype_val⟩
  exact circle_retract hp hs i r (fun _ ↦ rfl) e

end CoveringFiberActions
