/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.NumberOfSheets
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Cycle.Type
import MathlibExt.Topology.Covering.DeckTransformations
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality

/-! # Closed lifts and the normal core of a covering subgroup

The left cosets of the based image subgroup at a marked sheet label its monodromy orbit.
When the total space is path-connected, this orbit is the entire fiber.
Monodromy transports a coset by left multiplication. This convention gives an explicit test
for closure at a specified sheet, as distinct from closure at all sheets. No regularity is
assumed in computing the kernel. A closed lift below is an actual parametrized lift, not a
homotopy class of loops in the total space.

## References

* O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov, *Elementary Topology*
  ([author's copy](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf)),
  §41x, Theorem 41.Px, printed p. 210.
-/

noncomputable section

namespace ClosedLifts

open Set Function FundamentalGroup
open scoped unitInterval

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} (hp : IsCoveringMap p)
  {x : X}

private abbrev H (e : p ⁻¹' {x}) := (mapOfEq ⟨p, hp.continuous⟩ e.property).range
private abbrev fixed (γ : FundamentalGroup X x) := {z : p ⁻¹' {x} // hp.monodromy γ.asHom z = z}
private abbrev lifts (p : E → X) (r : Path x x) := {l : C(I, E) // p ∘ l = r ∧ l 1 = l 0}

/-- **Starting sheets classify the closed lifts of a given loop.**

Let $p:E\to X$ be a covering and let $r$ be a parametrized loop based at $x$. Evaluation at
time zero gives a bijection from its closed lifts to those points of the fiber over $x$ fixed
by forward monodromy along $r$. The inverse lifts the specified loop from the specified point.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Theorem 41.Px(4), printed p. 210, for its closed-lift criterion for regular coverings.
The parametrized bijection for an arbitrary covering, including an empty fiber, is derived here. -/
public def liftEquiv (r : Path x x) : {l : C(I, E) // p ∘ l = r ∧ l 1 = l 0} ≃
    {z : p ⁻¹' {x} // hp.monodromy (.mk r) z = z} where
  toFun l := ⟨⟨l.val 0, (congrFun l.property.1 0).trans r.source⟩,
    Subtype.ext ((hp.monodromy_eq_apply_one (γ := r) (Γ := l.val) l.property.1 rfl).trans
      l.property.2)⟩
  invFun z := ⟨hp.liftPath r.toContinuousMap z.val.val (r.source.trans z.val.property.symm),
    hp.liftPath_lifts .., (congrArg Subtype.val z.property).trans (hp.liftPath_zero ..).symm⟩
  left_inv l := Subtype.ext ((hp.eq_liftPath_iff' (congrFun l.property.1 0).symm).mpr
    ⟨l.property.1, rfl⟩).symm
  right_inv z := Subtype.ext (Subtype.ext (hp.liftPath_zero r.toContinuousMap z.val.val
    (r.source.trans z.val.property.symm)))

/-- **The fixed-sheet label of a closed lift is its starting point.**

For any covering and any parametrized loop, the fixed sheet associated to an actual closed
lift is the value of that lift at time zero.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Theorem 41.Px(4), printed p. 210, for the regular closed-lift criterion. The explicit
starting-point formula is derived here. -/
@[simp] public theorem liftEquiv_apply (r : Path x x) (l : {l : C(I, E) // p ∘ l = r ∧ l 1 = l 0}) :
    ((liftEquiv hp r l).val : E) = l.val 0 := by exact Eq.refl _

/-- **Counting the closed lifts of a loop from its cycle lengths.**

In a covering with finite fiber over $x$, take the monodromy permutation of a based loop at $x$.
The number of parametrized closed lifts is the number of sheets minus the sum of the lengths of
all its cycles of length greater than one. The covering need not be connected or regular.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Theorem 41.Px(4), printed p. 210, for closure of lifts in the regular case. The finite
cycle count for arbitrary covers is derived here. -/
public theorem card_closed_lifts (r : Path x x) [Fintype (p ⁻¹' {x})] [DecidableEq (p ⁻¹' {x})] :
    Nat.card {l : C(I, E) // p ∘ l = r ∧ l 1 = l 0} = Fintype.card (p ⁻¹' {x}) -
      (hp.monodromyPerm x (fromPath (.mk r))).cycleType.sum := by
  let perm := hp.monodromyPerm x (fromPath (.mk r))
  let e : lifts p r ≃ Function.fixedPoints perm := liftEquiv hp r
  exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans perm.card_fixedPoints)

/-- **Which cosets label the sheets on which a loop closes.**

For a covering space, mark a sheet $e$ over $x$, and let $H$ be the image of its based
fundamental group in $\pi_1(X,x)$. Label a sheet in the orbit of $e$ by the left coset $kH$
obtained by lifting $k$ from $e$. A loop class $g$ lifts closed at that sheet exactly when
$k^{-1}gk\in H$. Products use the convention that $gk$ traverses $k$ first.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, the construction posed in 41.Lx and Theorem 41.Px(4), printed p. 210, for coset sheets
and the regular closed-lift criterion. The representative test with this multiplication convention
is derived here. -/
public theorem closes_at_coset_iff (e : p ⁻¹' {x}) (γ k : FundamentalGroup X x) :
    hp.monodromy γ.asHom (hp.monodromy k.asHom e) = hp.monodromy k.asHom e ↔
      k⁻¹ * γ * k ∈ (mapOfEq ⟨p, hp.continuous⟩ e.property).range := by
  let := hp.fundamentalGroupMulAction x
  rw [hp.mem_range_mapOfEq_iff_monodromy_eq]
  change γ • (k • e) = k • e ↔ (k⁻¹ * γ * k) • e = e
  rw [mul_smul, mul_smul, inv_smul_eq_iff]

variable [PathConnectedSpace E]

private lemma equivariant (e : p ⁻¹' {x}) (γ : FundamentalGroup X x)
    (c : FundamentalGroup X x ⧸ H hp e) : hp.quotientRangeEquivFiber e (γ • c) =
      hp.monodromy γ.asHom (hp.quotientRangeEquivFiber e c) := by
  induction c using QuotientGroup.induction_on with | _ k =>
    change hp.quotientRangeEquivFiber e (QuotientGroup.mk (γ * k)) = _
    rw [hp.quotientRangeEquivFiber_mk, hp.quotientRangeEquivFiber_mk]
    exact congrArg (fun t : Equiv.Perm (p ⁻¹' {x}) ↦ t e) ((hp.monodromyPerm x).map_mul γ k)

/-- **Closed lifts are indexed by the fixed left cosets.**

Let $E$ be a path-connected covering space, $r$ a based loop in the base, and $H$ the covering
subgroup at a marked lift of its base point. The left cosets of $H$ fixed by left multiplication
by the class of $r$ are in bijection with the actual closed lifts of $r$.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, the construction posed in 41.Lx and Theorem 41.Px(4), printed p. 210, for coset sheets
and closure of lifts in the regular case. The fixed-coset bijection is derived here. -/
public def cosetsEquivLifts (e : p ⁻¹' {x}) (r : Path x x) :
    {c : FundamentalGroup X x ⧸ (mapOfEq ⟨p, hp.continuous⟩ e.property).range //
      fromPath (.mk r) • c = c} ≃ {l : C(I, E) // p ∘ l = r ∧ l 1 = l 0} :=
  let γ := fromPath (.mk r)
  let f : {c : FundamentalGroup X x ⧸ H hp e // γ • c = c} ≃ fixed hp γ :=
    (hp.quotientRangeEquivFiber e).subtypeEquiv fun c ↦ by
      rw [← equivariant, (hp.quotientRangeEquivFiber e).injective.eq_iff]
  f.trans (liftEquiv hp r).symm

/-- **A lift labeled by a fixed coset starts at that coset’s sheet.**

In a path-connected covering choose a lift of the base point of a loop. For each fixed coset
of the marked covering subgroup, the associated closed lift starts at the sheet labeled by
that coset under forward monodromy.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, the construction posed in 41.Lx and Theorem 41.Px(4), printed p. 210. The marking of the
actual parametrized lift by a fixed left coset is derived here. -/
public theorem cosetsEquivLifts_start (e : p ⁻¹' {x}) (r : Path x x)
    (c : {c : FundamentalGroup X x ⧸ (mapOfEq ⟨p, hp.continuous⟩ e.property).range //
      fromPath (.mk r) • c = c}) : (cosetsEquivLifts hp e r c).val 0 =
      (hp.quotientRangeEquivFiber e c.val).val := by
  exact hp.liftPath_zero r.toContinuousMap _
    (r.source.trans (hp.quotientRangeEquivFiber e c.val).property.symm)

/-- **The monodromy kernel is the normal core of the covering subgroup.**

For a path-connected covering space, let $H$ be the based image subgroup at a chosen sheet
over $x$. The kernel of the action of $\pi_1(X,x)$ on the entire fiber equals the normal core
of $H$, the largest normal subgroup of $\pi_1(X,x)$ contained in $H$. It tests closure on
every sheet, whereas membership in $H$ tests closure on the chosen sheet only.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Theorem 41.Px(1,3,4), printed p. 210, for regular coverings. The normal-core formula
for arbitrary path-connected coverings is derived here. -/
public theorem ker_eq_normalCore (e : p ⁻¹' {x}) : (hp.monodromyPerm x).ker =
    (mapOfEq ⟨p, hp.continuous⟩ e.property).range.normalCore := by
  rw [Subgroup.normalCore_eq_ker]
  ext γ
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Equiv.Perm.ext_iff, Equiv.Perm.ext_iff]
  refine (hp.quotientRangeEquivFiber e).surjective.forall.trans (forall_congr' fun c ↦ ?_)
  change hp.monodromy γ.asHom (hp.quotientRangeEquivFiber e c) = hp.quotientRangeEquivFiber e c ↔
    γ • c = c
  rw [← equivariant, (hp.quotientRangeEquivFiber e).injective.eq_iff]

/-- **The monodromy group is the quotient by the normal core.**

For a path-connected covering space and a chosen sheet, the quotient of the fundamental group
by the normal core of its marked image subgroup is isomorphic to the group of permutations
realized by monodromy. This is a permutation group, not in general the deck group.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Theorem 41.Px, printed p. 210, for the regularity comparison. The description of the
monodromy image for arbitrary path-connected covers is derived here. -/
public def quotientEquivMonodromy (e : p ⁻¹' {x}) :
    FundamentalGroup X x ⧸ (mapOfEq ⟨p, hp.continuous⟩ e.property).range.normalCore ≃*
      (hp.monodromyPerm x).range :=
  (QuotientGroup.quotientMulEquivOfEq (ker_eq_normalCore hp e).symm).trans
    (QuotientGroup.quotientKerEquivRange _)

/-- **The monodromy image of a core coset acts by the represented loop.**

With path-connected total space and a marked sheet, the class of a loop modulo the normal
core acts on an arbitrary sheet by taking the endpoint of the forward lift of that loop.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, the action on a fiber posed in 41.Gx, printed p. 209. The normal-core quotient and its
forward-action normalization are derived here. -/
public theorem quotientEquivMonodromy_mk (e : p ⁻¹' {x}) (γ : FundamentalGroup X x)
    (z : p ⁻¹' {x}) : (quotientEquivMonodromy hp e (QuotientGroup.mk γ)).val z =
      hp.monodromy γ.asHom z := by exact Eq.refl _

private lemma all_iff (e : p ⁻¹' {x}) : (H hp e).Normal ↔
    ∀ γ : FundamentalGroup X x, (∃ z : p ⁻¹' {x}, hp.monodromy γ.asHom z = z) →
      ∀ y, hp.monodromy γ.asHom y = y := by
  constructor
  · intro hN γ ⟨z, hz⟩
    obtain ⟨c, rfl⟩ := (hp.quotientRangeEquivFiber e).surjective z
    induction c using QuotientGroup.induction_on with | _ k =>
      have h := (closes_at_coset_iff hp e γ k).mp hz
      have hγ : γ ∈ H hp e := by simpa [mul_assoc] using hN.conj_mem (k⁻¹ * γ * k) h k
      have hk : γ ∈ (hp.monodromyPerm x).ker := by
        rwa [ker_eq_normalCore hp e, Subgroup.normalCore_eq_self]
      exact fun y ↦ congrArg (fun f : Equiv.Perm (p ⁻¹' {x}) ↦ f y) hk
  · intro h
    have eq : H hp e = (hp.monodromyPerm x).ker := by
      ext γ
      rw [hp.mem_range_mapOfEq_iff_monodromy_eq, MonoidHom.mem_ker, Equiv.Perm.ext_iff]
      exact ⟨fun hz ↦ h γ ⟨e, hz⟩, fun hh ↦ hh e⟩
    rw [eq]; infer_instance

/-- **Normality is equivalent to equal based image subgroups across one fiber.**

In a path-connected covering space fix a sheet $e$ over $x$. Its image subgroup is normal if
and only if the image subgroup at every other sheet over $x$ is the very same subgroup of
$\pi_1(X,x)$, not merely conjugate to it.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Theorem 41.Px(1,3), printed p. 210, for coverings in the narrow sense. The formulation
at one marked base fiber is derived here. -/
public theorem normal_iff_fiber_ranges_eq (e : p ⁻¹' {x}) :
    (mapOfEq ⟨p, hp.continuous⟩ e.property).range.Normal ↔ ∀ z : p ⁻¹' {x},
      (mapOfEq ⟨p, hp.continuous⟩ z.property).range =
        (mapOfEq ⟨p, hp.continuous⟩ e.property).range := by
  rw [all_iff hp e]
  constructor
  · intro h z; ext γ
    rw [hp.mem_range_mapOfEq_iff_monodromy_eq, hp.mem_range_mapOfEq_iff_monodromy_eq]
    exact ⟨fun hz ↦ h γ ⟨z, hz⟩ e, fun he ↦ h γ ⟨e, he⟩ z⟩
  · intro h γ ⟨z, hz⟩ y
    apply (hp.mem_range_mapOfEq_iff_monodromy_eq y γ).mp
    rw [h y, ← h z]
    exact (hp.mem_range_mapOfEq_iff_monodromy_eq z γ).mpr hz

/-- **Normality means that a loop with one closed lift closes from every sheet.**

For a path-connected covering and a marked lift of $x$, the based image subgroup is normal if
and only if each parametrized loop at $x$ with at least one closed lift has a closed lift from
every point of the fiber. By unique path lifting, this says that either all its lifts close or
none do.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Theorem 41.Px(1,4), printed p. 210, for coverings in the narrow sense. The single-basepoint
criterion with path-connected total space and explicit parametrized lifts is derived here. -/
public theorem normal_iff_closed_lifts (e : p ⁻¹' {x}) :
    (mapOfEq ⟨p, hp.continuous⟩ e.property).range.Normal ↔ ∀ r : Path x x,
      (∃ l : C(I, E), p ∘ l = r ∧ l 1 = l 0) → ∀ z : p ⁻¹' {x},
        ∃ l : C(I, E), p ∘ l = r ∧ l 1 = l 0 ∧ l 0 = z.val := by
  rw [all_iff hp e]
  constructor
  · rintro h r ⟨l, hl, hc⟩ z
    let γ := fromPath (.mk r)
    let w := liftEquiv hp r ⟨l, hl, hc⟩
    let L := liftEquiv hp r
    let t : {v : p ⁻¹' {x} // hp.monodromy (.mk r) v = v} := ⟨z, h γ ⟨w.val, w.property⟩ z⟩
    exact ⟨(L.symm t).val, (L.symm t).property.1, (L.symm t).property.2,
      (liftEquiv_apply hp r _).symm.trans (congrArg (fun k ↦ k.val.val) (L.apply_symm_apply t))⟩
  · intro h γ ⟨u, hu⟩ z
    obtain ⟨r, hr⟩ := Path.Homotopic.Quotient.mk_surjective γ.asHom
    rw [← hr] at hu ⊢
    let L := liftEquiv hp r
    let v := L.symm ⟨u, hu⟩
    obtain ⟨l, hl, hc, hz⟩ := h r ⟨v.val, v.property⟩ z
    exact Subtype.ext ((hp.monodromy_eq_apply_one (γ := r) (e := z) (Γ := l) hl hz).trans
      (hc.trans hz))


private lemma normal_at {y : X} (e : p ⁻¹' {x}) (v : p ⁻¹' {y}) (h : (H hp e).Normal) :
    (H hp v).Normal := by
  let s := PathConnectedSpace.somePath e.val v.val
  let f : C(E, X) := ⟨p, hp.continuous⟩
  let b := (s.map hp.continuous).cast e.property.symm v.property.symm
  let k := fundamentalGroupMulEquivOfPath b
  have heq : (H hp e).map k.toMonoidHom = H hp v := by
    ext g
    constructor
    · rintro ⟨w, ⟨u, rfl⟩, rfl⟩
      exact ⟨fundamentalGroupMulEquivOfPath s u,
        mapOfEq_fundamentalGroupMulEquivOfPath f e.property v.property s u⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨u, rfl⟩ := (fundamentalGroupMulEquivOfPath s).surjective w
      exact ⟨_, ⟨u, rfl⟩, (mapOfEq_fundamentalGroupMulEquivOfPath f e.property v.property s u).symm⟩
  rw [← heq]
  exact h.map _ k.surjective

/-- **The all-or-none closed-lift test at every base point.**

Let $p:E\to X$ be a covering with path-connected total space and choose one marked sheet.
Its based image subgroup is normal if and only if, for every loop anywhere in $X$, existence
of one closed lift implies existence of a closed lift from every sheet above that base point.
A loop over an empty fiber has no closed lift.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Theorem 41.Px(1,4), printed p. 210, for coverings in the narrow sense. The version
allowing empty fibers outside the marked component is derived here. -/
public theorem normal_iff_all_loops (e : p ⁻¹' {x}) :
    (mapOfEq ⟨p, hp.continuous⟩ e.property).range.Normal ↔ ∀ (y : X) (r : Path y y),
      (∃ l : C(I, E), p ∘ l = r ∧ l 1 = l 0) → ∀ z : p ⁻¹' {y},
        ∃ l : C(I, E), p ∘ l = r ∧ l 1 = l 0 ∧ l 0 = z.val := by
  constructor
  · intro h y r hl z
    exact (normal_iff_closed_lifts hp z).mp (normal_at hp e z h) r hl z
  · intro h; exact (normal_iff_closed_lifts hp e).mpr (h x)

end ClosedLifts
