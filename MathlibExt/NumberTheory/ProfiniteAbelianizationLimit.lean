/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Limits
public import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic

/-!
# Finite quotient coordinates on the topological abelianization

## References

* J. S. Milne, *Fields and Galois Theory*, Exercise 7-3.
-/
namespace ProfiniteGrp
open Function Topology
private abbrev O (G : ProfiniteGrp) :=
  OpenNormalSubgroup G

private abbrev FQ {G : ProfiniteGrp} (U : O G) :=
  Group.Abelianization (G ⧸ U.toSubgroup)

private abbrev red {G : ProfiniteGrp} (U : O G) : G →* FQ U :=
  Group.Abelianization.of.comp (QuotientGroup.mk' U.toSubgroup)

private abbrev down {G : ProfiniteGrp} {U V : O G} (h : U ≤ V) : FQ U →* FQ V :=
  Group.Abelianization.map (QuotientGroup.map _ _ (MonoidHom.id _) h)

private def compatible (G : ProfiniteGrp) : Subgroup (∀ U : O G, FQ U)
    where
  carrier := {v | ∀ (U V : O G) (h : U ≤ V), down h (v U) = v V}
  one_mem' _ _ _ := map_one _
  mul_mem' ha hb U V h := (map_mul _ _ _).trans (congrArg₂ (· * ·) (ha U V h) (hb U V h))
  inv_mem' ha U V h := (map_inv _ _).trans (congrArg Inv.inv (ha U V h))

private def coords (G : ProfiniteGrp) : G →* compatible G
    where
  toFun x := ⟨fun U => red U x, fun _ _ _ => rfl⟩
  map_one' := Subtype.ext (funext fun U => map_one (red U))
  map_mul' x y := Subtype.ext (funext fun U => map_mul (red U) x y)

private lemma kernelAt {G : ProfiniteGrp} (U : O G) :
    (red U).ker = commutator G ⊔ U.toSubgroup := by
  let f := QuotientGroup.mk' U.toSubgroup
  change (Group.Abelianization.of.comp f).ker = _
  rw [← MonoidHom.comap_ker, Group.Abelianization.ker_of, ←
    map_commutator_of_surjective (QuotientGroup.mk'_surjective U.toSubgroup),
    Subgroup.comap_map_eq, QuotientGroup.ker_mk']

private lemma kernelAll (G : ProfiniteGrp) :
    (coords G).ker = (commutator G).topologicalClosure := by
  let H := (commutator G).topologicalClosure
  let K : ClosedSubgroup G := ⟨H, (commutator G).isClosed_topologicalClosure⟩
  have closedU (U : O G) : IsClosed ((red U).ker : Set G) := by
    rw [kernelAt]
    exact (⟨_, Subgroup.isOpen_mono le_sup_right U.isOpen⟩ : OpenSubgroup G).isClosed
  have kernel (x : G) : x ∈ (coords G).ker ↔ ∀ U : O G, x ∈ (red U).ker := by
    constructor
    · intro hx U; exact congrArg (fun z : compatible G => z.val U) hx
    · intro hx; exact Subtype.ext (funext hx)
  refine le_antisymm ?_ ?_
  · intro x hx; change x ∈ K.toSubgroup; rw [closedSubgroup_eq_sInf_open K]
    apply Subgroup.mem_sInf.mpr; intro N hn
    have hN : N.Normal :=
      Subgroup.Normal.of_commutator_le G ((Subgroup.le_topologicalClosure _).trans hn.2)
    let U : O G := { N with isOpen' := hn.1 }; have h := (kernel x).mp hx U
    rw [kernelAt] at h
    exact sup_le ((Subgroup.le_topologicalClosure _).trans hn.2) le_rfl h
  · intro x hx; apply (kernel x).mpr; intro U
    apply (commutator G).topologicalClosure_minimal _ (closedU U) hx; rw [kernelAt]
    exact le_sup_left

local instance finiteQuotientAbelianizationTopology {G : ProfiniteGrp} (U : O G) :
    TopologicalSpace (FQ U) :=
  ⊥

local instance finiteQuotientAbelianizationDiscrete {G : ProfiniteGrp} (U : O G) :
    DiscreteTopology (FQ U) :=
  ⟨rfl⟩

private lemma contRed {G : ProfiniteGrp} (U : O G) : Continuous (red U) := by
  have disc : DiscreteTopology (G ⧸ U.toSubgroup) :=
    QuotientGroup.discreteTopology U.isOpen
  exact
    (show Continuous (Group.Abelianization.of : G ⧸ U.toSubgroup → FQ U) from
          continuous_of_discreteTopology).comp
      (QuotientGroup.continuous_mk (N := U.toSubgroup))

private lemma onto (G : ProfiniteGrp) : Surjective (coords G) := by
  intro v; let t (U : O G) : Set G := {x | red U x = v.val U}
  have cl (U) : IsClosed (t U) := isClosed_eq (contRed U) continuous_const
  have ne (U) : (t U).Nonempty :=
    ((Group.Abelianization.surjective_of _).comp
        (QuotientGroup.mk'_surjective U.toSubgroup))
      (v.val U)
  have dir : Directed (· ⊇ ·) t := by
    have incl {U V : O G} (h : U ≤ V) : t U ⊆ t V := fun x hx =>
      (congrArg (down h) hx).trans (v.2 U V h)
    intro U V
    let W : O G :=
      { U.toSubgroup ⊓ V.toSubgroup with isOpen' := U.isOpen.inter V.isOpen }
    exact ⟨W, incl (show W ≤ U from inf_le_left), incl (show W ≤ V from inf_le_right)⟩
  have nonemptyOpen : Nonempty (O G) := ⟨{ (⊤ : Subgroup G) with isOpen' := isOpen_univ }⟩
  obtain ⟨x, hx⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t dir ne
      (fun U => (cl U).isCompact) cl
  exact ⟨x, Subtype.ext (funext (Set.mem_iInter.mp hx))⟩

/--
**Topological abelianization is the inverse limit of finite quotient abelianizations.**
The finite coordinates are the quotient maps followed by abelianization. Their common kernel is
the closure of the commutator subgroup, and every compatible family is represented by an element
of the profinite group.

Source: posed as an exercise in J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10, Exercise 7-3, p. 104. The proof is given here.
-/
public theorem profinite_abelianization_as_limit_of_finite_abelianizations
    (G : ProfiniteGrp) :
    let Q (U : OpenNormalSubgroup G) := Group.Abelianization (G ⧸ U.toSubgroup)
    let red (U : OpenNormalSubgroup G) : G →* Q U :=
      Group.Abelianization.of.comp (QuotientGroup.mk' U.toSubgroup)
    let down {U V : OpenNormalSubgroup G} (h : U ≤ V) : Q U →* Q V :=
      Group.Abelianization.map (QuotientGroup.map _ _ (MonoidHom.id _) h)
    letI _finiteCoordinateTopology (U : OpenNormalSubgroup G) : TopologicalSpace (Q U) :=
      ⊥
    ∃ H : Subgroup (∀ U : OpenNormalSubgroup G, Q U),
      (∀ v, v ∈ H ↔ ∀ U V (h : U ≤ V), down h (v U) = v V) ∧
        (∀ x : G, (∀ U, red U x = 1) ↔ x ∈ (commutator G).topologicalClosure) ∧
          ∃ e : TopologicalAbelianization G ≃ₜ* H,
            ∀ (x : G) U, (e (QuotientGroup.mk x)).val U = red U x := by
  intro Q r d; refine ⟨compatible G, fun _ => Iff.rfl, ?_, ?_⟩
  · intro x; rw [← kernelAll]
    exact
      ⟨fun h => Subtype.ext (funext h), fun h U =>
        congrArg (fun v : compatible G => v.val U) h⟩
  · let f := coords G; let H := (commutator G).topologicalClosure
    let g := QuotientGroup.lift H f (kernelAll G).ge
    have inj : Injective g := by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]; intro u hu
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H u
      apply (QuotientGroup.eq_one_iff x).mpr
      change x ∈ (commutator G).topologicalClosure; rw [← kernelAll]; exact hu
    have sur : Surjective g := fun v => by
      obtain ⟨x, h⟩ := onto G v
      exact ⟨QuotientGroup.mk x, h⟩
    let e := MulEquiv.ofBijective g ⟨inj, sur⟩
    have ct : Continuous e :=
      (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr
        ((continuous_pi fun U => contRed U).subtype_mk _)
    exact
      ⟨{ ct.homeoOfEquivCompactToT2 (f := e.toEquiv) with map_mul' := e.map_mul },
        fun _ _ => rfl⟩


end ProfiniteGrp
