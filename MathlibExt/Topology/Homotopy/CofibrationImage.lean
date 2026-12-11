/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.Cofibration
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Sets.Opens
import MathlibExt.Topology.Category.TopCat.MappingCone
import MathlibExt.Topology.Category.TopCat.PushoutOpenComplement
import Mathlib.Topology.Instances.Shrink
import Mathlib.Logic.Small.Set

/-!
# A Hurewicz cofibration is an embedding onto a neighbourhood retract

The map version of homotopy extension does not assume injectivity, closedness or any separation
axioms. Testing it on the cone of the source detects the subspace topology. Away from the apex,
cone coordinates give a left inverse on one open neighbourhood of the image. The map version
is equivalent to being an embedding whose range has the usual subspace extension property.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Chapter 0,
  p. 14; §4.H, Proposition 4H.1 and its proof, pp. 460–461. Page numbers here are those
  of that edition.
-/

universe u v w

open CategoryTheory Limits MonoidalCategory Topology TopologicalSpace Set unitInterval

noncomputable section

namespace ContinuousMap

variable {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B] (i : C(A, B))

/-- **Hurewicz cofibration of spaces.**
A continuous map $i:A\to B$ is a cofibration if, for each map $f:B\to Y$ and homotopy
$h:I\times A\to Y$ starting at $f\circ i$, there is a homotopy $H:I\times B\to Y$ starting
at $f$ such that $H(t,i(a))=h(t,a)$ for all $t$ and $a$. The map $i$ is not assumed to be
an inclusion.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=469),
online edition, §4.H, p. 460, definition immediately preceding Proposition 4H.1. -/
@[expose] public def IsHurewiczCofibration : Prop :=
  ∀ (Y : Type (max u v)) [TopologicalSpace Y] (f : C(B, Y)) (h : C(I × A, Y)),
    (∀ a, h (0, a) = f (i a)) → ∃ H : C(I × B, Y),
      (∀ b, H (0, b) = f b) ∧ ∀ t a, H (t, i a) = h (t, a)

namespace IsHurewiczCofibration

variable {i}

/-- **Homotopy extension along a cofibration into an arbitrary target.**
Let $i:A\to B$ be a Hurewicz cofibration. For every target $Y$, compatible maps on $B$ at time
zero and on $I\times A$ extend to a continuous homotopy on $I\times B$ with those exact values.
There is no size bound on the target space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=469),
online edition, §4.H, p. 460, for homotopy extension with unrestricted target. The size
reduction from tests on spaces no larger in universe than the source and ambient space is
derived here. -/
public theorem extend (hi : i.IsHurewiczCofibration) {Y : Type w} [TopologicalSpace Y]
    (f : C(B, Y)) (h : C(I × A, Y)) (h₀ : ∀ a, h (0, a) = f (i a)) :
    ∃ H : C(I × B, Y), (∀ b, H (0, b) = f b) ∧ ∀ t a, H (t, i a) = h (t, a) := by
  -- Only the values already present in the two pieces need to be used by an extension.
  let T := range (Sum.elim (⇑f) (⇑h))
  let e := Shrink.homeomorph.{max u v} T
  let f' : C(B, T) := ⟨fun b ↦ ⟨f b, ⟨Sum.inl b, rfl⟩⟩, by
    apply Continuous.subtype_mk; exact f.continuous⟩
  let h' : C(I × A, T) := ⟨fun z ↦ ⟨h z, ⟨Sum.inr z, rfl⟩⟩, by
    apply Continuous.subtype_mk; exact h.continuous⟩
  let E : C(T, Shrink.{max u v} T) := ⟨e, e.continuous⟩
  obtain ⟨H, hf, hh⟩ := hi _ (E.comp f') (E.comp h') (fun a ↦ congrArg e (Subtype.ext (h₀ a)))
  let back : C(Shrink.{max u v} T, Y) :=
    ⟨fun z ↦ (e.symm z).val, continuous_subtype_val.comp e.symm.continuous⟩
  refine ⟨back.comp H, fun b ↦ ?_, fun t a ↦ ?_⟩
  · change (e.symm (H (0, b))).val = _
    rw [hf]; exact congrArg Subtype.val (e.symm_apply_apply (f' b))
  · change (e.symm (H (t, i a))).val = _
    rw [hh]; exact congrArg Subtype.val (e.symm_apply_apply (h' (t, a)))

private def sweep (X : TopCat.{u}) : C(I × X, X.cone) :=
  ⟨fun z ↦ X.coneCylinder (z.2, TopCat.I.homeomorph.symm (unitInterval.symm z.1)),
    X.coneCylinder.hom.continuous.comp (continuous_snd.prodMk
      (TopCat.I.homeomorph.symm.continuous.comp
        (unitInterval.continuous_symm.comp continuous_fst)))⟩

private lemma sweep_zero (X : TopCat.{u}) (a : X) : sweep X (0, a) = X.conePoint PUnit.unit :=
  TopCat.coneCylinder_eq_conePoint_of_snd_eq_one _ _ (by apply TopCat.I.homeomorph.injective; simp)

private lemma sweep_one (X : TopCat.{u}) (a : X) : sweep X (1, a) = X.coneBase a := by
  have h : TopCat.I.homeomorph.symm (unitInterval.symm 1) = (0 : TopCat.I.{u}) := by
    apply TopCat.I.homeomorph.injective; simp
  change X.coneCylinder (a, _) = _
  rw [h]; rfl

private lemma endpoint (hi : i.IsHurewiczCofibration) :
    ∃ f : C(B, (TopCat.of A).cone), ∀ a, f (i a) = (TopCat.of A).coneBase a := by
  let X := TopCat.of A
  obtain ⟨H, _, hh⟩ := hi.extend (.const B (X.conePoint PUnit.unit)) (sweep X) (sweep_zero X)
  exact ⟨H.comp ⟨fun b ↦ (1, b), by fun_prop⟩, fun a ↦ (hh 1 a).trans (sweep_one X a)⟩

/-- **A cofibration embeds its source.**
Every Hurewicz cofibration $i:A\to B$ is injective and gives a homeomorphism from $A$ onto
$i(A)$ with the subspace topology from $B$. No separation axiom is required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=469),
online edition, §4.H, Proposition 4H.1, pp. 460–461. -/
public theorem isEmbedding (hi : i.IsHurewiczCofibration) : IsEmbedding i := by
  obtain ⟨f, hf⟩ := endpoint hi
  apply IsEmbedding.of_comp i.continuous f.continuous
  rw [show f ∘ i = (TopCat.of A).coneBase from funext hf]
  exact (TopCat.of A).coneBase_isEmbedding

private abbrev offTip (X : TopCat.{u}) : Set X.cone := {z | X.coneHeight z ≠ 1}

private lemma open_offTip (X : TopCat.{u}) : IsOpen (offTip X) := by
  have ho : IsOpen ({1}ᶜ : Set unitInterval) := isClosed_singleton.isOpen_compl
  have he : offTip X = (fun z ↦ TopCat.I.homeomorph (X.coneHeight z)) ⁻¹' ({1}ᶜ : Set I) := by
    ext z
    change X.coneHeight z ≠ 1 ↔ TopCat.I.homeomorph (X.coneHeight z) ≠ 1
    rw [← TopCat.I.homeomorph_one, TopCat.I.homeomorph.injective.ne_iff]
  rw [he]; exact ho.preimage (TopCat.I.homeomorph.continuous.comp X.coneHeight.hom.continuous)

private lemma base_mem (X : TopCat.{u}) (a : X) : X.coneBase a ∈ offTip X := by
  have ht : X.coneHeight (X.coneBase a) = 0 :=
    ConcreteCategory.congr_hom (TopCat.coneCylinder_coneHeight X) (a, (0 : TopCat.I))
  change X.coneHeight (X.coneBase a) ≠ 1
  rw [ht]
  exact fun h ↦ zero_ne_one (congrArg (fun t : TopCat.I ↦ (TopCat.I.homeomorph t : ℝ)) h)

private def offTipChart (X : TopCat.{u}) : (X.coneCylinder ⁻¹' offTip X) ≃ₜ (offTip X) := by
  apply IsHomeomorph.homeomorph ((offTip X).restrictPreimage X.coneCylinder)
  have sq := (IsPushout.of_hasPushout (TopCat.ι₁ : X ⟶ X ⊗ TopCat.I)
    (TopCat.isTerminalPUnit.from X)).flip
  apply TopCat.isHomeomorph_restrictPreimage_inr_of_isPushout sq (open_offTip X)
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hz (ConcreteCategory.congr_hom (TopCat.conePoint_coneHeight X) z)
  · rintro z hz ⟨a, rfl⟩
    exact hz (ConcreteCategory.congr_hom (TopCat.coneCylinder_coneHeight X) (a, (1 : TopCat.I)))

private def recover (X : TopCat.{u}) : C(offTip X, X) :=
  ⟨fun z ↦ ((offTipChart X).symm z).val.1,
    (CartesianMonoidalCategory.fst X TopCat.I).hom.continuous.comp
      (continuous_subtype_val.comp (offTipChart X).symm.continuous)⟩

private lemma recover_base (X : TopCat.{u}) (a : X) :
    recover X ⟨X.coneBase a, base_mem X a⟩ = a := by
  let z : X.coneCylinder ⁻¹' offTip X := ⟨(a, 0), base_mem X a⟩
  change ((offTipChart X).symm ((offTipChart X) z)).val.1 = a
  rw [Homeomorph.symm_apply_apply]

/-- **The image of a cofibration is a retract of an open neighbourhood.**
For a Hurewicz cofibration $i:A\to B$ there is an open set $V\subseteq B$ containing $i(A)$
such that $i$, regarded as a map $A\to V$, admits a continuous left inverse $V\to A$.
The neighbourhood works for the whole source at once; no deformation retraction is asserted.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=470),
online edition, §4.H, proof of Proposition 4H.1, p. 461, for recovering the source topology
by extending a homotopy. The open-neighbourhood retraction is derived here. -/
public theorem exists_neighborhood_leftInverse (hi : i.IsHurewiczCofibration) :
    ∃ (V : Opens B) (j : C(A, V)) (r : C(V, A)), (∀ a, (j a).val = i a) ∧
      Function.LeftInverse r j := by
  obtain ⟨f, h⟩ := endpoint hi
  let X := TopCat.of A
  let V : Opens B := ⟨f ⁻¹' offTip X, (open_offTip X).preimage f.continuous⟩
  have hiV (a : A) : i a ∈ V := by change f (i a) ∈ offTip X; rw [h]; exact base_mem X a
  let j : C(A, V) := ⟨fun a ↦ ⟨i a, hiV a⟩, i.continuous.subtype_mk hiV⟩
  let t : C(V, offTip X) := ⟨fun b ↦ ⟨f b.val, b.2⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk (fun b : V ↦ b.2)⟩
  refine ⟨V, j, (recover X).comp t, fun _ ↦ rfl, fun a ↦ ?_⟩
  exact (congrArg (recover X) (Subtype.ext (h a))).trans (recover_base X a)

/-- **Cofibrations are precisely the embeddings whose ranges have homotopy extension.**
A continuous map $i:A\to B$ has homotopy extension if and only if it embeds $A$ in $B$
and the subspace $i(A)\subseteq B$ has the homotopy extension property. The latter tests
extensions for the inclusion of the range, not for a separately chosen parametrization.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=469),
online edition, §4.H, p. 460, the comparison with inclusions preceding Proposition 4H.1,
and pp. 460–461 for the embedding theorem; Chapter 0, p. 14, for homotopy extension of a pair. -/
public theorem iff_range : i.IsHurewiczCofibration ↔
    IsEmbedding i ∧ Set.HasHomotopyExtensionProperty.{v,v} (range i) := by
  constructor
  · intro hi
    let e := hi.isEmbedding.toHomeomorph
    refine ⟨hi.isEmbedding, ?_⟩
    intro Y _ f h h₀
    let k := h.comp ((ContinuousMap.id I).prodMap ⟨e, e.continuous⟩)
    obtain ⟨H, hinit, hres⟩ := hi.extend f k (fun a ↦ h₀ (e a))
    refine ⟨H, hinit, fun t z ↦ ?_⟩
    obtain ⟨a, rfl⟩ := e.surjective z
    exact hres t a
  · rintro ⟨he, hi⟩
    let j : C(range i, B) := ⟨Subtype.val, continuous_subtype_val⟩
    have hj : j.IsHurewiczCofibration := hi
    intro Y _ f h h₀
    let e := he.toHomeomorph
    let k := h.comp ((ContinuousMap.id I).prodMap ⟨e.symm, e.symm.continuous⟩)
    have hstart (z : range i) : k (0, z) = f z.val := by
      obtain ⟨a, rfl⟩ := e.surjective z
      change h (0, e.symm (e a)) = f (i a)
      rw [e.symm_apply_apply, h₀]
    obtain ⟨H, hinit, hres⟩ := hj.extend f k hstart
    refine ⟨H, hinit, fun t a ↦ ?_⟩
    have hz := hres t (e a)
    change H (t, i a) = h (t, e.symm (e a)) at hz
    rwa [e.symm_apply_apply] at hz

/-- **A cofibration with contractible source has a global left inverse.**
If $A$ is contractible and $i:A\to B$ is a Hurewicz cofibration, there is a continuous map
$r:B\to A$ with $r\circ i$ equal to the identity on $A$. No contractibility assumption on $B$
is needed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=469),
online edition, §4.H, p. 460, for the map extension property. The global left inverse for
a contractible source is derived here. -/
public theorem exists_leftInverse_of_contractible [ContractibleSpace A]
    (hi : i.IsHurewiczCofibration) : ∃ r : C(B, A), Function.LeftInverse r i := by
  obtain ⟨a, ⟨H⟩⟩ := id_nullhomotopic A
  obtain ⟨F, _, hres⟩ := hi.extend (.const B a) H.symm.toContinuousMap H.symm.map_zero_left
  exact ⟨F.comp ⟨fun b ↦ (1, b), by fun_prop⟩, fun x ↦ (hres 1 x).trans (H.symm.map_one_left _)⟩

end IsHurewiczCofibration

end ContinuousMap

end
