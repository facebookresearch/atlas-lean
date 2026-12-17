/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.Cofibration
import Mathlib.Topology.Order.DenselyOrdered

/-!
# The cylinder retraction criterion for homotopy extension

A retraction implies the extension property even if the subspace is not closed. The delicate
point is continuity of the map obtained by gluing the initial map to the prescribed homotopy.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Chapter 0, p. 14,
  and Proposition A.18, pp. 533–534. Page numbers here are those of that edition.
  Hatcher (p. 533) attributes the argument for the general converse to A. Strøm,
  *Note on cofibrations II*, Math. Scand. 22 (1968), 130–142 (not read; unverified).
-/

@[expose] public section

open Topology Filter
open scoped unitInterval

universe u v

namespace Set

variable {X : Type u} {A : Set X}

/-- **Bottom and side of a cylinder.** For a set $X$ and a subset $A\subseteq X$, this is the
subset of $[0,1]\times X$ consisting of pairs $(t,x)$ for which $t=0$ or $x\in A$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Proposition A.18, p. 533 (with the time coordinate first). -/
def cylinderBase (A : Set X) : Set (I × X) := {p | p.1 = 0 ∨ p.2 ∈ A}

private lemma bottom_mem (x : X) : ((0 : I), x) ∈ cylinderBase A := Or.inl rfl

private lemma side_mem (t : I) (a : A) : (t, a.val) ∈ cylinderBase A := Or.inr a.property

variable [TopologicalSpace X]

namespace HasHomotopyExtensionProperty

/-- **Extension gives a cylinder retraction.** If $(X,A)$ has the homotopy extension property,
there is a continuous retraction of $[0,1]\times X$ onto $(\{0\}\times X)\cup([0,1]\times A)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, p. 14, and Proposition A.18, p. 533. -/
theorem exists_cylinder_retraction (h : A.HasHomotopyExtensionProperty.{u, u}) :
    ∃ r : C(I × X, A.cylinderBase), Function.LeftInverse r Subtype.val := by
  let f : C(X, A.cylinderBase) := ⟨fun x ↦ ⟨(0, x), bottom_mem x⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩
  let g : C(I × A, A.cylinderBase) := ⟨fun p ↦ ⟨(p.1, p.2.val), side_mem ..⟩,
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  obtain ⟨r, hr₀, hrA⟩ := h A.cylinderBase f g (fun _ ↦ rfl)
  refine ⟨r, ?_⟩
  rintro ⟨⟨t, x⟩, ht | hx⟩
  · change t = 0 at ht
    subst t; exact hr₀ x
  · exact hrA t ⟨x, hx⟩

-- The subspace topology suffices for pasting on the bottom and the side if there is a retraction.
private theorem continuous_glue {Z : Type v} [TopologicalSpace Z] (r : C(I × X, A.cylinderBase))
    (hr : Function.LeftInverse r Subtype.val) (g : A.cylinderBase → Z)
    (hf : Continuous (fun x : X ↦ g ⟨(0, x), bottom_mem x⟩))
    (hh : Continuous (fun p : I × A ↦ g ⟨(p.1, p.2.val), side_mem ..⟩)) : Continuous g := by
  let f (x : X) := g ⟨(0, x), bottom_mem x⟩
  let h (p : I × A) := g ⟨(p.1, p.2.val), side_mem ..⟩
  let R (p : I × X) := (r p).val
  have hR : Continuous R := continuous_subtype_val.comp r.continuous
  have hfix (p : I × X) (hp : p ∈ A.cylinderBase) : R p = p := congrArg Subtype.val (hr ⟨p, hp⟩)
  have htime : Continuous (fun p : A.cylinderBase ↦ p.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hspace : Continuous (fun p : A.cylinderBase ↦ p.1.2) :=
    continuous_snd.comp continuous_subtype_val
  apply continuous_def.mpr
  intro O hO
  have box (t : I) (a : A) (ha : h (t, a) ∈ O) :
      ∃ U ∈ 𝓝 t, ∃ V ∈ 𝓝 a.val, ∀ t' ∈ U, ∀ b : A, b.val ∈ V → h (t', b) ∈ O := by
    obtain ⟨U, hU, W, hW, hsub⟩ := mem_nhds_prod_iff.mp (hh.continuousAt.preimage_mem_nhds
      (hO.mem_nhds ha))
    rw [nhds_subtype, Filter.mem_comap] at hW
    obtain ⟨V, hV, hVW⟩ := hW
    exact ⟨U, hU, V, hV, fun _ ht b hb ↦ hsub ⟨ht, hVW hb⟩⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro p hp
  change ∀ᶠ z in 𝓝 p, g z ∈ O
  by_cases ht : p.1.1 = 0
  · have hbottom : f p.1.2 ∈ O := by
      have he : (⟨(0, p.1.2), bottom_mem _⟩ : A.cylinderBase) = p :=
        Subtype.ext (by ext <;> simp [ht])
      change g p ∈ O at hp
      simpa only [f, he] using hp
    have ef : ∀ᶠ z in 𝓝 p, f z.1.2 ∈ O :=
      (hf.comp hspace).continuousAt.preimage_mem_nhds (hO.mem_nhds hbottom)
    by_cases hcl : p.1.2 ∈ closure A
    · -- At points in the closure of A the time coordinate of r(t,-) is t.
      have htR (t : I) : (R (t, p.1.2)).1 = t := by
        have e : EqOn (fun x ↦ (R (t, x)).1) (fun _ ↦ t) A :=
          fun x hx ↦ congrArg Prod.fst (hfix (t, x) (Or.inr hx))
        exact e.closure ((hR.comp (continuous_const.prodMk continuous_id)).fst) continuous_const hcl
      have hx₀ : R (0, p.1.2) = (0, p.1.2) := hfix _ (bottom_mem _)
      -- Move a short positive time while the spatial projection remains in the bottom open set.
      have e0 : (fun t : I ↦ f (R (t, p.1.2)).2) ⁻¹' O ∈ 𝓝 0 :=
        (hf.comp (hR.comp (continuous_id.prodMk continuous_const)).snd).continuousAt
          |>.preimage_mem_nhds
          (hO.mem_nhds (by change f (R (0, p.1.2)).2 ∈ O; rwa [hx₀]))
      have hclos : (0 : I) ∈ closure (Ioi (0 : I)) := by
        rw [closure_Ioi' ⟨1, zero_lt_one⟩]; exact le_rfl
      obtain ⟨t, hft, htpos⟩ := mem_closure_iff_nhds.mp hclos _ e0
      have ha : (R (t, p.1.2)).2 ∈ A := (r (t, p.1.2)).2.resolve_left
        (by rw [show (r (t, p.1.2)).val.fst = t from htR t]; exact ne_of_gt htpos)
      let a : A := ⟨(R (t, p.1.2)).2, ha⟩
      obtain ⟨U, hU, V, hV, hbox⟩ := box 0 a hft
      have eU : ∀ᶠ z in 𝓝 p, z.val.1 ∈ U := htime.continuousAt.preimage_mem_nhds (ht ▸ hU)
      -- Pull the side neighbourhood back by r(t,-), which fixes every point of A at time t.
      have eV : ∀ᶠ z in 𝓝 p, (R (t, z.val.2)).2 ∈ V :=
        ((hR.comp (continuous_const.prodMk hspace)).snd).continuousAt.preimage_mem_nhds hV
      filter_upwards [ef, eU, eV] with z hfz huz hvz
      rcases z with ⟨⟨u, x⟩, hz | hx⟩
      · change u = 0 at hz
        subst u; exact hfz
      · rw [hfix (t, x) (Or.inr hx)] at hvz
        exact hbox u huz ⟨x, hx⟩ hvz
    · have eout : ∀ᶠ z in 𝓝 p, z.val.2 ∈ (closure A)ᶜ :=
        hspace.continuousAt.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hcl)
      filter_upwards [ef, eout] with z hfz hz
      rcases z with ⟨⟨u, x⟩, hu | hx⟩
      · change u = 0 at hu
        subst u; exact hfz
      · exact (hz (subset_closure hx)).elim
  · have ha : p.1.2 ∈ A := p.2.resolve_left ht
    obtain ⟨U, hU, V, hV, hbox⟩ := box p.1.1 ⟨p.1.2, ha⟩ hp
    have eU := htime.continuousAt (x := p) |>.preimage_mem_nhds hU
    have eV := hspace.continuousAt (x := p) |>.preimage_mem_nhds hV
    have ene := htime.continuousAt (x := p) |>.preimage_mem_nhds (isOpen_ne.mem_nhds ht)
    filter_upwards [eU, eV, ene] with z huz hvz hnz
    exact hbox z.val.1 huz ⟨z.val.2, z.2.resolve_left hnz⟩ hvz

/-- **Cylinder retraction gives homotopy extension.** If the union of the bottom and the side of
$[0,1]\times X$ over $A\subseteq X$ is a retract of the cylinder, then $(X,A)$ has the homotopy
extension property. No closedness or separation hypothesis is required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Proposition A.18, pp. 533–534.
Hatcher (p. 533) attributes the argument for the general converse to A. Strøm,
*Note on cofibrations II*, Math. Scand. 22 (1968), 130–142 (not read; unverified). -/
theorem of_cylinder_retraction (r : C(I × X, A.cylinderBase))
    (hr : Function.LeftInverse r Subtype.val) : A.HasHomotopyExtensionProperty.{u, v} := by
  classical
  intro Y _ f h h₀
  let g (z : A.cylinderBase) := if ha : z.1.2 ∈ A then h (z.1.1, ⟨z.1.2, ha⟩) else f z.1.2
  have g₀ (x : X) : g ⟨(0, x), bottom_mem _⟩ = f x := by
    by_cases hx : x ∈ A <;> simp [g, hx, h₀]
  have gA (p : I × A) : g ⟨(p.1, p.2.val), side_mem ..⟩ = h p := by simp [g, p.2.property]
  have hg : Continuous g :=
    continuous_glue r hr g ((funext g₀) ▸ f.continuous) ((funext gA) ▸ h.continuous)
  refine ⟨⟨g ∘ r, hg.comp r.continuous⟩, ?_, ?_⟩
  · intro x; exact (congrArg g (hr ⟨(0, x), bottom_mem x⟩)).trans (g₀ x)
  · intro t a; exact (congrArg g (hr ⟨(t, a.val), side_mem t a⟩)).trans (gA (t, a))

/-- **Cylinder retraction criterion.** Let $A$ be a subspace of $X$ and give
$B=(\{0\}\times X)\cup([0,1]\times A)$ the topology induced from $[0,1]\times X$.
Homotopy extension for $(X,A)$ is equivalent to the existence of a continuous map
$r\colon [0,1]\times X\to B$ satisfying $r(b)=b$ for every $b\in B$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Proposition A.18, pp. 533–534; Chapter 0, p. 14.
Hatcher (p. 533) attributes the argument for the general converse to A. Strøm,
*Note on cofibrations II*, Math. Scand. 22 (1968), 130–142 (not read; unverified). -/
theorem iff_cylinder_retraction : A.HasHomotopyExtensionProperty.{u, u} ↔
    ∃ r : C(I × X, A.cylinderBase), Function.LeftInverse r Subtype.val :=
  ⟨exists_cylinder_retraction, fun ⟨r, hr⟩ ↦ of_cylinder_retraction r hr⟩

/-- **Hausdorff cofibrations have closed image.** If $X$ is Hausdorff and $(X,A)$ has the
homotopy extension property, then $A$ is closed in $X$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, p. 14. -/
theorem isClosed [T2Space X] (h : A.HasHomotopyExtensionProperty.{u, u}) : IsClosed A := by
  obtain ⟨r, hr⟩ := h.exists_cylinder_retraction
  let j (x : X) := ((1 : I), x)
  have hj : Continuous j := continuous_const.prodMk continuous_id
  have he : A = {x | (r (j x)).val = j x} := by
    ext x
    constructor
    · intro hx; exact congrArg Subtype.val (hr ⟨j x, Or.inr hx⟩)
    · intro hx
      have hm := (r (j x)).property
      rw [show (r (j x)).val = j x from hx] at hm
      exact hm.resolve_left one_ne_zero
  rw [he]
  exact isClosed_eq (continuous_subtype_val.comp (r.continuous.comp hj)) hj

end HasHomotopyExtensionProperty
end Set
