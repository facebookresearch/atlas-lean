/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Maps.FiberComponents
import Mathlib.Topology.LocalAtTarget
import Mathlib.Tactic

/-! # Pulling the fiber-component quotient back along the base -/

public noncomputable section

open Set Function Topology TopologicalSpace

namespace FiberComponent

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

local notation "PB(" f "," g ")" => Subtype (fun p : _ × _ ↦ f (Prod.fst p) = g (Prod.snd p))
local notation "M(" f ")" => Quotient (relation f)
local notation "q(" f ")" => Quotient.mk (relation f)
local notation "sndB(" f "," g ")" => (fun a : PB(f,g) ↦ Prod.snd (Subtype.val a))

omit [TopologicalSpace Y] in
private lemma fiber_snd (f : X → Y) (g : Z → Y) (z : Z) :
    Nonempty ((sndB(f,g) ⁻¹' {z}) ≃ₜ (f ⁻¹' {g z})) := by
  refine ⟨{ toFun := fun a ↦ ⟨a.val.val.1, a.val.prop.trans (congrArg g a.prop)⟩
            invFun := fun x ↦ ⟨⟨(x.val,z),x.prop⟩,rfl⟩
            left_inv := ?_
            right_inv := fun _ ↦ rfl
            continuous_toFun := ((continuous_fst.comp continuous_subtype_val).comp
              continuous_subtype_val).subtype_mk _
            continuous_invFun := ((continuous_subtype_val.prodMk continuous_const).subtype_mk
              _).subtype_mk _ }⟩
  rintro ⟨⟨⟨x,w⟩,e⟩,hw⟩; exact Subtype.ext (Subtype.ext (Prod.ext rfl (Eq.symm hw)))

/-- **The middle space of a proper map commutes with base change.**

Pull a proper map $f:X\to Y$ of Hausdorff spaces back along a map $g:Z\to Y$. Collapsing the
connected components of the new fibers gives a space homeomorphic, over $Z$, to the pullback
of the original middle space. On representatives the homeomorphism sends the class of $(x,z)$
to $([x],z)$. The result holds for any topology on $Z$ and even for an arbitrary function
$g$ when both equalizer subsets are given their subspace topologies.

Source: Base-change statement derived here. For the classical compact metric middle space see
M. Brooks, [*Varilets: Additive Decomposition, Topological Total Variation, and Filtering of
Scalar Fields*](https://arxiv.org/pdf/1503.04867), §1.1, pp. 3–4. -/
theorem base_change (f : X → Y) [T2Space X] [T2Space Y] (hf : IsProperMap f) (g : Z → Y) :
    ∃ e : M(sndB(f,g)) ≃ₜ PB(value f,g),
      (∀ a : PB(f,g), (e (q(sndB(f,g)) a)).val = (q(f) a.val.1,a.val.2)) ∧
        ∀ m, (e m).val.2 = value sndB(f,g) m := by
  rcases factorization f hf with ⟨_,hq,hproper,_,hconn,hl,_⟩
  let v := sndB(value f,g)
  let u (a : PB(f,g)) : PB(value f,g) := ⟨(q(f) a.val.1,a.val.2),a.prop⟩
  have hc : Continuous u := ((hq.continuous.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  have onto : Surjective u := by
    rintro ⟨⟨m,z⟩,h⟩; obtain ⟨x,rfl⟩ := hq.surjective m; exact ⟨⟨(x,z),h⟩,rfl⟩
  have closed : IsClosedMap u := (hproper.universally_closed Z).restrictPreimage
    {p : M(f) × Z | value f p.1 = g p.2}
  have mon (b : PB(value f,g)) : IsConnected (u ⁻¹' {b}) := by
    let F := q(f) ⁻¹' {b.val.1}
    have : ConnectedSpace F := isConnected_iff_connectedSpace.mp (hconn b.val.1)
    let k (x : F) : PB(f,g) := ⟨(x.val,b.val.2),(congrArg (value f) x.prop).trans b.prop⟩
    have hk : Continuous k := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
    have eq : range k = u ⁻¹' {b} := by
      ext a; constructor
      · rintro ⟨x,rfl⟩; exact Subtype.ext (Prod.ext x.prop rfl)
      · intro ha; change u a = b at ha
        have ee := congrArg Subtype.val ha
        exact ⟨⟨a.val.1,congrArg Prod.fst ee⟩,
          Subtype.ext (Prod.ext rfl (congrArg Prod.snd ee).symm)⟩
    rw [← eq]; exact isConnected_range hk
  have light (z : Z) : TotallyDisconnectedSpace (v ⁻¹' {z}) := by
    obtain ⟨e⟩ := fiber_snd (value f) g z; exact e.symm.totallyDisconnectedSpace
  obtain ⟨e,⟨h₁,h₂⟩,_⟩ := comparison sndB(f,g) u v (closed.isQuotientMap hc onto) mon light rfl
  exact ⟨e,fun a ↦ congrArg Subtype.val (congrFun h₁ a),fun m ↦ congrFun h₂ m⟩

end FiberComponent
