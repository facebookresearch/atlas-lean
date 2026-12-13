/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

/-!
# The boundary gluing of two closed solid tori
-/

public noncomputable section
open Set Metric Topology Function CategoryTheory CategoryTheory.Limits.Types
namespace Topology.SolidTorusGluing
local notation "D" => closedBall (0 : ℂ) 1
local notation "V" => Circle × D
local notation "T" => Circle × Circle

@[expose]
def rim (p : T) : V := (p.1, ⟨(p.2 : ℂ), by simp [mem_closedBall]⟩)

lemma rim_injective : Injective rim := by
  intro a b h
  exact Prod.ext (congrArg (fun p : V => p.1) h) (Subtype.ext (congrArg (fun p : V => p.2.val) h))

lemma continuous_rim : Continuous rim := continuous_fst.prodMk
  ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

/-- **Boundary gluing of two closed solid tori with ordered circle coordinates.**
For a boundary homeomorphism $h:S^1\times S^1\to S^1\times S^1$, take the quotient of the
sum of two copies of $S^1\times D^2$ identifying the left boundary point $(u,v)$ with the
right boundary point $h(u,v)$. The first coordinate is the longitude, the second the disk phase.

Source: Construction used in the cases posed as exercises in O. Viro, O. Ivanov, N. Netsvetaev
and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problems 22.23 and 22.25, printed p. 123. -/
abbrev Space (h : T ≃ₜ T) := Quot (Pushout.Rel (↾rim) (↾(rim ∘ h)))

@[expose]
def left (h : T ≃ₜ T) : C(V, Space h) :=
  ⟨Pushout.inl (↾rim) (↾(rim ∘ h)), continuous_quot_mk.comp continuous_inl⟩
@[expose]
def right (h : T ≃ₜ T) : C(V, Space h) :=
  ⟨Pushout.inr (↾rim) (↾(rim ∘ h)), continuous_quot_mk.comp continuous_inr⟩

lemma seam (h : T ≃ₜ T) (p : T) : left h (rim p) = right h (rim (h p)) :=
  ConcreteCategory.congr_hom (Pushout.condition (↾rim) (↾(rim ∘ h))) p

lemma cross_iff (h : T ≃ₜ T) (x y : V) : left h x = right h y ↔
    ∃ p : T, rim p = x ∧ rim (h p) = y := by
  let f : T ⟶ V := ↾rim
  have : Mono f := (mono_iff_injective f).mpr rim_injective
  exact Pushout.inl_eq_inr_iff f (↾(rim ∘ h)) x y

-- Compact-Hausdorff recognition with the two marked maps kept in the statement.
@[expose]
def recognize {Y : Type*} [TopologicalSpace Y] [T2Space Y] (h : T ≃ₜ T) (f g : C(V, Y))
    (hi : Injective f) (hj : Injective g) (cover : ∀ y, y ∈ range f ∨ y ∈ range g)
    (cross : ∀ x y, f x = g y ↔ ∃ p : T, x = rim p ∧ y = rim (h p)) : Space h ≃ₜ Y := by
  let k : V ⊕ V → Y := Sum.elim f g
  let q : Space h → Y := Quot.lift k (by rintro _ _ ⟨p⟩; exact (cross ..).mpr ⟨p, rfl, rfl⟩)
  have inj : Injective q := by
    rintro ⟨x | x⟩ ⟨y | y⟩ e
    · exact congrArg (left h) (hi e)
    · obtain ⟨p, rfl, rfl⟩ := (cross ..).mp e; exact seam h p
    · obtain ⟨p, rfl, rfl⟩ := (cross ..).mp e.symm; exact (seam h p).symm
    · exact congrArg (right h) (hj e)
  have onto : Surjective q := by
    intro y; rcases cover y with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨left h x, rfl⟩
    · exact ⟨right h x, rfl⟩
  have cont : Continuous q :=
    continuous_quot_lift _ (continuous_sum_dom.mpr ⟨f.continuous, g.continuous⟩)
  exact cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q ⟨inj, onto⟩)

end Topology.SolidTorusGluing
