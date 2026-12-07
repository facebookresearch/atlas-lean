/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Order.OmegaCompletePartialOrder.ContinuousHom

/-!
# Flat domains and their ω-continuous maps

The flat domain `Part α` has `⊥ = Part.none` below every element and no other strict order
relations. Every ω-chain in it is eventually constant (`Part.exists_forall_eq_ωSup`), so a map out
of a flat domain is ω-continuous as soon as it is monotone (`flat_ωScottContinuous`). `flat₁` and
`flat₃` bundle monotone maps of one and of three flat arguments as ω-continuous maps.
-/

@[expose] public section

namespace OmegaCompletePartialOrder

section Flat

variable {α β : Type*}

/-- In a flat domain, an element below another is `⊥` or equal to it. -/
theorem Part.eq_none_or_eq_of_le {x y : Part α} (h : x ≤ y) : x = Part.none ∨ x = y := by
  rcases Part.eq_none_or_eq_some x with rfl | ⟨a, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Part.eq_some_iff.mpr (h a (Part.mem_some a))).symm

/-- A map out of a flat domain is monotone as soon as its value at `⊥` lies below all values. -/
theorem Part.monotone_of_none_le [Preorder β] {f : Part α → β} (h : ∀ x, f Part.none ≤ f x) :
    Monotone f := by
  intro x y hxy
  rcases Part.eq_none_or_eq_of_le hxy with rfl | rfl
  · exact h y
  · exact le_rfl

/-- **Chains in a flat domain are eventually constant.** Every ω-chain of `Part α` equals its
supremum from some index on. -/
theorem Part.exists_forall_eq_ωSup (c : Chain (Part α)) : ∃ N, ∀ n ≥ N, c n = ωSup c := by
  classical
  by_cases h : ∃ a, Part.some a ∈ c
  · obtain ⟨a, i, hi⟩ := h
    refine ⟨i, fun n hn => ?_⟩
    change c n = Part.ωSup c
    rw [Part.ωSup_eq_some ⟨i, hi⟩]
    exact Part.eq_some_iff.mpr (c.monotone hn a (hi ▸ Part.mem_some a))
  · refine ⟨0, fun n _ => ?_⟩
    change c n = Part.ωSup c
    rw [Part.ωSup_eq_none h]
    rcases Part.eq_none_or_eq_some (c n) with hn | ⟨a, hn⟩
    · exact hn
    · exact absurd ⟨a, n, hn.symm⟩ h

/-- **Monotone maps out of a flat domain are ω-continuous**: they preserve suprema of ω-chains. -/
theorem flat_ωScottContinuous [OmegaCompletePartialOrder β] {f : Part α → β} (hf : Monotone f) :
    ωScottContinuous f := by
  refine ωScottContinuous.of_monotone_map_ωSup ⟨hf, fun c => ?_⟩
  obtain ⟨N, hN⟩ := Part.exists_forall_eq_ωSup c
  apply le_antisymm
  · rw [← hN N le_rfl]
    exact le_ωSup (c.map ⟨f, hf⟩) N
  · refine ωSup_le _ _ fun n => ?_
    change f (c n) ≤ f (ωSup c)
    rw [← hN (max n N) (le_max_right _ _)]
    exact hf (c.monotone (le_max_left _ _))

/-- **Monotone unary maps of flat domains**, as ω-continuous maps. -/
noncomputable def flat₁ (f : Part α → Part β) (hf : Monotone f) : Part α →𝒄 Part β :=
  ContinuousHom.ofFun f (flat_ωScottContinuous hf)

variable {γ δ : Type*}

/-- **Curried maps of three flat arguments**, as ω-continuous maps: a map that is monotone in
each argument. -/
noncomputable def flat₃ (f : Part α → Part β → Part γ → Part δ)
    (h₁ : ∀ y z, Monotone (f · y z)) (h₂ : ∀ x z, Monotone (f x · z))
    (h₃ : ∀ x y, Monotone (f x y ·)) : Part α →𝒄 (Part β →𝒄 (Part γ →𝒄 Part δ)) :=
  ContinuousHom.ofFun
    (fun x => ContinuousHom.ofFun
      (fun y => ContinuousHom.ofFun (f x y) (flat_ωScottContinuous (h₃ x y)))
      (ContinuousHom.ωScottContinuous_of_apply fun z => flat_ωScottContinuous (h₂ x z)))
    (ContinuousHom.ωScottContinuous_of_apply fun y =>
      ContinuousHom.ωScottContinuous_of_apply fun z => flat_ωScottContinuous (h₁ y z))

theorem flat₃_apply (f : Part α → Part β → Part γ → Part δ) (h₁ h₂ h₃) (x y z) :
    flat₃ f h₁ h₂ h₃ x y z = f x y z :=
  rfl

end Flat

end OmegaCompletePartialOrder
