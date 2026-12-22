/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.VectorBundle.MobiusFixedLine
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Tactic

/-! # The sign-quotient presentation of the fixed line -/
noncomputable section
open Set Function Topology
namespace MobiusLine
local notation "Total" => {p : Circle × ℂ // Prod.snd p ∈ line (Prod.fst p)}

public def parametrization : C(Circle × ℝ, Total) := ⟨fun p ↦
  ⟨(p.1 ^ 2, p.2 • (p.1 : ℂ)), (line _).smul_mem _ ((unit_mem _ _).mpr rfl)⟩,
  ((continuous_fst.pow 2).prodMk (continuous_snd.smul
    (continuous_subtype_val.comp continuous_fst))).subtype_mk _⟩

public theorem parametrization_apply (p : Circle × ℝ) :
    (parametrization p).val = (p.1 ^ 2, p.2 • (p.1 : ℂ)) := by rfl

private lemma onto : Surjective parametrization := by
  rintro ⟨⟨z, v⟩, hv⟩; obtain ⟨u, hu⟩ := exists_unit z
  let w : line z := ⟨v, hv⟩
  let r := (basisAt u hu).symm w
  refine ⟨(u, r), Subtype.ext ?_⟩; rw [parametrization_apply]; refine Prod.ext hu ?_
  exact (basisAt_apply u hu r).symm.trans (congrArg Subtype.val ((basisAt u hu).apply_symm_apply w))

public theorem sign_fibers (p q : Circle × ℝ) : parametrization p = parametrization q ↔
    p = q ∨ p = -q := by
  obtain ⟨u, r⟩ := p; obtain ⟨v, s⟩ := q
  constructor
  · intro h; have eq := congrArg Subtype.val h
    rw [parametrization_apply, parametrization_apply] at eq
    have h1 : (u : ℂ) ^ 2 = (v : ℂ) ^ 2 := congrArg (fun p : Circle × ℂ ↦ (p.1 : ℂ)) eq
    have h2 : r • (u : ℂ) = s • (v : ℂ) := congrArg Prod.snd eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with hp | hn
    · obtain rfl : u = v := Circle.ext hp
      exact Or.inl (Prod.ext rfl (smul_left_injective ℝ u.coe_ne_zero h2))
    · obtain rfl : u = -v := Circle.ext hn; right; refine Prod.ext ?_ ?_
      · rfl
      exact smul_left_injective ℝ v.coe_ne_zero (by simpa using congrArg Neg.neg h2)
  · rintro (eq | h)
    · exact congrArg parametrization eq
    · apply Subtype.ext; rw [h, parametrization_apply, parametrization_apply]; simp

/-- **The unit-direction parametrization of the real fixed line is an open quotient.**
Sending a unit direction and a real coefficient to the squared direction and the scaled
vector is an open quotient map onto the fixed-line total space with its subspace topology.

Source: Derived here for the twisted-line example in J. Davis and P. Kirk, *Lecture Notes
in Algebraic Topology*, Graduate Studies in Mathematics 35 (2001), §2.2, p. 31
([author PDF](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=48)). -/
public theorem sign_quotient : IsOpenQuotientMap parametrization := by
  let size (p : Total) := ‖p.val.2‖
  have hc : Continuous size := (continuous_snd.comp continuous_subtype_val).norm
  have hp : IsProperMap (size ∘ parametrization) := by
    convert (isProperMap_dist (0 : ℝ)).comp (isProperMap_snd_of_compactSpace (X := Circle)) using 1
    funext p; simp [size, parametrization_apply]
  have qt := (isProperMap_of_comp_of_t2 parametrization.continuous hc hp).isClosedMap.isQuotientMap
    parametrization.continuous onto
  refine ⟨onto, parametrization.continuous, fun S hS ↦ qt.isOpen_preimage.mp ?_⟩
  have sat : parametrization ⁻¹' (parametrization '' S) = S ∪ (fun p : Circle × ℝ ↦ -p) ⁻¹' S := by
    ext p; constructor
    · rintro ⟨q, hq, eq⟩; rcases (sign_fibers q p).mp eq with rfl | rfl
      · exact Or.inl hq
      · exact Or.inr hq
    · rintro (hp | hn)
      · exact ⟨p, hp, rfl⟩
      · exact ⟨-p, hn, (sign_fibers ..).mpr (Or.inr rfl)⟩
  rw [sat]; exact hS.union (hS.preimage continuous_neg)

end MobiusLine
end
