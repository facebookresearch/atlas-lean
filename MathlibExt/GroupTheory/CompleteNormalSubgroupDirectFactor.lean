/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.Group

/-!
# An extension with complete kernel is a direct product

Let `N` be a normal subgroup of a group `E` that is complete: its center is trivial and every
automorphism of `N` is inner. Then the centralizer `C = C_E(N)` is normal, `N ⊓ C = ⊥` and
`N ⊔ C = ⊤`, so `E` is the internal direct product of `N` and `C`; in particular `C` is a
complement of `N`, and the extension `1 → N → E → E ⧸ N → 1` splits.

An element of `N ∩ C` is central in `N`, hence trivial. For `g ∈ E`, conjugation by `g` restricts
to an automorphism of `N`, which is conjugation by some `n ∈ N`; then `n⁻¹ g ∈ C` and
`g = n (n⁻¹ g) ∈ N ⊔ C`.

## Main results

* `Subgroup.centralizer_normal_and_isComplement'_of_complete`

## References

* J. S. Milne, *Group Theory*, version 4.01 (2025), Proposition 3.22, p. 51,
  https://www.jmilne.org/math/CourseNotes/GT.pdf.
-/

@[expose] public section

namespace Subgroup

/-- **An extension with complete kernel is a direct product.** Let `N` be a normal subgroup of a
group `E` whose center is trivial and all of whose automorphisms are inner. Then the centralizer
`C` of `N` in `E` is normal, `N ⊓ C = ⊥` and `N ⊔ C = ⊤`, so that `E` is the internal direct
product of `N` and `C`; in particular `C` is a complement of `N`.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Proposition 3.22, p. 51,
https://www.jmilne.org/math/CourseNotes/GT.pdf; the proof is derived here. -/
theorem centralizer_normal_and_isComplement'_of_complete {E : Type*} [Group E] (N : Subgroup E)
    [N.Normal] (hZ : center N = ⊥) (hinn : ∀ φ : MulAut N, ∃ n : N, φ = MulAut.conj n) :
    (centralizer (N : Set E)).Normal ∧ N ⊓ centralizer (N : Set E) = ⊥ ∧
      N ⊔ centralizer (N : Set E) = ⊤ ∧ N.IsComplement' (centralizer (N : Set E)) := by
  have hinf : N ⊓ centralizer (N : Set E) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxN, hxC⟩
    have hcen : (⟨x, hxN⟩ : N) ∈ center N := mem_center_iff.mpr fun g =>
      Subtype.ext ((mem_centralizer_iff.mp hxC) g g.2)
    rw [hZ, mem_bot] at hcen
    rw [mem_bot]
    exact congrArg Subtype.val hcen
  have hsup : N ⊔ centralizer (N : Set E) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨n, hn⟩ := hinn (MulAut.conjNormal g)
    have key : (n : E)⁻¹ * g ∈ centralizer (N : Set E) := by
      rw [mem_centralizer_iff]
      intro m hm
      have h := congrArg (fun φ : MulAut N => ((φ ⟨m, hm⟩ : N) : E)) hn
      simp only [MulAut.conjNormal_apply, MulAut.conj_apply, coe_mul, coe_inv] at h
      calc m * ((n : E)⁻¹ * g) = (n : E)⁻¹ * ((n : E) * m * (n : E)⁻¹) * g := by group
        _ = (n : E)⁻¹ * (g * m * g⁻¹) * g := by rw [h]
        _ = (n : E)⁻¹ * g * m := by group
    have hg : g = (n : E) * ((n : E)⁻¹ * g) := by group
    rw [hg]
    exact mul_mem_sup n.2 key
  refine ⟨inferInstance, hinf, hsup, isComplement'_of_disjoint_and_mul_eq_univ
    (disjoint_iff.mpr hinf) ?_⟩
  rw [← normal_mul, hsup, coe_top]

end Subgroup
