/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.Normal.Closure

/-!
# Linear disjointness from a Galois extension that need not be finite

Mathlib's `IntermediateField.LinearDisjoint.of_inf_eq_bot` shows that intermediate fields `A` and
`B` of `E / F` of finite degree, with `A / F` Galois and `A ⊓ B = ⊥`, are linearly disjoint over
`F`. This file drops the finiteness of `A`: a finite extension `B` that meets a Galois extension
`A` of `F` only in `F` is linearly disjoint from it
(`IntermediateField.LinearDisjoint.of_inf_eq_bot_of_isGalois`).

A linear relation over `A` among elements of a basis of `B` has its finitely many coefficients in
a finite Galois subextension `N` of `A / F`, the image in `E` of a normal closure inside `A`; as
`N ⊓ B = ⊥`, Mathlib's finite case for `N` makes the relation trivial.

For a field `K` complete for a discrete valuation and a finite extension `L` of `K` in a separable
closure, this is the step of Fontaine–Ouyang's proof of Lemma 1.84 that the maximal unramified
extension `K^ur`, which is Galois over `K`, and a totally ramified `L` are linearly disjoint
over `K`.

## Main results

* `IntermediateField.LinearDisjoint.of_inf_eq_bot_of_isGalois`: `A.LinearDisjoint B` for `A / F`
  Galois, `B / F` finite and `A ⊓ B = ⊥`.

## References

* J. S. Milne, *Fields and Galois Theory* (v5.10), Proposition 3.19 and Corollary 3.20.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §1.4.1,
  proof of Lemma 1.84, p. 33.
-/

@[expose] public section

namespace IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- A finite subset of a Galois intermediate field `A` of `E / F` lies in a finite Galois
intermediate field of `E / F` contained in `A`. -/
private theorem exists_finiteDimensional_isGalois_le_of_finite {A : IntermediateField F E}
    [IsGalois F A] {S : Set E} (hS : S.Finite) (hSA : S ⊆ A) :
    ∃ N : IntermediateField F E, S ⊆ N ∧ N ≤ A ∧ IsGalois F N ∧ FiniteDimensional F N := by
  set S' : Set A := A.val ⁻¹' S
  have : Finite S' := (hS.preimage A.val.injective.injOn).to_subtype
  have : FiniteDimensional F (adjoin F S') :=
    finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  set N' := normalClosure F (adjoin F S') A
  have : IsGalois F N' := IsGalois.normalClosure F (adjoin F S') A
  have : FiniteDimensional F N' := normalClosure.is_finiteDimensional F (adjoin F S') A
  refine ⟨N'.map A.val, fun x hx ↦ ⟨⟨x, hSA hx⟩, le_normalClosure _ (subset_adjoin F S' hx), rfl⟩,
    ?_, IsGalois.of_algEquiv (N'.equivMap A.val),
    LinearEquiv.finiteDimensional (N'.equivMap A.val).toLinearEquiv⟩
  rintro _ ⟨y, -, rfl⟩
  exact y.2

/-- **Linear disjointness from a Galois extension** (Milne, *Fields and Galois Theory*,
Corollary 3.20). Let `A` and `B` be intermediate fields of `E / F`, with `A / F` Galois, not
necessarily finite, and `B / F` finite, such that `A ⊓ B = ⊥`. Then `A` and `B` are linearly
disjoint over `F`. -/
theorem LinearDisjoint.of_inf_eq_bot_of_isGalois {A B : IntermediateField F E} [IsGalois F A]
    [FiniteDimensional F B] (h : A ⊓ B = ⊥) : A.LinearDisjoint B := by
  let b := Module.finBasis F B
  refine LinearDisjoint.of_basis_right b ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨N, hSN, hNA, _, _⟩ := exists_finiteDimensional_isGalois_le_of_finite (A := A)
    (Set.finite_range fun j ↦ (g j : E)) (by rintro _ ⟨j, rfl⟩; exact (g j).2)
  have hN : N.LinearDisjoint B :=
    LinearDisjoint.of_inf_eq_bot (eq_bot_iff.mpr (h ▸ inf_le_inf_right B hNA))
  have hli := hN.linearIndependent_right b.linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  have := hli (fun j ↦ ⟨g j, hSN ⟨j, rfl⟩⟩) (by simpa [Algebra.smul_def] using hg) i
  exact Subtype.ext (congrArg Subtype.val this :)

end IntermediateField
