/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.Galois.GaloisClosure

/-!
# Linear disjointness from a Galois extension that need not be finite

Mathlib's `IntermediateField.LinearDisjoint.of_inf_eq_bot` shows that intermediate fields `A` and
`B` of `E / F` of finite degree, with `A / F` Galois and `A ⊓ B = ⊥`, are linearly disjoint over
`F`. This file drops the finiteness of `A`: a finite extension `B` that meets a Galois extension
`A` of `F` only in `F` is linearly disjoint from it
(`IntermediateField.LinearDisjoint.of_inf_eq_bot_of_isGalois`).

A linear relation over `A` among elements of a basis of `B` has its finitely many coefficients in
a finite Galois subextension `N` of `A / F`, the lift to `E` of the finite Galois subextension of
`A / F` they generate (`FiniteGaloisIntermediateField.adjoin`); as `N ⊓ B = ⊥`, Mathlib's finite
case for `N` makes the relation trivial.

For a field `K` complete for a discrete valuation and a finite extension `L` of `K` in a separable
closure, this is the step of Fontaine–Ouyang's proof of Lemma 1.84 that the maximal unramified
extension `K^ur`, which is Galois over `K`, and a totally ramified `L` are linearly disjoint
over `K`.

## Main results

* `IntermediateField.LinearDisjoint.of_inf_eq_bot_of_isGalois`: `A.LinearDisjoint B` for `A / F`
  Galois, `B / F` finite and `A ⊓ B = ⊥`.

## References

* J. S. Milne, *Fields and Galois Theory* (v5.10): Proposition 3.19 and Corollary 3.20,
  pp. 40–41, the degree formula behind the finite case; §7, p. 95, a Galois extension is a
  directed union of finite Galois extensions.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §1.4.1,
  proof of Lemma 1.84, p. 33.
-/

@[expose] public section

namespace IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- **Linear disjointness from a Galois extension.** Let `A` and `B` be intermediate fields of
`E / F`, with `A / F` Galois, not necessarily finite, and `B / F` finite, such that `A ⊓ B = ⊥`.
Then `A` and `B` are linearly disjoint over `F`. For finite `A` this is Mathlib's
`IntermediateField.LinearDisjoint.of_inf_eq_bot`, which follows from the degree formula of Milne,
*Fields and Galois Theory* (v5.10), Corollary 3.20; the general case reduces to it because a
Galois extension is a directed union of finite Galois extensions (ibid., §7, p. 95). -/
theorem LinearDisjoint.of_inf_eq_bot_of_isGalois {A B : IntermediateField F E} [IsGalois F A]
    [FiniteDimensional F B] (h : A ⊓ B = ⊥) : A.LinearDisjoint B := by
  let b := Module.finBasis F B
  refine LinearDisjoint.of_basis_right b ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  -- the coefficients lie in a finite Galois subextension `N` of `A / F`
  let N' := (FiniteGaloisIntermediateField.adjoin F (Set.range g)).toIntermediateField
  let N := lift N'
  have : IsGalois F N := IsGalois.of_algEquiv (liftAlgEquiv N')
  have : FiniteDimensional F N := (liftAlgEquiv N').toLinearEquiv.finiteDimensional
  have hgN (j : _) : (g j : E) ∈ N :=
    (mem_lift (g j)).mpr (FiniteGaloisIntermediateField.subset_adjoin F _ ⟨j, rfl⟩)
  have hN : N.LinearDisjoint B :=
    LinearDisjoint.of_inf_eq_bot (eq_bot_iff.mpr (h ▸ inf_le_inf_right B (lift_le N')))
  have hli := hN.linearIndependent_right b.linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  have := hli (fun j ↦ ⟨g j, hgN j⟩) (by simpa [Algebra.smul_def] using hg) i
  exact Subtype.ext (congrArg Subtype.val this :)

end IntermediateField
