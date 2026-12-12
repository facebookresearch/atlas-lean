/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RamificationInertia.FiniteUnramifiedSup
public import MathlibExt.NumberTheory.RamificationInertia.TotallyRamifiedMeetUnramified
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# A totally ramified extension meets the maximal unramified extension in the base

Let `A` be a discrete valuation ring with fraction field `K` and `Ω / K` a field extension
in which the integral closure of `A` in every finite intermediate field is a discrete valuation
ring and a finite `A`-module. If `L` is a finite, totally ramified intermediate field, its
ramification index being `[L : K]`, then `L` meets the maximal unramified subextension of `Ω / K`
relative to `A` in `K`
(`IntermediateField.inf_maximalUnramifiedSubextension_eq_bot_of_ramificationIdx_eq_finrank`).

The finite unramified intermediate fields form a directed family, by
`IntermediateField.IsFiniteUnramified.sup`, whose supremum is the maximal unramified subextension.
The intersection `N` of `L` with it is finite over `K`, hence a compact element of the lattice of
intermediate fields, so `N` lies in one finite unramified `E`; and
`IntermediateField.inf_eq_bot_of_ramificationIdx_eq_finrank_of_isFiniteUnramified` gives
`L ⊓ E = ⊥`.

## Main results

* `IntermediateField.inf_maximalUnramifiedSubextension_eq_bot_of_ramificationIdx_eq_finrank`.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §1.4.1,
  proof of Lemma 1.84, p. 33; §1.3.2, p. 24.
* J. S. Milne, *Algebraic Number Theory* (v3.08): Corollaries 7.51 and 7.52, p. 128.
-/

@[expose] public section

open IsLocalRing

namespace IntermediateField

/-- A finite-dimensional intermediate field is a compact element of the lattice of intermediate
fields. -/
private theorem isCompactElement_of_finiteDimensional {F E : Type*} [Field F] [Field E]
    [Algebra F E] (N : IntermediateField F E) [FiniteDimensional F N] : IsCompactElement N := by
  classical
  let b := Module.finBasis F N
  have h : adjoin F (Set.range fun i => (b i : E)) = N := by
    refine le_antisymm (adjoin_le_iff.mpr ?_) fun x hx => ?_
    · rintro _ ⟨i, rfl⟩
      exact (b i).2
    · have hsum := b.sum_repr ⟨x, hx⟩
      have hx' : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : E) := by
        have := congrArg (fun v : N => (v : E)) hsum
        push_cast at this
        exact this.symm
      rw [hx']
      exact sum_mem fun i _ => smul_mem _ (subset_adjoin F _ (Set.mem_range_self i))
  rw [← h]
  exact adjoin_finite_isCompactElement (Set.finite_range _)

variable {A K Ω : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K]
  [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

/-- **A totally ramified extension meets the maximal unramified extension in the base.** Let `A`
be a discrete valuation ring with fraction field `K`, and `Ω / K` a field extension such that for
every finite intermediate field `E` the integral closure of `A` in `E` is a discrete valuation
ring and a finite `A`-module. Let `L` be an intermediate field with `L / K` finite and totally
ramified, the ramification index of the maximal ideal of the integral closure of `A` in `L` over
`A` being `[L : K]`. Then `L` meets the maximal unramified subextension of `Ω / K` relative to `A`
in `K`. -/
theorem inf_maximalUnramifiedSubextension_eq_bot_of_ramificationIdx_eq_finrank
    (hD : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E],
      IsDiscreteValuationRing (integralClosure A E))
    (hF : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E],
      Module.Finite A (integralClosure A E))
    {L : IntermediateField K Ω} [FiniteDimensional K L]
    (hL : (maximalIdeal (integralClosure A L)).ramificationIdx A = Module.finrank K L) :
    L ⊓ maximalUnramifiedSubextension A K Ω = ⊥ := by
  set N := L ⊓ maximalUnramifiedSubextension A K Ω
  have : FiniteDimensional K N :=
    Module.Finite.of_injective (IntermediateField.inclusion (inf_le_left : N ≤ L)).toLinearMap
      (IntermediateField.inclusion (inf_le_left : N ≤ L)).injective
  -- The maximal unramified subextension is the supremum of the finite unramified ones.
  set s : Set (IntermediateField K Ω) := {E | IsFiniteUnramified A E}
  have hU : maximalUnramifiedSubextension A K Ω = sSup s :=
    le_antisymm (maximalUnramifiedSubextension_le_iff.mpr fun E hE => le_sSup hE)
      (sSup_le fun E hE => le_maximalUnramifiedSubextension hE)
  have hNU : N ≤ sSup s := hU ▸ inf_le_right
  rcases s.eq_empty_or_nonempty with hs | hs
  · rw [hs, sSup_empty] at hNU
    exact le_bot_iff.mp hNU
  -- They form a directed family, so `N` lies in one of them.
  have hdir : DirectedOn (· ≤ ·) s := fun E₁ h₁ E₂ h₂ => by
    have h₂' : IsFiniteUnramified A E₂ := h₂
    have := h₂'.1
    have := hD E₂
    have := hF E₂
    exact ⟨E₁ ⊔ E₂, IsFiniteUnramified.sup h₁ h₂', le_sup_left, le_sup_right⟩
  obtain ⟨E, hE, hNE⟩ := (isCompactElement_iff_le_of_directed_sSup_le N).mp
    (isCompactElement_of_finiteDimensional N) s hs hdir hNU
  have hLE := inf_eq_bot_of_ramificationIdx_eq_finrank_of_isFiniteUnramified hD hF hL hE
  exact le_bot_iff.mp ((le_inf inf_le_left hNE).trans hLE.le)

end IntermediateField
