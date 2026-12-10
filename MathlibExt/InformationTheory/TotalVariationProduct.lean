/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.DobrushinContraction
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Total variation distance of product measures

For probability measures on measurable spaces, the total variation distance
`TV(μ, ν) = sup_B |μ(B) - ν(B)|` (`totalVariationDist`, the supremum over measurable sets `B`)
does not increase under a measurable map, is unchanged by a measurable equivalence, and is at most
additive over independent products:

* `totalVariationDist_map_le`: `TV(f₊μ, f₊ν) ≤ TV(μ, ν)` for a measurable map `f`;
* `totalVariationDist_map_measurableEquiv`: `TV(e₊μ, e₊ν) = TV(μ, ν)` for a measurable
  equivalence `e`;
* `totalVariationDist_prod_le`: `TV(μ₁ ⊗ μ₂, ν₁ ⊗ ν₂) ≤ TV(μ₁, ν₁) + TV(μ₂, ν₂)`;
* `totalVariationDist_pi_le`: for a finite family, `TV(⨂ᵢ μᵢ, ⨂ᵢ νᵢ) ≤ ∑ᵢ TV(μᵢ, νᵢ)`
  (`Measure.pi`).

## Implementation notes

The proofs use the data-processing inequality `totalVariationDist_comp_le_self` for Markov kernels:
a measurable map is a deterministic kernel, and `μ₁ ⊗ ρ` is the image of `μ₁` under the kernel
`x ↦ δₓ ⊗ ρ`. The product bound replaces one factor at a time and applies the triangle inequality;
the bound for `Measure.pi` follows by induction on the number of factors, splitting off the first
one with `MeasurableEquiv.piFinSuccAbove`, and a finite index type is reindexed by `Fin n`.

## References

* A. Sahai and S. Vadhan, *A complete problem for statistical zero knowledge*, J. ACM 50 (2003)
  196–249: Section 2.3 (Facts 2.3 and 2.4) and the proof of Lemma 3.4 (pp. 209–210).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.InformationTheory.DobrushinContraction (totalVariationDist_comp_le_self)

namespace MathlibExt.InformationTheory.TotalVariationProduct

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

-- The distance depends on the two measures only, not on the finiteness instances.
private theorem totalVariationDist_congr {μ μ' ν ν' : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [IsFiniteMeasure μ'] [IsFiniteMeasure ν'] (h₁ : μ = μ') (h₂ : ν = ν') :
    totalVariationDist μ ν = totalVariationDist μ' ν' := by
  subst h₁ h₂
  rfl

/-- **Total variation does not increase under a measurable map.** For probability measures `μ` and
`ν` on a measurable space `X` and a measurable map `f : X → Y`,

`TV(f₊μ, f₊ν) ≤ TV(μ, ν)`,

where `f₊μ = μ.map f` is the image measure.

Source: A. Sahai and S. Vadhan, *A complete problem for statistical zero knowledge*, J. ACM 50
(2003) 196–249 (Section 2.3, Fact 2.4: statistical difference does not increase under a
randomized procedure, applying a function being a special case, stated there for distributions on
discrete sets); derived here: the form for a measurable map between measurable spaces, from the
data-processing inequality `totalVariationDist_comp_le_self` for the deterministic kernel of
`f`. -/
theorem totalVariationDist_map_le {f : X → Y} (hf : Measurable f) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    totalVariationDist (μ.map f) (ν.map f) ≤ totalVariationDist μ ν := by
  calc totalVariationDist (μ.map f) (ν.map f)
      = totalVariationDist (Kernel.deterministic f hf ∘ₘ μ) (Kernel.deterministic f hf ∘ₘ ν) :=
        totalVariationDist_congr (Measure.deterministic_comp_eq_map hf).symm
          (Measure.deterministic_comp_eq_map hf).symm
    _ ≤ totalVariationDist μ ν := totalVariationDist_comp_le_self _ μ ν

/-- **Total variation is invariant under a measurable equivalence.** For probability measures `μ`
and `ν` on a measurable space `X` and a measurable equivalence `e : X ≃ᵐ Y`,

`TV(e₊μ, e₊ν) = TV(μ, ν)`.

Source: derived here, from `totalVariationDist_map_le` applied to `e` and to its inverse. -/
theorem totalVariationDist_map_measurableEquiv (e : X ≃ᵐ Y) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    totalVariationDist (μ.map e) (ν.map e) = totalVariationDist μ ν := by
  refine le_antisymm (totalVariationDist_map_le e.measurable μ ν) ?_
  calc totalVariationDist μ ν
      = totalVariationDist ((μ.map e).map e.symm) ((ν.map e).map e.symm) :=
        totalVariationDist_congr e.map_symm_map.symm e.map_symm_map.symm
    _ ≤ totalVariationDist (μ.map e) (ν.map e) :=
        totalVariationDist_map_le e.symm.measurable _ _

-- A common independent factor on the right does not increase the distance.
private theorem totalVariationDist_prod_right_le (μ ν : Measure X) (ρ : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    totalVariationDist (μ.prod ρ) (ν.prod ρ) ≤ totalVariationDist μ ν := by
  have h : ∀ m : Measure X, [IsProbabilityMeasure m] →
      m.prod ρ = (Kernel.id ×ₖ Kernel.const X ρ) ∘ₘ m := fun m _ => by
    rw [← Measure.compProd_const, Measure.compProd_eq_comp_prod]
  calc totalVariationDist (μ.prod ρ) (ν.prod ρ)
      = totalVariationDist ((Kernel.id ×ₖ Kernel.const X ρ) ∘ₘ μ)
          ((Kernel.id ×ₖ Kernel.const X ρ) ∘ₘ ν) := totalVariationDist_congr (h μ) (h ν)
    _ ≤ totalVariationDist μ ν := totalVariationDist_comp_le_self _ μ ν

-- A common independent factor on the left does not increase the distance.
private theorem totalVariationDist_prod_left_le (ρ : Measure X) (μ ν : Measure Y)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    totalVariationDist (ρ.prod μ) (ρ.prod ν) ≤ totalVariationDist μ ν := by
  calc totalVariationDist (ρ.prod μ) (ρ.prod ν)
      = totalVariationDist ((μ.prod ρ).map Prod.swap) ((ν.prod ρ).map Prod.swap) :=
        totalVariationDist_congr Measure.prod_swap.symm Measure.prod_swap.symm
    _ ≤ totalVariationDist (μ.prod ρ) (ν.prod ρ) := totalVariationDist_map_le measurable_swap _ _
    _ ≤ totalVariationDist μ ν := totalVariationDist_prod_right_le μ ν ρ

/-- **Total variation of a product of two measures.** For probability measures `μ₁`, `ν₁` on a
measurable space `X` and `μ₂`, `ν₂` on a measurable space `Y`,

`TV(μ₁ ⊗ μ₂, ν₁ ⊗ ν₂) ≤ TV(μ₁, ν₁) + TV(μ₂, ν₂)`,

where `μ₁ ⊗ μ₂ = μ₁.prod μ₂` is the product measure on `X × Y`.

Source: A. Sahai and S. Vadhan, *A complete problem for statistical zero knowledge*, J. ACM 50
(2003) 196–249 (Section 2.3, Fact 2.3: `‖(X₁, X₂) − (Y₁, Y₂)‖ ≤ ‖X₁ − Y₁‖ + ‖X₂ − Y₂‖` for pairs
of independent random variables, stated there for distributions on discrete sets); derived here:
the form for probability measures on measurable spaces, by the triangle inequality through
`ν₁ ⊗ μ₂` and the data-processing inequality for each factor. -/
theorem totalVariationDist_prod_le (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₂] :
    totalVariationDist (μ₁.prod μ₂) (ν₁.prod ν₂) ≤
      totalVariationDist μ₁ ν₁ + totalVariationDist μ₂ ν₂ :=
  (totalVariationDist_triangle (ν := ν₁.prod μ₂)).trans
    (add_le_add (totalVariationDist_prod_right_le μ₁ ν₁ μ₂)
      (totalVariationDist_prod_left_le ν₁ μ₂ ν₂))

-- The bound for products indexed by `Fin n`, by induction on `n`.
private theorem totalVariationDist_pi_fin_le {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    totalVariationDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, totalVariationDist (μ i) (ν i) := by
  induction n with
  | zero =>
    rw [totalVariationDist_congr (Measure.pi_of_empty μ) (Measure.pi_of_empty ν),
      totalVariationDist_self]
    simp
  | succ n ih =>
    have hμ := (measurePreserving_piFinSuccAbove μ 0).map_eq
    have hν := (measurePreserving_piFinSuccAbove ν 0).map_eq
    calc totalVariationDist (Measure.pi μ) (Measure.pi ν)
        = totalVariationDist ((Measure.pi μ).map (MeasurableEquiv.piFinSuccAbove α 0))
            ((Measure.pi ν).map (MeasurableEquiv.piFinSuccAbove α 0)) :=
          (totalVariationDist_map_measurableEquiv _ _ _).symm
      _ = totalVariationDist ((μ 0).prod (Measure.pi fun j => μ (Fin.succAbove 0 j)))
            ((ν 0).prod (Measure.pi fun j => ν (Fin.succAbove 0 j))) :=
          totalVariationDist_congr hμ hν
      _ ≤ totalVariationDist (μ 0) (ν 0) +
            totalVariationDist (Measure.pi fun j => μ (Fin.succAbove 0 j))
              (Measure.pi fun j => ν (Fin.succAbove 0 j)) :=
          totalVariationDist_prod_le _ _ _ _
      _ ≤ totalVariationDist (μ 0) (ν 0) +
            ∑ j, totalVariationDist (μ (Fin.succAbove 0 j)) (ν (Fin.succAbove 0 j)) := by
          gcongr
          exact ih (fun j => μ (Fin.succAbove 0 j)) (fun j => ν (Fin.succAbove 0 j))
      _ = ∑ i, totalVariationDist (μ i) (ν i) := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.succAbove_zero]

/-- **Total variation of a finite product of measures.** For a finite index type `ι`, measurable
spaces `α i` and probability measures `μ i`, `ν i` on `α i`,

`TV(⨂ᵢ μ i, ⨂ᵢ ν i) ≤ ∑ᵢ TV(μ i, ν i)`,

where `⨂ᵢ μ i = Measure.pi μ` is the product measure on `∀ i, α i`.

Source: A. Sahai and S. Vadhan, *A complete problem for statistical zero knowledge*, J. ACM 50
(2003) 196–249 (proof of Lemma 3.4: the bound `‖⊗ᵏX − ⊗ᵏY‖ ≤ k‖X − Y‖` "follows immediately from
Fact 2.3", stated there for distributions on discrete sets); derived here: the form for finite
families of probability measures on measurable spaces, by induction from
`totalVariationDist_prod_le`. -/
theorem totalVariationDist_pi_le {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    totalVariationDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, totalVariationDist (μ i) (ν i) := by
  set f : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hμ := (measurePreserving_piCongrLeft (μ := μ) f).map_eq
  have hν := (measurePreserving_piCongrLeft (μ := ν) f).map_eq
  calc totalVariationDist (Measure.pi μ) (Measure.pi ν)
      = totalVariationDist ((Measure.pi fun j => μ (f j)).map (MeasurableEquiv.piCongrLeft α f))
          ((Measure.pi fun j => ν (f j)).map (MeasurableEquiv.piCongrLeft α f)) :=
        totalVariationDist_congr hμ.symm hν.symm
    _ = totalVariationDist (Measure.pi fun j => μ (f j)) (Measure.pi fun j => ν (f j)) :=
        totalVariationDist_map_measurableEquiv _ _ _
    _ ≤ ∑ j, totalVariationDist (μ (f j)) (ν (f j)) := totalVariationDist_pi_fin_le _ _
    _ = ∑ i, totalVariationDist (μ i) (ν i) :=
        Equiv.sum_comp f (fun i => totalVariationDist (μ i) (ν i))

end MathlibExt.InformationTheory.TotalVariationProduct
