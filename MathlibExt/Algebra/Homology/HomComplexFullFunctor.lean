/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplexCocycleFunctor

/-!
# Full functor readers of native Hom cochains

Fullness supplies native cochain preimages component by component. With
faithfulness, these preimages reflect boundaries and lift cocycles. The
reflection statements use the original Hom differential in each degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v u' v'

open CategoryTheory

namespace CochainComplex.HomComplex

variable {V : Type u} [Category.{v} V] [Preadditive V]
  {W : Type u'} [Category.{v'} W] [Preadditive W]
  {C A : CochainComplex V ℤ} {n : ℤ}
  (Φ : V ⥤ W) [Φ.Additive]

namespace Cochain

/-- A full functor has preimages of all native homogeneous cochains. -/
theorem mapFunctor_surjective [Φ.Full] :
    Function.Surjective (fun f : Cochain C A n => f.map Φ) := by
  intro f
  refine ⟨Cochain.mk (fun p q hpq => Φ.preimage (f.v p q hpq)), ?_⟩
  apply Cochain.ext
  intro p q hpq
  simp only [Cochain.map_v, Cochain.mk_v, Functor.map_preimage]

/-- A full and faithful functor is bijective on native homogeneous cochains. -/
theorem mapFunctor_bijective [Φ.Full] [Φ.Faithful] :
    Function.Bijective (fun f : Cochain C A n => f.map Φ) :=
  ⟨mapFunctor_injective Φ, mapFunctor_surjective Φ⟩

/-- Fullness and faithfulness reflect actual primitives for the Hom differential. -/
theorem mapFunctor_boundary_iff [Φ.Full] [Φ.Faithful] (f : Cochain C A n)
    (m : ℤ) :
    (∃ g : Cochain ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) m,
        HomComplex.δ m n g = f.map Φ) ↔
      ∃ g : Cochain C A m, HomComplex.δ m n g = f := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨g', rfl⟩ := mapFunctor_surjective Φ g
    refine ⟨g', mapFunctor_injective Φ ?_⟩
    rw [← HomComplex.δ_map, hg]
  · rintro ⟨g, rfl⟩
    exact ⟨g.map Φ, HomComplex.δ_map m n g Φ⟩

/-- Two original cochains differ by a boundary exactly when their mapped cochains do. -/
theorem mapFunctor_sameClass_iff [Φ.Full] [Φ.Faithful]
    (f g : Cochain C A n) (m : ℤ) :
    (∃ h : Cochain ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) m,
        HomComplex.δ m n h = f.map Φ - g.map Φ) ↔
      ∃ h : Cochain C A m, HomComplex.δ m n h = f - g := by
  simpa only [Cochain.map_sub] using mapFunctor_boundary_iff Φ (f - g) m

end Cochain

namespace Cocycle

/-- Fullness and faithfulness lift mapped cocycles as cocycles on the original complexes. -/
theorem mapFunctor_surjective [Φ.Full] [Φ.Faithful] :
    Function.Surjective (mapFunctor Φ : Cocycle C A n → _) := by
  intro z
  obtain ⟨f, hf⟩ := Cochain.mapFunctor_surjective Φ (z : Cochain _ _ n)
  have hclosed : HomComplex.δ n (n + 1) f = 0 := by
    apply Cochain.mapFunctor_injective Φ
    rw [← HomComplex.δ_map, hf, Cocycle.δ_eq_zero, Cochain.map_zero]
  refine ⟨Cocycle.mk f (n + 1) rfl hclosed, ?_⟩
  apply Cocycle.ext
  exact hf

/-- The actual native cocycle map is bijective for a full and faithful functor. -/
theorem mapFunctor_bijective [Φ.Full] [Φ.Faithful] :
    Function.Bijective (mapFunctor Φ : Cocycle C A n → _) :=
  ⟨mapFunctor_injective Φ, mapFunctor_surjective Φ⟩

end Cocycle

end CochainComplex.HomComplex
