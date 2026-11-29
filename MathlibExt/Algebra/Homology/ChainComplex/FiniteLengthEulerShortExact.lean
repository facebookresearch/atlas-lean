/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.FiniteLengthEuler
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public meta import Lean.Elab.Tactic.NormCast

/-!
# Finite-length Euler additivity for short-exact complexes

For a short-exact sequence of natural-index module complexes, a common finite support cutoff
and finite-length terms in its two endpoints give the same properties in the middle.
The alternating homology length of the middle is the sum of the two endpoint invariants.
The ring need not be commutative, and its universe is independent of the module carriers.
-/

public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace ChainComplex

/-- A short-exact sequence of bounded module complexes with finite-length endpoint terms
has additive homological Euler characteristic. The middle support and finite lengths are
derived from exactness, rather than supplied as additional assumptions. The cutoff c may
be zero, and no field, projectivity or flatness condition is imposed. -/
theorem finiteLengthEuler_shortExact {R : Type u} [Ring R]
    (S : ShortComplex (ChainComplex (ModuleCat.{v} R) ℕ)) (hS : S.ShortExact) (c : ℕ)
    (hbound₁ : ∀ i : ℕ, c ≤ i → IsZero (S.X₁.X i))
    (hbound₃ : ∀ i : ℕ, c ≤ i → IsZero (S.X₃.X i))
    (hterms₁ : ∀ i : ℕ, i < c → IsFiniteLength R (S.X₁.X i))
    (hterms₃ : ∀ i : ℕ, i < c → IsFiniteLength R (S.X₃.X i)) :
    (∑ i ∈ Finset.range c, (-1 : ℤ) ^ i * (Module.length R (S.X₂.homology i)).toNat) =
      (∑ i ∈ Finset.range c, (-1 : ℤ) ^ i * (Module.length R (S.X₁.homology i)).toNat) +
      (∑ i ∈ Finset.range c, (-1 : ℤ) ^ i * (Module.length R (S.X₃.homology i)).toNat) := by
  let C := ModuleCat.{v} R
  let row (i : ℕ) := S.map (HomologicalComplex.eval C (ComplexShape.down ℕ) i)
  have hrow (i : ℕ) : (row i).ShortExact :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS i
  have hlength (i : ℕ) : Module.length R (S.X₂.X i) =
      Module.length R (S.X₁.X i) + Module.length R (S.X₃.X i) :=
    Module.length_eq_add_of_exact (row i).f.hom (row i).g.hom
      ((ModuleCat.mono_iff_injective (row i).f).mp (hrow i).mono_f)
      ((ModuleCat.epi_iff_surjective (row i).g).mp (hrow i).epi_g)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (row i)).mp (hrow i).exact)
  have hbound₂ (i : ℕ) (hi : c ≤ i) : IsZero (S.X₂.X i) :=
    (hrow i).exact.isZero_X₂ ((hbound₁ i hi).eq_of_src _ _)
      ((hbound₃ i hi).eq_of_tgt _ _)
  have hterms₂ (i : ℕ) (hi : i < c) : IsFiniteLength R (S.X₂.X i) := by
    apply Module.length_ne_top_iff.mp
    rw [hlength i]
    intro ht
    rcases (ENat.add_eq_top (a := Module.length R (S.X₁.X i))
      (b := Module.length R (S.X₃.X i))).mp ht with ht | ht
    · exact (Module.length_ne_top_iff.mpr (hterms₁ i hi)) ht
    · exact (Module.length_ne_top_iff.mpr (hterms₃ i hi)) ht
  have hterm (i : ℕ) (hi : i < c) :
      ((Module.length R (S.X₂.X i)).toNat : ℤ) =
        (Module.length R (S.X₁.X i)).toNat + (Module.length R (S.X₃.X i)).toNat := by
    have hnat := (congrArg ENat.toNat (hlength i)).trans
      (ENat.toNat_add (Module.length_ne_top_iff.mpr (hterms₁ i hi))
        (Module.length_ne_top_iff.mpr (hterms₃ i hi)))
    exact_mod_cast hnat
  have h₁ := finiteLengthEuler_eq_homology S.X₁ c hbound₁ hterms₁
  have h₂ := finiteLengthEuler_eq_homology S.X₂ c hbound₂ hterms₂
  have h₃ := finiteLengthEuler_eq_homology S.X₃ c hbound₃ hterms₃
  calc
    _ = ∑ i ∈ Finset.range c, (-1 : ℤ) ^ i * (Module.length R (S.X₂.X i)).toNat := h₂.symm
    _ = (∑ i ∈ Finset.range c, (-1 : ℤ) ^ i * (Module.length R (S.X₁.X i)).toNat) +
        (∑ i ∈ Finset.range c, (-1 : ℤ) ^ i * (Module.length R (S.X₃.X i)).toNat) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hterm i (Finset.mem_range.mp hi), mul_add]
    _ = _ := congrArg₂ (fun a b : ℤ => a + b) h₁ h₃

end ChainComplex
