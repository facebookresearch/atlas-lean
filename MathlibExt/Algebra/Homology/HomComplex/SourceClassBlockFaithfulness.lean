/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.SourceClassSplitEquivalence

/-!
# Faithfulness of original source class comparisons is controlled by their kernel block

For a supplied homotopy source-retract comparison, the original larger class
map is injective exactly when its smaller and native kernel maps are injective.
The same equivalence holds for surjectivity. These are actual original
Hom-complex class maps over the restricted opposite coefficient ring.

If the actual smaller homotopy source arrow is epic, equality reflection on
the whole larger class group is therefore exactly injectivity of the kernel block.
No fixed-source faithfulness or expected class decomposition is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.WeightedKernel

namespace CochainComplex.HomComplex

universe uC vC uA uB

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  (K P K' P' L : CochainComplex C ℤ) (n : ℤ)
  {u : (HomotopyCategory.quotient C (.up ℤ)).obj K ⟶
    (HomotopyCategory.quotient C (.up ℤ)).obj K'}
  {v : (HomotopyCategory.quotient C (.up ℤ)).obj P ⟶
    (HomotopyCategory.quotient C (.up ℤ)).obj P'}
  (h : RetractArrow u v)
  {A : Type uA} [Ring A] {B : Type uB} [Ring B]
  (ρ : A →+* Subring.centralizer ({retractEndProjector h.left} :
    Set (End ((HomotopyCategory.quotient C (.up ℤ)).obj P))))
  (σ : B →+* Subring.centralizer ({retractEndProjector h.right} :
    Set (End ((HomotopyCategory.quotient C (.up ℤ)).obj P'))))
  (χ : A →+* B)
  (hv : ∀ a : A, (ρ a).val.asHom ≫ v = v ≫ (σ (χ a)).val.asHom)

/-- **The original larger class map is injective exactly when both actual blocks are.**
The smaller class comparison and the native restriction-kernel comparison
control injectivity on the original larger class group in degree \(n\).

Source: derived here.
-/
theorem largerClassComparison_injective_iff_blocks :
    letI := smallerClassCoefficients K P L n h.left ρ
    letI := largerClassCoefficients K P L n h.left ρ
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    Function.Injective (largerClassComparison K P K' P' L n h ρ σ χ hv) ↔
      Function.Injective (smallerClassComparison K P K' P' L n h ρ σ χ hv) ∧
        Function.Injective (classKernelComparison K P L n K' P' h ρ σ χ hv) := by
  letI := smallerClassCoefficients K P L n h.left ρ
  letI := largerClassCoefficients K P L n h.left ρ
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  constructor
  · intro hi
    constructor
    · intro x y he
      have hex := congrArg (fun t => t x)
        (extendClassCoefficients_comparison K P K' P' L n h ρ σ χ hv)
      have hey := congrArg (fun t => t y)
        (extendClassCoefficients_comparison K P K' P' L n h ρ σ χ hv)
      have he' := hex.symm.trans
        ((congrArg (extendClassCoefficients K P L n h.left ρ) he).trans hey)
      have he'' := congrArg (restrictClassCoefficients K' P' L n h.right (σ.comp χ)) (hi he')
      rw [restrictClassCoefficients_extend, restrictClassCoefficients_extend] at he''
      exact he''
    · intro x y he
      apply Subtype.ext
      exact hi (congrArg Subtype.val he)
  · rintro ⟨hs, hk⟩ x y he
    apply (sourceClassSplitEquiv K' P' L n h.right (σ.comp χ)).injective
    rw [sourceClassSplitEquiv_apply, sourceClassSplitEquiv_apply]
    apply Prod.ext
    · have hr := congrArg (restrictClassCoefficients K P L n h.left ρ) he
      have hrx := congrArg (fun t => t x)
        (restrictClassCoefficients_comparison K P K' P' L n h ρ σ χ hv)
      have hry := congrArg (fun t => t y)
        (restrictClassCoefficients_comparison K P K' P' L n h ρ σ χ hv)
      exact hs (hrx.symm.trans (hr.trans hry))
    · have hp := congrArg (classKernelPart K P L n h.left ρ) he
      rw [classKernelComparison_part, classKernelComparison_part] at hp
      exact hk hp

/-- **The original larger class map is surjective exactly when both blocks are.**
Surjectivity on original degree-\(n\) classes is equivalent to surjectivity
of the smaller comparison and the actual native kernel comparison.

Source: derived here.
-/
theorem largerClassComparison_surjective_iff_blocks :
    letI := smallerClassCoefficients K P L n h.left ρ
    letI := largerClassCoefficients K P L n h.left ρ
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    Function.Surjective (largerClassComparison K P K' P' L n h ρ σ χ hv) ↔
      Function.Surjective (smallerClassComparison K P K' P' L n h ρ σ χ hv) ∧
        Function.Surjective (classKernelComparison K P L n K' P' h ρ σ χ hv) := by
  letI := smallerClassCoefficients K P L n h.left ρ
  letI := largerClassCoefficients K P L n h.left ρ
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  constructor
  · intro hs
    constructor
    · intro x
      obtain ⟨y, hy⟩ := hs (extendClassCoefficients K P L n h.left ρ x)
      refine ⟨restrictClassCoefficients K' P' L n h.right (σ.comp χ) y, ?_⟩
      have hn := congrArg (fun t => t y)
        (restrictClassCoefficients_comparison K P K' P' L n h ρ σ χ hv)
      have hr := congrArg (restrictClassCoefficients K P L n h.left ρ) hy
      rw [restrictClassCoefficients_extend] at hr
      exact hn.symm.trans hr
    · intro x
      obtain ⟨y, hy⟩ := hs x.val
      refine ⟨classKernelPart K' P' L n h.right (σ.comp χ) y, ?_⟩
      rw [← classKernelComparison_part, hy, classKernelPart_kernel]
  · rintro ⟨hs, hk⟩ y
    obtain ⟨x, hx⟩ := hs (restrictClassCoefficients K P L n h.left ρ y)
    obtain ⟨k, hks⟩ := hk (classKernelPart K P L n h.left ρ y)
    refine ⟨extendClassCoefficients K' P' L n h.right (σ.comp χ) x + k.val, ?_⟩
    rw [map_add]
    have he := congrArg (fun t => t x)
      (extendClassCoefficients_comparison K P K' P' L n h ρ σ χ hv)
    rw [← he, hx]
    have hkv := congrArg Subtype.val hks
    change largerClassComparison K P K' P' L n h ρ σ χ hv k.val =
      (classKernelPart K P L n h.left ρ y).val at hkv
    rw [hkv]
    exact (classKernelPart_decomposition K P L n h.left ρ y).symm

/-- **For epic smaller sources, whole original class faithfulness is exactly the kernel block.**
The actual smaller homotopy source epimorphism already gives an injective
smaller class comparison. Its kernel component is the remaining equality obstruction.

Source: derived here.
-/
theorem largerClassComparison_injective_iff_kernel [Epi u] :
    letI := smallerClassCoefficients K P L n h.left ρ
    letI := largerClassCoefficients K P L n h.left ρ
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    Function.Injective (largerClassComparison K P K' P' L n h ρ σ χ hv) ↔
      Function.Injective (classKernelComparison K P L n K' P' h ρ σ χ hv) := by
  letI := smallerClassCoefficients K P L n h.left ρ
  letI := largerClassCoefficients K P L n h.left ρ
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  rw [largerClassComparison_injective_iff_blocks]
  exact ⟨fun h => h.2,
    fun hk => ⟨smallerClassComparison_injective K P K' P' L n h ρ σ χ hv, hk⟩⟩

end CochainComplex.HomComplex
