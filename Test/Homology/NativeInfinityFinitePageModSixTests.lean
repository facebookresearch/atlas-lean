/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityFinitePageComparison
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityFinitePageZero
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityModSixTests

/-! # Finite-page comparison and vanishing on the original ZMod-six sequence

Multiplication by five is an actual involution of the original coefficient
module and gives full native page isomorphisms. The finite-page criterion
therefore gives its original nonzero infinity automorphism. Multiplication by
two supplies a negative control: its actual nonmonic infinity map rules out
every full finite-page isomorphism or quasi-isomorphism. The off-support
original finite-page object supplies the vanishing control.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.SpectralSequence.NativeInfinityFinitePageModSix

open CategoryTheory.SpectralSequence.NativeInfinityModSix

/-- The actual coefficient automorphism is multiplication by the unit five modulo six. -/
def scalarFive : coefficient ⟶ coefficient := (5 : ℤ) • 𝟙 _

/-- Five is its own inverse on every original coefficient element. -/
theorem scalarFive_comp_self : scalarFive ≫ scalarFive = 𝟙 coefficient := by
  ext x
  change scalarFive.hom (scalarFive.hom x) = x
  exact (by decide : ∀ x : ZMod 6, scalarFive.hom (scalarFive.hom x) = x) x

/-- The coefficient isomorphism has the same actual scalar morphism in both directions. -/
def scalarFiveIso : coefficient ≅ coefficient where
  hom := scalarFive
  inv := scalarFive
  hom_inv_id := scalarFive_comp_self
  inv_hom_id := scalarFive_comp_self

/-- The original native spectral-sequence morphism has scalar-five components on every page. -/
def originalFiveMap : originalSequence ⟶ originalSequence where
  hom _ _ := (5 : ℤ) • 𝟙 originalComplex
  comm _ _ i _ _ := by
    have h : homologyMap ((5 : ℤ) • 𝟙 originalComplex) i =
        (5 : ℤ) • 𝟙 (originalComplex.homology i) := by
      change (homologyFunctor C (.up ℕ) i).map ((5 : ℤ) • 𝟙 originalComplex) = _
      rw [Functor.map_zsmul, Functor.map_id]
    rw [h]
    change ((5 : ℤ) • 𝟙 (originalComplex.homology i)) ≫ (originalHomologyReadout i).hom =
      (originalHomologyReadout i).hom ≫ ((5 : ℤ) • 𝟙 (originalComplex.X i))
    simp only [zsmul_comp, comp_zsmul, Category.id_comp, Category.comp_id]

/-- Every full actual finite-page complex map is an isomorphism:
the supported component is the coefficient involution, and the others are zero objects. -/
theorem originalFiveMap_page_isIso (N : ℕ) :
    IsIso (originalFiveMap.hom ((0 : ℤ) + (N : ℤ)) (by omega)) := by
  letI : IsIso scalarFive := by
    change IsIso scalarFiveIso.hom
    infer_instance
  letI : ∀ i : ℕ, IsIso ((originalFiveMap.hom ((0 : ℤ) + (N : ℤ)) (by omega)).f i) :=
    fun i => by
      by_cases hi : i = 0
      · subst i
        change IsIso scalarFive
        infer_instance
      · have hz : IsZero (originalComplex.X i) :=
          isZero_single_obj_X (.up ℕ) 0 coefficient i hi
        have he : (originalFiveMap.hom ((0 : ℤ) + (N : ℤ)) (by omega)).f i =
            𝟙 (originalComplex.X i) := hz.eq_of_src _ _
        rw [he]
        infer_instance
  exact HomologicalComplex.isIso_of_components _

/-- The finite-page comparison criterion gives the actual original infinity automorphism. -/
theorem originalFiveMap_infinity_isIso (N : ℕ) :
    IsIso (nativeInfinityMap originalFiveMap 0) :=
  nativeInfinityMap_isIso_of_finitePageIso originalFiveMap 0 N (originalFiveMap_page_isIso N)

/-- The full original native morphism is also an involution. -/
theorem originalFiveMap_comp_self : originalFiveMap ≫ originalFiveMap = 𝟙 originalSequence := by
  apply hom_ext
  intro r hr
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = 0
  · subst i
    change scalarFive ≫ scalarFive = 𝟙 coefficient
    exact scalarFive_comp_self
  · have hz : IsZero (originalComplex.X i) :=
      isZero_single_obj_X (.up ℕ) 0 coefficient i hi
    exact hz.eq_of_src _ _

/-- The actual original infinity morphism retains that involutive behavior. -/
theorem originalFiveMap_infinity_comp_self :
    nativeInfinityMap originalFiveMap 0 ≫ nativeInfinityMap originalFiveMap 0 = 𝟙 _ := by
  rw [← nativeInfinityMap_comp, originalFiveMap_comp_self, nativeInfinityMap_id]

/-- The actual infinity automorphism is read as the original nonidentity scalar five. -/
theorem originalFiveMap_readout :
    nativeInfinityMap originalFiveMap 0 ≫ infinityReadout.hom =
      infinityReadout.hom ≫ scalarFive := by
  let e := nativeInfinityIsoOfZeroDifferentials originalSequence 0
    (fun _ _ => rfl) (fun _ _ => rfl)
  let s := HomologicalComplex.singleObjXSelf (.up ℕ) 0 coefficient
  have h := nativeInfinityIsoOfZeroDifferentials_naturality originalSequence 0
    (fun _ _ => rfl) (fun _ _ => rfl) originalFiveMap (fun _ _ => rfl) (fun _ _ => rfl)
  change nativeInfinityMap originalFiveMap 0 ≫ (e.hom ≫ s.hom) =
    (e.hom ≫ s.hom) ≫ scalarFive
  rw [← Category.assoc, h, Category.assoc]
  change e.hom ≫ (((5 : ℤ) • 𝟙 (originalComplex.X 0)) ≫ s.hom) =
    (e.hom ≫ s.hom) ≫ ((5 : ℤ) • 𝟙 coefficient)
  simp only [Category.assoc, zsmul_comp, comp_zsmul, Category.id_comp, Category.comp_id]

/-- The original coefficient conjugate is exactly five. -/
theorem originalFiveMap_conjugate :
    infinityReadout.inv ≫ nativeInfinityMap originalFiveMap 0 ≫ infinityReadout.hom =
      scalarFive := by
  rw [originalFiveMap_readout, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- Multiplication by five is an actual nonzero coefficient morphism. -/
theorem scalarFive_ne_zero : scalarFive ≠ 0 := by
  intro h
  have hv := congrArg (fun f : coefficient ⟶ coefficient => f.hom (1 : ZMod 6)) h
  change (5 : ZMod 6) = 0 at hv
  exact (by decide : (5 : ZMod 6) ≠ 0) hv

/-- Its original native infinity automorphism is nonzero too. -/
theorem originalFiveMap_infinity_ne_zero : nativeInfinityMap originalFiveMap 0 ≠ 0 := by
  intro h
  have hc := originalFiveMap_conjugate
  simp only [h, comp_zero, zero_comp] at hc
  exact scalarFive_ne_zero hc.symm

/-- The actual coefficient automorphism is not the identity. -/
theorem scalarFive_ne_id : scalarFive ≠ 𝟙 coefficient := by
  intro h
  have hv := congrArg (fun f : coefficient ⟶ coefficient => f.hom (1 : ZMod 6)) h
  change (5 : ZMod 6) = 1 at hv
  exact (by decide : (5 : ZMod 6) ≠ 1) hv

/-- The earned infinity automorphism is nonidentity, not just an identity control. -/
theorem originalFiveMap_infinity_ne_id :
    nativeInfinityMap originalFiveMap 0 ≠ 𝟙 (nativeInfinityPage originalSequence 0) := by
  intro h
  have hc := originalFiveMap_conjugate
  simp only [h, Category.id_comp, Iso.inv_hom_id] at hc
  exact scalarFive_ne_id hc.symm

/-- The original scalar-two map cannot satisfy any full finite-page isomorphism criterion. -/
theorem originalTwoMap_no_finitePageIso (N : ℕ) :
    ¬ IsIso (originalTwoMap.hom ((0 : ℤ) + (N : ℤ)) (by omega)) := by
  intro h
  exact infinityTwoMap_not_isIso
    (nativeInfinityMap_isIso_of_finitePageIso originalTwoMap 0 N h)

/-- The same actual nonmonic infinity map rules out every full finite-page quasi-isomorphism. -/
theorem originalTwoMap_no_finitePageQuasiIso (N : ℕ) :
    ¬ QuasiIso (originalTwoMap.hom ((0 : ℤ) + (N : ℤ)) (by omega)) := by
  intro h
  exact infinityTwoMap_not_isIso
    (nativeInfinityMap_isIso_of_finitePageQuasiIso originalTwoMap 0 N h)

/-- The native single-complex off-support object is zero on every actual finite page. -/
theorem originalSequence_finitePage_one_isZero (N : ℕ) :
    IsZero ((originalSequence.page ((0 : ℤ) + (N : ℤ)) (by omega)).X 1) :=
  isZero_single_obj_X (.up ℕ) 0 coefficient 1 (by decide)

/-- The finite-page vanishing criterion gives the original zero infinity quotient at degree one. -/
theorem originalSequence_infinity_one_isZero (N : ℕ) :
    IsZero (nativeInfinityPage originalSequence 1) :=
  nativeInfinityPage_isZero_of_finitePageX originalSequence 1 N
    (originalSequence_finitePage_one_isZero N)

/-- Different genuine finite witnesses give the same original infinity comparison. -/
theorem originalFiveMap_comparison_zero_eq_three :
    nativeInfinityFinitePageComparisonIso originalFiveMap 0 0 (originalFiveMap_page_isIso 0) =
      nativeInfinityFinitePageComparisonIso originalFiveMap 0 3 (originalFiveMap_page_isIso 3) :=
  nativeInfinityFinitePageComparisonIso_independent originalFiveMap 0 0 3
    (originalFiveMap_page_isIso 0) (originalFiveMap_page_isIso 3)

example : IsIso (nativeInfinityMap originalFiveMap 0) :=
  originalFiveMap_infinity_isIso 3

example : nativeInfinityMap originalFiveMap 0 ≠ 0 ∧
    nativeInfinityMap originalFiveMap 0 ≠ 𝟙 (nativeInfinityPage originalSequence 0) :=
  ⟨originalFiveMap_infinity_ne_zero, originalFiveMap_infinity_ne_id⟩

example : ¬ QuasiIso (originalTwoMap.hom ((0 : ℤ) + (4 : ℕ)) (by omega)) :=
  originalTwoMap_no_finitePageQuasiIso 4

example : IsZero (nativeInfinityPage originalSequence 1) :=
  originalSequence_infinity_one_isZero 5

end CategoryTheory.SpectralSequence.NativeInfinityFinitePageModSix

