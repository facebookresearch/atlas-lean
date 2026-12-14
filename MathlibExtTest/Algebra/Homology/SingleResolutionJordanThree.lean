/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.SemisimpleInjective
public import MathlibExt.Algebra.Homology.CartanEilenberg.SingleInjectiveInt
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntKernelStoredUnit
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.FinCases

/-!
# An unbounded three-dimensional square-zero vector complex over 𝔽₃

Every original integer degree has the vector space 𝔽₃³. The differential
has Jordan blocks of sizes two and one: `(x, y, z) ↦ (y, 0, 0)`. Native
semisimple-ring injectivity constructs its canonical single-resolution CE
model. The actual one-column total and existing given-Q native E₂/unit/full
interval readers are then used on that constructed model.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace MathlibExtTest.SingleResolutionJordanThree

instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev K := ZMod 3
abbrev V := Fin 3 → K
abbrev vectorObject := ModuleCat.of K V

theorem vector_dimension : Module.finrank K V = 3 := by
  simpa using (Module.finrank_pi (R := K) (ι := Fin 3))

/-- The actual rank-one square-zero operator with a retained third coordinate. -/
def jordanMap : V →ₗ[K] V :=
  LinearMap.pi (fun i : Fin 3 => if i = 0 then LinearMap.proj 1 else 0)

theorem jordanMap_sq : jordanMap.comp jordanMap = 0 := by
  ext v i
  fin_cases i <;> simp [jordanMap]

theorem jordanMap_ne_zero : jordanMap ≠ 0 := by
  intro h
  have h' := congrArg (fun f : V →ₗ[K] V => f (Pi.single 1 (1 : K)) 0) h
  simp [jordanMap] at h'

/-- The same nonzero differential is retained in every original integer degree. -/
def complex : CochainComplex (ModuleCat K) ℤ :=
  CochainComplex.of (fun _ => vectorObject) (fun _ => ModuleCat.ofHom jordanMap) (by
    intro i
    change ModuleCat.ofHom (jordanMap.comp jordanMap) = 0
    rw [jordanMap_sq])

theorem complex_d (q : ℤ) : complex.d q (q + 1) = ModuleCat.ofHom jordanMap := by
  change CochainComplex.of.d (fun _ : ℤ => vectorObject)
    (fun _ => ModuleCat.ofHom jordanMap) q (q + 1) = _
  exact CochainComplex.of_d _ _ q

theorem complex_degree_not_isZero (q : ℤ) : ¬ IsZero (complex.X q) := by
  intro h
  letI : Subsingleton V := ModuleCat.subsingleton_of_isZero h
  have h' : (Pi.single 2 (1 : K) : V) = 0 := Subsingleton.elim _ _
  have h'' := congrArg (fun v : V => v 2) h'
  simp at h''

theorem complex_no_lower_bound :
    ¬ ∃ N : ℤ, ∀ q : ℤ, q < N → IsZero (complex.X q) := by
  rintro ⟨N, hN⟩
  exact complex_degree_not_isZero (N - 1) (hN (N - 1) (by omega))

theorem complex_no_upper_bound :
    ¬ ∃ N : ℤ, ∀ q : ℤ, N ≤ q → IsZero (complex.X q) := by
  rintro ⟨N, hN⟩
  exact complex_degree_not_isZero N (hN N le_rfl)

/-- The third coordinate is an actual cycle surviving the rank-one differential. -/
def cycleVector : ModuleCat.of K K ⟶ vectorObject :=
  ModuleCat.ofHom (LinearMap.pi (fun i : Fin 3 => if i = 2 then LinearMap.id else 0))

/-- Projection to the third coordinate annihilates every actual boundary. -/
def thirdCoordinate : vectorObject ⟶ ModuleCat.of K K :=
  ModuleCat.ofHom (LinearMap.proj 2)

theorem cycleVector_jordan : cycleVector ≫ ModuleCat.ofHom jordanMap = 0 := by
  ext x i
  fin_cases i <;> simp [cycleVector, jordanMap]

theorem jordan_thirdCoordinate : ModuleCat.ofHom jordanMap ≫ thirdCoordinate = 0 := by
  ext x
  simp [thirdCoordinate, jordanMap]

theorem cycleVector_thirdCoordinate : cycleVector ≫ thirdCoordinate = 𝟙 _ := by
  ext x
  simp [cycleVector, thirdCoordinate]

/-- The same surviving cycle proves nonzero native homology in every original integer degree. -/
theorem complex_homology_not_isZero (q : ℤ) : ¬ IsZero (complex.homology q) := by
  intro hz
  let a := complex.liftCycles' (i := q) cycleVector (q + 1) (by rfl) (by
    rw [complex_d]
    exact cycleVector_jordan)
  let b := complex.descOpcycles' (i := q) thirdCoordinate (q - 1)
    (by change q - 1 + 1 = q; omega) (by
      have hd : complex.d (q - 1) q = ModuleCat.ofHom jordanMap := by
        simpa only [show q - 1 + 1 = q by omega] using complex_d (q - 1)
      rw [hd]
      exact jordan_thirdCoordinate)
  have h : cycleVector ≫ thirdCoordinate = 0 := by
    calc
      _ = a ≫ complex.iCycles q ≫ complex.pOpcycles q ≫ b := by
        simp only [a, b, HomologicalComplex.liftCycles', HomologicalComplex.descOpcycles',
          Category.assoc, HomologicalComplex.p_descOpcycles,
          HomologicalComplex.liftCycles_i_assoc]
      _ = a ≫ complex.homologyπ q ≫ complex.homologyι q ≫ b := by
        rw [HomologicalComplex.homology_π_ι_assoc]
      _ = 0 := by
        have hπ : complex.homologyπ q = 0 := hz.eq_of_tgt _ _
        rw [hπ, zero_comp, comp_zero]
  have hId : (𝟙 (ModuleCat.of K K) : ModuleCat.of K K ⟶ ModuleCat.of K K) = 0 :=
    cycleVector_thirdCoordinate.symm.trans h
  have hK : IsZero (ModuleCat.of K K) := (IsZero.iff_id_eq_zero _).mpr hId
  letI : Subsingleton K := ModuleCat.subsingleton_of_isZero hK
  exact (zero_ne_one : (0 : K) ≠ 1) (Subsingleton.elim _ _)

/-- Native categorical injectivity constructs the actual CE record; no Q is supplied. -/
def Q : CochainComplex.InjectiveCartanEilenbergResolutionInt complex :=
  CochainComplex.InjectiveCartanEilenbergResolutionInt.ofSelf complex

local notation "M" => (𝟭 (ModuleCat K)).op.mapBicomplexInt Q.bicomplex

instance mappedTotal :
    ((𝟭 (ModuleCat K)).op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ) :=
  CochainComplex.InjectiveCartanEilenbergResolutionInt.ofSelf_mapped_hasTotal complex
    (𝟭 (ModuleCat K))

/-- The constructed stored homology complex compares with the actual native self resolution. -/
def storedSelfIso (q : ℤ) :
    (Q.homologyInjectiveResolution q).cocomplex ≅
      (InjectiveResolution.self (Opposite.unop (complex.op.homology q))).cocomplex :=
  CochainComplex.InjectiveCartanEilenbergResolutionInt.ofSelf_storedHomologySelfIso complex q

/-- The actual native sequence of the constructed single-resolution model. -/
def sequence : CohomologicalSpectralSequence (ModuleCat K) 1 :=
  Q.secondFamilyKernelSpectralSequence (𝟭 (ModuleCat K))

/-- The existing given-Q ordinary reader is applied to the actual constructed model. -/
def pageTwoDerivedIso (p : ℕ) (q : ℤ) :
    (sequence.page 2).X ((p : ℤ), q) ≅
      ((𝟭 (ModuleCat K)).rightDerived p).obj (complex.homology q) :=
  Q.secondFamilyKernelPageTwoDerivedIso (𝟭 (ModuleCat K)) p q

/-- Degree zero retains the original unbounded vector-complex homology. -/
def pageTwoZeroIso (q : ℤ) : (sequence.page 2).X (0, q) ≅ complex.homology q :=
  Q.secondFamilyKernelPageTwoZeroCoefficientIso (𝟭 (ModuleCat K)) q

theorem sequence_pageTwo_zero_not_isZero (q : ℤ) : ¬ IsZero ((sequence.page 2).X (0, q)) := by
  intro hz
  exact complex_homology_not_isZero q (hz.of_iso (pageTwoZeroIso q).symm)

example (q : ℤ) :
    Q.secondFamilyKernelPageTwoNativeUnit (𝟭 (ModuleCat K)) q ≫
        (pageTwoDerivedIso 0 q).hom =
      (𝟭 (ModuleCat K)).toRightDerivedZero.app (complex.homology q) :=
  Q.secondFamilyKernelPageTwoNativeUnit_comp (𝟭 (ModuleCat K)) q

example (r r' : ℤ) (pq : ℤ × ℤ) (hrr' : r + 1 = r') (hr : 1 ≤ r) :
    homologyMap ((Q.secondFamilyKernelSpectralSequenceIso (𝟭 (ModuleCat K))).hom.hom r hr) pq ≫
        (sequence.iso r r' pq hrr' hr).hom =
      (M.dualResolutionTailSpectralSequence.iso r r' pq hrr' hr).hom ≫
        ((Q.secondFamilyKernelSpectralSequenceIso (𝟭 (ModuleCat K))).hom.hom r' (by omega)).f pq :=
  (Q.secondFamilyKernelSpectralSequenceIso (𝟭 (ModuleCat K))).hom.comm r r' pq hrr' hr

example (n : ℤ) :
    ((productTotalSpectralObjectModelIso M
      (Q.secondFamilyKernelNegativeSupport (𝟭 (ModuleCat K)))).hom.hom n).app
        (CategoryTheory.ComposableArrows.mk₁
          (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≫
        (Q.secondFamilyKernelFullHyperDerivedIso (𝟭 (ModuleCat K)) n).hom =
      (M.dualResolutionTailSpectralObjectFullIso n).hom ≫
        ((𝟭 (ModuleCat K)).rightMappedTotalHomologyIsoInt complex Q n).hom :=
  Q.secondFamilyKernelFullHyperDerivedIso_comparison (𝟭 (ModuleCat K)) n

end MathlibExtTest.SingleResolutionJordanThree
