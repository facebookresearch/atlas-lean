/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.CyclicQuotient
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# The actual weighted SBI extension and native triangle

The first cyclic coefficient is the original weight-p complex. The S
map shifts Laurent exponent by one and discards the new positive part.
Its target is the native degree-two shift of the weight-(p-1) cyclic
complex. The actual first/S sequence is short exact; its connecting map
is native B. Native derived-category short-exact triangle construction
then gives the distinguished SBI triangle.

The S map is earned by native cokernel factorization of the actual
Laurent quotient. Its module inverse section is not asserted to be a
chain section, and no Milnor or homology-limit outcome is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentDifferential

universe u w

namespace MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.SBI

variable {R : Type u} [CommRing R] (G : GradedMixed R) (p n : ℤ)

/-- The actual S coefficient map shifts the Laurent exponent and takes the cyclic quotient. -/
def termS : CyclicQuotient.term G p n ⟶ CyclicQuotient.term G (p - 1) (n + 2) :=
  CyclicQuotient.include G p n ≫ Periodicity.uCoeff G p n ≫ CyclicQuotient.project G (p - 1) (n + 2)

/-- The original Laurent periodicity map has the constructed cyclic S factorization on terms. -/
@[reassoc]
theorem termS_factorization : CyclicQuotient.project G p n ≫ termS G p n =
    Periodicity.uCoeff G p n ≫ CyclicQuotient.project G (p - 1) (n + 2) := by
  apply ModuleCat.hom_ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  funext j
  by_cases hj : j ≤ 0
  · have hj' : j - 1 ≤ 0 := by omega
    simp [termS, CyclicQuotient.include, CyclicQuotient.project, Periodicity.uCoeff, hj, hj']
  · simp [termS, CyclicQuotient.include, CyclicQuotient.project, hj]

/-- The original first cyclic coefficient is killed by the actual S map. -/
@[reassoc]
theorem first_termS : CyclicQuotient.first G p n ≫ termS G p n = 0 := by
  apply ModuleCat.hom_ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  funext j
  by_cases hj : j ≤ 0
  · have hj' : j - 1 ≠ 0 := by omega
    simp [termS, CyclicQuotient.first, CyclicQuotient.include,
      CyclicQuotient.project, Periodicity.uCoeff, hj, hj']
  · simp [termS, CyclicQuotient.project, hj]

/-- The actual module section of S uses the finite-negative Laurent inverse, followed by cyclic projection. -/
def termSection : CyclicQuotient.term G (p - 1) (n + 2) ⟶ CyclicQuotient.term G p n :=
  CyclicQuotient.include G (p - 1) (n + 2) ≫ Periodicity.uInvCoeff G p n ≫ CyclicQuotient.project G p n

/-- The actual degreewise S section is a right inverse on cyclic coefficients. -/
@[reassoc]
theorem termSection_termS : termSection G p n ≫ termS G p n = 𝟙 _ := by
  dsimp only [termSection]
  simp only [Category.assoc, termS_factorization,
    Periodicity.uInvCoeff_uCoeff_assoc, Category.id_comp,
    CyclicQuotient.include_project]

/-- The actual S coefficient quotient is degreewise a split epimorphism. -/
instance termS_isSplitEpi : IsSplitEpi (termS G p n) :=
  ⟨⟨{ section_ := termSection G p n, id := termSection_termS G p n }⟩⟩

/-- The actual kernel of S is exactly the original coordinate-zero cyclic coefficient. -/
theorem reconstruct_first (x : CyclicQuotient.term G p n) (hx : termS G p n x = 0) :
    CyclicQuotient.first G p n (CyclicQuotient.readFirst G p n x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  funext j
  by_cases hj : j = 0
  · subst j
    simp [CyclicQuotient.first, CyclicQuotient.readFirst, factors]
  · by_cases hj' : j ≤ 0
    · have hj'' : j + 1 ≤ 0 := by omega
      have h := congrArg (fun y : CyclicQuotient.term G (p - 1) (n + 2) => y.val.val (j + 1)) hx
      have hw : (p - 1) + (j + 1) = p + j := by omega
      have hd : n + 2 - 2 * (j + 1) = n - 2 * j := by omega
      have hj''' : j + 1 - 1 = j := by omega
      have hzero : x.val.val j = 0 := by
        simpa [termS, CyclicQuotient.include, CyclicQuotient.project,
          Periodicity.uCoeff, hw, hd, hj'', hj'''] using h
      simp [CyclicQuotient.first, hj, hzero]
    · simp [CyclicQuotient.first, hj, x.property j (by omega)]

/-- The original first/S cyclic coefficient short complex. -/
def termSequence : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (CyclicQuotient.first G p n) (termS G p n) (first_termS G p n)

/-- The actual first coefficient and S quotient give the earned degreewise SBI SES. -/
theorem termSequence_shortExact : (termSequence G p n).ShortExact where
  exact := by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro x
    constructor
    · intro hx
      exact ⟨CyclicQuotient.readFirst G p n x, reconstruct_first G p n x hx⟩
    · rintro ⟨y, hy⟩
      have h := ConcreteCategory.congr_hom (first_termS G p n) y
      simpa only [hy] using h
  mono_f := by
    rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    have h := congrArg (CyclicQuotient.readFirst G p n) hxy
    simpa [CyclicQuotient.first, CyclicQuotient.readFirst, factors] using h
  epi_g := inferInstance

variable {G} (M : ∀ q : ℤ, NegativeCyclicModel G q)

/-- The actual Laurent-to-cyclic quotient has its native kernel sequence. -/
def quotientSequence (p : ℤ) : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ) :=
  ShortComplex.mk (kernel.ι (CyclicQuotient.projection M p)) (CyclicQuotient.projection M p)
    (kernel.condition _)

/-- Native kernels and the actual quotient epimorphism earn the cyclic quotient SES. -/
theorem quotientSequence_shortExact (p : ℤ) : (quotientSequence M p).ShortExact where
  exact := ShortComplex.exact_kernel _
  mono_f := inferInstance
  epi_g := inferInstance

/-- The actual Laurent u map followed by the native shifted cyclic quotient. -/
def LaurentS (p : ℤ) : LaurentDifferential.complex M p ⟶
    (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).obj (CyclicQuotient.complex M (p - 1)) :=
  (Periodicity.iso M p).hom ≫
    (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).map (CyclicQuotient.projection M (p - 1))

/-- The actual Laurent S composite factors through the original cyclic quotient in every degree. -/
theorem quotient_termS (p n : ℤ) :
    (CyclicQuotient.projection M p).f n ≫ termS G p n = (LaurentS M p).f n :=
  termS_factorization G p n

/-- The native cyclic quotient kernel is killed by the actual Laurent S composite. -/
theorem kernel_LaurentS (p : ℤ) : (quotientSequence M p).f ≫ LaurentS M p = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  have h := congrArg (fun f => f.f n) (quotientSequence M p).zero
  change ((quotientSequence M p).f).f n ≫ (CyclicQuotient.projection M p).f n = 0 at h
  change ((quotientSequence M p).f).f n ≫ (LaurentS M p).f n = 0
  rw [← quotient_termS, ← Category.assoc, h, CategoryTheory.Limits.zero_comp]

/-- Native cokernel factorization constructs the actual cochain S map. -/
def S (p : ℤ) : CyclicQuotient.complex M p ⟶
    (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).obj (CyclicQuotient.complex M (p - 1)) :=
  (quotientSequence_shortExact M p).exact.desc (LaurentS M p) (kernel_LaurentS M p)

/-- The constructed S cochain map has its original Laurent quotient factorization. -/
@[reassoc]
theorem quotient_S (p : ℤ) : CyclicQuotient.projection M p ≫ S M p = LaurentS M p :=
  (quotientSequence_shortExact M p).exact.g_desc _ _

/-- The native cochain S map has precisely the original Laurent coefficient formula. -/
@[simp]
theorem S_f (p n : ℤ) : (S M p).f n = termS G p n := by
  apply (cancel_epi ((CyclicQuotient.projection M p).f n)).1
  have h := congrArg (fun f => f.f n) (quotient_S M p)
  rw [quotient_termS]
  exact h

/-- The original first cyclic cochain coefficient is killed by the native S map. -/
@[reassoc]
theorem I_S (p : ℤ) : CyclicQuotient.I M p ≫ S M p = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  simpa only [HomologicalComplex.comp_f, S_f] using first_termS G p n

/-- The actual weighted SBI cochain short complex. -/
def sequence (p : ℤ) : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ) :=
  ShortComplex.mk (CyclicQuotient.I M p) (S M p) (I_S M p)

/-- The actual first/S cyclic sequence is short exact, with the native degree-two target shift. -/
theorem sequence_shortExact (p : ℤ) : (sequence M p).ShortExact := by
  apply (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2
  intro n
  let e : (sequence M p).map (HomologicalComplex.eval (ModuleCat R) (.up ℤ) n) ≅
      termSequence G p n := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [sequence, termSequence, CyclicQuotient.I]) (by simp [sequence, termSequence, S_f])
  exact ShortComplex.shortExact_of_iso e.symm (termSequence_shortExact G p n)

/-- The native cohomological B map of the actual weighted SBI extension. -/
def B (p n : ℤ) : ((shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).obj
    (CyclicQuotient.complex M (p - 1))).homology n ⟶ (G.weight p).homology (n + 1) :=
  (sequence_shortExact M p).δ n (n + 1) (by rfl)

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The actual SBI short exact sequence supplies its native derived-category triangle. -/
def triangle (p : ℤ) : CategoryTheory.Pretriangulated.Triangle (DerivedCategory (ModuleCat.{u} R)) :=
  DerivedCategory.triangleOfSES (sequence_shortExact M p)

/-- The SBI triangle is distinguished by the native short-exact triangle theorem. -/
theorem triangle_distinguished (p : ℤ) :
    triangle M p ∈ CategoryTheory.Pretriangulated.distTriang (DerivedCategory (ModuleCat.{u} R)) :=
  DerivedCategory.triangleOfSES_distinguished (sequence_shortExact M p)

end MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.SBI
