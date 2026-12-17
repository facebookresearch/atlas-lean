/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.RingTheory.Flat.Localization
public import MathlibExt.CategoryTheory.Abelian.RightDerived.LocalizationConnectingTransport
public import MathlibExtTest.Algebra.Category.ModuleCat.ThreeLocalizationDerivedCoefficients
public meta import Mathlib.Tactic.NormNum

/-!
# Three-torsion, the localization unit, and a nonzero derived boundary

The short exact sequence ℤ —×3→ ℤ → ℤ/3 gives a nonzero ordinary
right-derived boundary for Hom(ℤ/3, -): the identity of ℤ/3 maps to a
nonzero degree-one class killed by the derived scalar-three map.

For tensor localization at three, the degree-zero derived adjunction unit on
ℤ/3 has a nonzero kernel class represented by 1. Its scalar-three kernel
map is zero and fails to be invertible, although its image after localization
is invertible. The faithful-endpoint criterion detects the failure of the
original kernel/coimage sequence map.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.ThreeLocalizationUnitAndBoundary

open ThreeLocalizationDerivedCoefficients

/-- Tensor localization of integer modules at powers of three. -/
abbrev L : C ⥤ ModuleCat.{0} A := ModuleCat.extendScalars (algebraMap ℤ A)

/-- Restriction along the integer localization map. -/
abbrev R : ModuleCat.{0} A ⥤ C := ModuleCat.restrictScalars (algebraMap ℤ A)

/-- The native extension/restriction adjunction, whose unit sends m to 1 ⊗ m. -/
abbrev adj : L ⊣ R := ModuleCat.extendRestrictScalarsAdj (algebraMap ℤ A)

/-- Tensor localization is additive by its action on pure tensors. -/
instance : L.Additive where
  map_add f g := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    simp [ModuleCat.ExtendScalars.map_tmul, TensorProduct.tmul_add]

private theorem tensor_map_exact (K : ShortComplex C) (hK : K.Exact) : (K.map L).Exact := by
  letI : Module.Flat ℤ A := IsLocalization.flat A S
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hK ⊢
  change Function.Exact (K.f.hom.lTensor A) (K.g.hom.lTensor A)
  exact Module.Flat.lTensor_exact A hK

/-- Flatness of the localization ring gives finite-limit preservation. -/
instance : PreservesFiniteLimits L := by
  exact (((Functor.exact_tfae L).out 2 4).mp (by exact tensor_map_exact)).1

/-- The free rank-one integer module. -/
abbrev integers : C := ModuleCat.of ℤ ℤ

/-- The integer quotient map to ℤ/3. -/
def quotient : integers ⟶ torsion :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 3)).toIntLinearMap

/-- The integer multiplication-by-three presentation of ℤ/3. -/
def sequence : ShortComplex C := ShortComplex.mk (α.app integers) quotient (by
  ext z
  change (((3 : ℕ) • z : ℤ) : ZMod 3) = 0
  simp [nsmul_eq_mul])

/-- The quotient presentation is short exact, using divisibility by three. -/
theorem sequence_shortExact : sequence.ShortExact := by
  refine ModuleCat.shortComplex_shortExact sequence ?_ ?_ ?_
  · intro z
    change (z : ZMod 3) = 0 ↔ ∃ x : ℤ, (3 : ℕ) • x = z
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor <;> rintro ⟨x, hx⟩ <;>
      exact ⟨x, by simpa only [nsmul_eq_mul] using hx.symm⟩
  · intro x y h
    change (3 : ℕ) • x = (3 : ℕ) • y at h
    exact mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0)
      (by simpa only [nsmul_eq_mul] using h)
  · exact ZMod.intCast_surjective (n := 3)

/-- The same presentation as an object of the short exact sequence category. -/
def shortExactSequence : ShortComplex.ShortExactSequences C :=
  ⟨sequence, by exact sequence_shortExact⟩

/-- The additive representable functor Hom(ℤ/3, -). -/
abbrev T : C ⥤ AddCommGrpCat.{0} := preadditiveCoyoneda.obj (Opposite.op torsion)

/-- There are no nonzero homomorphisms from ℤ/3 to ℤ. -/
theorem hom_to_integers_isZero : IsZero (T.obj integers) := by
  apply IsZero.iff_id_eq_zero.mpr
  ext f
  change f = 0
  ext x
  have h := congrArg f.hom (show (3 : ℕ) • x = 0 by simp [nsmul_eq_mul])
  rw [map_nsmul, map_zero] at h
  exact (mul_eq_zero.mp (by simpa only [nsmul_eq_mul] using h)).resolve_left
    (by decide : (3 : ℤ) ≠ 0)

/-- The ordinary degree-zero representable cohomology of the integers vanishes. -/
theorem derived_hom_integers_isZero : IsZero ((T.rightDerived 0).obj integers) :=
  (T.rightDerivedZeroIsoSelf.app integers).isZero_iff.mpr hom_to_integers_isZero

/-- The degree-zero class corresponding to the identity of ℤ/3. -/
def identityClass : (T.rightDerived 0).obj torsion :=
  (T.rightDerivedZeroIsoSelf.app torsion).inv (𝟙 torsion)

/-- The identity coefficient gives a nonzero ordinary degree-zero class. -/
theorem identityClass_ne_zero : identityClass ≠ 0 := by
  intro h
  have hi := ((ConcreteCategory.isIso_iff_bijective
    (T.rightDerivedZeroIsoSelf.app torsion).inv).mp inferInstance).injective
  have hid : (𝟙 torsion : torsion ⟶ torsion) = 0 :=
    hi (by simpa only [identityClass, map_zero] using h)
  exact (by decide : (1 : ZMod 3) ≠ 0) (congrArg (fun f => f (1 : ZMod 3)) hid)

/-- The original ordinary right-derived boundary of the integer presentation. -/
abbrev boundary := (Functor.rightDerivedConnecting T 0).app shortExactSequence

/-- Exactness of the native horseshoe window makes this boundary monic. -/
instance : Mono boundary := by
  obtain ⟨w, he⟩ := RightDerivedDelta.RDexact_C T 0 sequence sequence_shortExact
    (injectiveResolution integers) (injectiveResolution torsion)
  exact he.mono_g (derived_hom_integers_isZero.eq_of_src _ _)

/-- The identity maps to a nonzero degree-one class under the original boundary. -/
theorem boundary_identity_ne_zero : boundary identityClass ≠ 0 := by
  intro h
  have hi := (AddCommGrpCat.mono_iff_injective boundary).mp inferInstance
  exact identityClass_ne_zero (hi (by simpa only [map_zero] using h))

/-- Scalar three acts on all three original terms of the short exact presentation. -/
def scalarSequenceMap : shortExactSequence ⟶ shortExactSequence :=
  ObjectProperty.homMk (ShortComplex.homMk (α.app integers) (α.app integers)
    (α.app torsion) (by exact (α.naturality sequence.f).symm)
    (by exact (α.naturality sequence.g).symm))

/-- The nonzero degree-one boundary class is killed by the derived scalar-three map. -/
theorem derived_three_kills_boundary_identity :
    (T.rightDerived 1).map (α.app integers) (boundary identityClass) = 0 := by
  have h := (Functor.rightDerivedConnecting T 0).naturality scalarSequenceMap
  change (T.rightDerived 0).map (α.app torsion) ≫ boundary =
    boundary ≫ (T.rightDerived 1).map (α.app integers) at h
  rw [torsion_scalar_three_zero, Functor.map_zero, zero_comp] at h
  exact congrArg (fun f => f identityClass) h.symm

/-- Tensor localization kills the three-torsion module by invertibility of three. -/
theorem localized_tensor_torsion_isZero : IsZero (L.obj torsion) := by
  letI : IsIso (L.map (α.app torsion)) := by
    change IsIso (L.map ((3 : ℕ) • (𝟙 torsion)))
    rw [Functor.map_nsmul, Functor.map_id]
    exact scalar_three_isIso (L.obj torsion)
  exact IsZero.of_epi_eq_zero (L.map (α.app torsion))
    (by rw [torsion_scalar_three_zero, Functor.map_zero])

/-- The target of the original degree-zero derived localization unit vanishes. -/
theorem derived_unit_target_isZero :
    IsZero (((F ⋙ (L ⋙ R)).rightDerived 0).obj torsion) :=
  ((F ⋙ (L ⋙ R)).rightDerivedZeroIsoSelf.app torsion).isZero_iff.mpr
    (R.map_isZero localized_tensor_torsion_isZero)

/-- The original degree-zero derived adjunction unit on ℤ/3. -/
abbrev u := adj.rightDerivedLocalizationUnit F 0 torsion

/-- The original unit is zero because its localization target vanishes. -/
theorem unit_zero : u = 0 := derived_unit_target_isZero.eq_of_tgt _ _

/-- The class represented by 1 in the kernel of the original derived unit. -/
def kernelClass : kernel u :=
  (kernel.lift u (F.rightDerivedZeroIsoSelf.app torsion).inv
    (by rw [unit_zero, comp_zero])) (1 : ZMod 3)

/-- The kernel inclusion carries this class to the original degree-zero class of 1. -/
theorem kernelClass_inclusion :
    kernel.ι u kernelClass = (F.rightDerivedZeroIsoSelf.app torsion).inv (1 : ZMod 3) := by
  exact congrArg (fun f : torsion ⟶ (F.rightDerived 0).obj torsion => f (1 : ZMod 3))
    (kernel.lift_ι u (F.rightDerivedZeroIsoSelf.app torsion).inv
      (by rw [unit_zero, comp_zero]))

/-- The original kernel class is nonzero before applying localization. -/
theorem kernelClass_ne_zero : kernelClass ≠ 0 := by
  intro h
  have hv := kernelClass_inclusion
  rw [h, map_zero] at hv
  have hi := ((ConcreteCategory.isIso_iff_bijective
    (F.rightDerivedZeroIsoSelf.app torsion).inv).mp inferInstance).injective
  exact (by decide : (1 : ZMod 3) ≠ 0) (hi (by simpa only [map_zero] using hv.symm))

/-- The coimage, image, and cokernel of the same original unit all vanish. -/
theorem unit_other_obstructions_isZero :
    IsZero (adj.rightDerivedLocalizationKernelSequence F 0 torsion).obj.X₃ ∧
      IsZero (adj.rightDerivedLocalizationCokernelSequence F 0 torsion).obj.X₁ ∧
        IsZero (adj.rightDerivedLocalizationCokernelSequence F 0 torsion).obj.X₃ := by
  have hi : IsZero (Abelian.image u) :=
    IsZero.of_mono (kernel.ι (cokernel.π u)) derived_unit_target_isZero
  exact ⟨(Abelian.coimageIsoImage u).isZero_iff.mpr hi, hi,
    IsZero.of_epi (cokernel.π u) derived_unit_target_isZero⟩

/-- The original scalar-three coefficient map on the kernel of the derived unit. -/
abbrev κ := adj.rightDerivedLocalizationKernelMap F F α 0 torsion

/-- The scalar-three kernel coefficient map is zero. -/
theorem kernel_scalar_three_zero : κ = 0 := by
  have hz : (NatTrans.rightDerived α 0).app torsion = 0 := by
    apply (cancel_epi (F.toRightDerivedZero.app torsion)).mp
    rw [NatTrans.rightDerived_toRightDerivedZero, torsion_scalar_three_zero,
      zero_comp, comp_zero]
  apply (cancel_mono (kernel.ι u)).mp
  simp [κ, Adjunction.rightDerivedLocalizationKernelMap, kernel.map, hz]

/-- A nonzero kernel class prevents its zero coefficient map from being invertible. -/
theorem kernel_scalar_three_not_isIso : ¬ IsIso κ := by
  intro h
  letI := h
  have hk := IsZero.of_epi_eq_zero κ kernel_scalar_three_zero
  have hs : Subsingleton (kernel u) := (ModuleCat.isZero_iff_subsingleton _).mp hk
  exact kernelClass_ne_zero (hs.elim _ _)

/-- The exact localization sends the original kernel to a zero object. -/
theorem localized_kernel_isZero : IsZero (L.obj (kernel u)) := by
  have hs : IsZero (L.obj ((F.rightDerived 0).obj torsion)) :=
    (L.mapIso (F.rightDerivedZeroIsoSelf.app torsion)).isZero_iff.mpr
      localized_tensor_torsion_isZero
  exact IsZero.of_mono (L.map (kernel.ι u)) hs

/-- Localization makes the same noninvertible kernel map invertible. -/
theorem localized_kernel_scalar_three_isIso : IsIso (L.map κ) := by
  rw [localized_kernel_isZero.eq_of_src (L.map κ) (𝟙 _)]
  infer_instance

/-- Faithful observation detects that the original kernel/coimage sequence map
is not invertible, even though exact localization hides its kernel obstruction. -/
theorem original_kernel_sequence_map_not_isIso :
    ¬ IsIso (adj.rightDerivedLocalizationKernelSequenceMap F F α 0 torsion) := by
  intro h
  have hk := ((ShortComplex.isIso_iff_of_faithful_endpoints (𝟭 C) _).mp h).1
  exact kernel_scalar_three_not_isIso (by simpa only [Functor.id_map] using hk)

end MathlibExtTest.ThreeLocalizationUnitAndBoundary
