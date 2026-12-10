/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.FlatScalarExtensionTorCoherence
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega

/-!
# A surviving native Tor class after localization of the integers

The actual presentation `ℤ --3--> ℤ → ℤ/3` gives a two-term projective
resolution. Tensoring with `ℤ/3` has a zero degree-one differential. The
native homology quotient gives a class with an independent unitor decoder
equal to one, before scalar base change is applied.

Localization away from two is flat and has an actual ring map to `ℤ/3`.
Its induced scalar coefficient map reads one on the scalar-extended Tor
class. The canonical flat Tor comparison therefore gives a nonzero native
Tor class over the localization. These are module-valued derived functors,
with no K-flat replacement or prescribed class as an input.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped ModuleCat.UniverseTensor ChangeOfRings TensorProduct

namespace MathlibExtTest.TorBaseChangeCyclicFixture

abbrev C := ModuleCat.{0} ℤ
abbrev Z : C := ModuleCat.of ℤ ℤ
abbrev M : C := ModuleCat.of ℤ (ZMod 3)

def three : Z ⟶ Z := (3 : ℕ) • 𝟙 Z

def reduction : Z ⟶ M :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 3)).toIntLinearMap

instance three_mono : Mono three := by
  rw [ModuleCat.mono_iff_injective]
  change Function.Injective (fun z : ℤ => (3 : ℕ) • z)
  intro x y h
  simp only [nsmul_eq_mul] at h
  omega

instance reduction_epi : Epi reduction := by
  rw [ModuleCat.epi_iff_surjective]
  change Function.Surjective (fun z : ℤ => (z : ZMod 3))
  exact ZMod.intCast_surjective

theorem three_reduction_zero : three ≫ reduction = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (((3 : ℕ) • z : ℤ) : ZMod 3) = 0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((3 : ℕ) • z) 3).2
    ⟨z, by simp only [nsmul_eq_mul]⟩

def presentation : ShortComplex C := ShortComplex.mk three reduction three_reduction_zero

theorem presentation_exact : presentation.Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  change ∀ z : ℤ, (z : ZMod 3) = 0 → ∃ w : ℤ, (3 : ℕ) • w = z
  intro z hz
  obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).1 hz
  exact ⟨w, by simpa only [nsmul_eq_mul] using hw.symm⟩

theorem presentation_shortExact : presentation.ShortExact where
  exact := presentation_exact
  mono_f := three_mono
  epi_g := reduction_epi

def term : ℕ → C
  | 0 => Z
  | 1 => Z
  | _ + 2 => 0

def differential : ∀ n : ℕ, term (n + 1) ⟶ term n
  | 0 => three
  | _ + 1 => 0

theorem differential_square (n : ℕ) :
    differential (n + 1) ≫ differential n = 0 := by
  cases n <;> simp [differential]

def P : ChainComplex C ℕ := ChainComplex.of term differential differential_square

theorem P_d_one_zero : P.d 1 0 = three := by simp [P, differential]
theorem P_d_two_one : P.d 2 1 = 0 := by simp [P, differential]

theorem P_exact_succ (n : ℕ) : P.ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' P (n + 2) (n + 1) n
    ((ComplexShape.down ℕ).prev_eq' (by rfl))
    ((ComplexShape.down ℕ).next_eq' (by rfl))]
  cases n with
  | zero =>
    let S := P.sc' 2 1 0
    change S.Exact
    have hzero : S.f = 0 := P_d_two_one
    letI : Mono S.g := by change Mono (P.d 1 0); rw [P_d_one_zero]; infer_instance
    exact (S.exact_iff_mono hzero).2 inferInstance
  | succ n =>
    apply ShortComplex.exact_of_isZero_X₂
    change IsZero (0 : C)
    exact isZero_zero C

def augmentation : P ⟶ (ChainComplex.single₀ C).obj M :=
  (ChainComplex.toSingle₀Equiv P M).symm ⟨reduction, by
    rw [P_d_one_zero]
    exact three_reduction_zero⟩

def Q : ProjectiveResolution M where
  complex := P
  projective n := by
    cases n with
    | zero => exact ModuleCat.projective_of_free (Module.Basis.singleton (Fin 1) ℤ)
    | succ n =>
      cases n with
      | zero => exact ModuleCat.projective_of_free (Module.Basis.singleton (Fin 1) ℤ)
      | succ n => change Projective (0 : C); infer_instance
  π := augmentation
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp [augmentation]
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
          ⟨presentation_exact, reduction_epi⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp [P, differential, presentation]) (by simp [presentation])
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · exact P_exact_succ n
      · exact ChainComplex.exactAt_succ_single_obj _ _⟩

abbrev F : C ⥤ C := (tensoringLeft C).obj M
abbrev K : ChainComplex C ℕ := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex

theorem K_outgoing_zero : K.d 1 0 = 0 := by
  change F.map (P.d 1 0) = 0
  rw [P_d_one_zero]
  change (𝟙 M ⊗ₘ three) = 0
  apply ModuleCat.hom_ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul m z =>
    change m ⊗ₜ[ℤ] ((3 : ℕ) • z) = 0
    rw [TensorProduct.tmul_nsmul, ← TensorProduct.nsmul_tmul]
    simp [nsmul_eq_mul]
  | add x y hx hy => simp [map_add, hx, hy]

theorem K_incoming_zero : K.d 2 1 = 0 := by
  change F.map (P.d 2 1) = 0
  rw [P_d_two_one, Functor.map_zero]

def read : K.X 1 ⟶ M := (TensorProduct.rid ℤ M).toModuleIso.hom

def cycleLift : K.X 1 ⟶ K.cycles 1 :=
  K.liftCycles (𝟙 _) 0 ((ComplexShape.down ℕ).next_eq' (by rfl))
    (by rw [K_outgoing_zero, CategoryTheory.Limits.comp_zero])

theorem cycleLift_i : cycleLift ≫ K.iCycles 1 = 𝟙 (K.X 1) :=
  K.liftCycles_i _ _ _ _

def classMap : K.X 1 ⟶ K.homology 1 := cycleLift ≫ K.homologyπ 1

theorem read_boundary :
    (K.sc 1).toCycles ≫ (K.iCycles 1 ≫ read) = 0 := by
  rw [← Category.assoc, ShortComplex.toCycles_i]
  change K.d ((ComplexShape.down ℕ).prev 1) 1 ≫ read = 0
  rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)]
  rw [K_incoming_zero, CategoryTheory.Limits.zero_comp]

def decoder : K.homology 1 ⟶ M :=
  (K.sc 1).descHomology (K.iCycles 1 ≫ read) read_boundary

theorem classMap_decoder : classMap ≫ decoder = read := by
  change (cycleLift ≫ (K.sc 1).homologyπ) ≫ (K.sc 1).descHomology _ _ = read
  rw [Category.assoc, ShortComplex.π_descHomology, ← Category.assoc,
    cycleLift_i, Category.id_comp]

def cycleClass : K.homology 1 := classMap ((1 : ZMod 3) ⊗ₜ[ℤ] (1 : ℤ))

theorem cycleClass_decode : decoder cycleClass = 1 := by
  have h := ConcreteCategory.congr_hom classMap_decoder
    ((1 : ZMod 3) ⊗ₜ[ℤ] (1 : ℤ))
  exact h.trans (by simp [read])

abbrev T : C := ((Tor C 1).obj M).obj M

def torClass : T := (Q.isoLeftDerivedObj F 1).inv cycleClass
def torDecoder : T ⟶ M := (Q.isoLeftDerivedObj F 1).hom ≫ decoder

theorem torClass_decode : torDecoder torClass = 1 := by
  have h := ConcreteCategory.congr_hom
    ((Q.isoLeftDerivedObj F 1).inv_hom_id_assoc decoder) cycleClass
  exact h.trans cycleClass_decode

theorem torClass_nonzero : torClass ≠ 0 := by
  intro hz
  have h := torClass_decode
  rw [hz, map_zero] at h
  exact (by decide : (0 : ZMod 3) ≠ 1) h

end MathlibExtTest.TorBaseChangeCyclicFixture

namespace MathlibExtTest.TorLocalizationBaseChange

open TorBaseChangeCyclicFixture

abbrev S := Localization.Away (2 : ℤ)
def f : ℤ →+* S := algebraMap ℤ S

local instance instFlatLocalization : Module.Flat ℤ S :=
  IsLocalization.flat ℤ (Submonoid.powers (2 : ℤ))

theorem f_flat : f.Flat :=
  RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat ℤ (Submonoid.powers (2 : ℤ)))

def toModThree : S →+* ZMod 3 :=
  IsLocalization.Away.lift (2 : ℤ)
    (g := Int.castRingHom (ZMod 3))
    (by exact ⟨⟨2, 2, by decide, by decide⟩, by norm_num⟩)

local instance instAlgebraToModThree : Algebra S (ZMod 3) := toModThree.toAlgebra

abbrev W : ModuleCat.{0} S := ModuleCat.of S (ZMod 3)
abbrev E := ModuleCat.extendScalars f

def originalCoefficient : M ⟶ (ModuleCat.restrictScalars f).obj W :=
  ModuleCat.ofHom
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro r m
        change (r : ZMod 3) * m = toModThree (f r) * m
        simp [f, toModThree] }

def coefficientDecoder : E.obj M ⟶ W :=
  ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M W).symm originalCoefficient

theorem coefficientDecoder_one_tmul (m : M) :
    coefficientDecoder ((1 : S) ⊗ₜ[ℤ,f] m) = m := by
  have h := ModuleCat.extendRestrictScalarsAdj_homEquiv_apply
    (φ := coefficientDecoder) (m := m)
  simpa only [coefficientDecoder, Equiv.apply_symm_apply, originalCoefficient] using h.symm

def extendedClass : E.obj T := (1 : S) ⊗ₜ[ℤ,f] torClass
def extendedDecoder : E.obj T ⟶ W := E.map torDecoder ≫ coefficientDecoder

theorem extendedClass_decode : extendedDecoder extendedClass = 1 := by
  change coefficientDecoder (E.map torDecoder ((1 : S) ⊗ₜ[ℤ,f] torClass)) = 1
  rw [ModuleCat.ExtendScalars.map_tmul, torClass_decode, coefficientDecoder_one_tmul]

theorem extendedClass_nonzero : extendedClass ≠ 0 := by
  intro hz
  have h := extendedClass_decode
  rw [hz, map_zero] at h
  exact (by decide : (0 : ZMod 3) ≠ 1) h

abbrev localTor : ModuleCat.{0} S :=
  ((Tor (ModuleCat.{0} S) 1).obj (E.obj M)).obj (E.obj M)

def localClass : localTor := (ModuleCat.UniverseTensor.flatScalarExtensionTorBaseChangeIso ℤ S M M 1).hom extendedClass

theorem localClass_nonzero : localClass ≠ 0 := by
  intro hz
  have hi : Function.Injective ((ModuleCat.UniverseTensor.flatScalarExtensionTorBaseChangeIso ℤ S M M 1).hom) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  exact extendedClass_nonzero (hi (hz.trans (map_zero _).symm))

example : presentation.ShortExact ∧ P.d 1 0 = three ∧ three (1 : ℤ) = 3 :=
  ⟨presentation_shortExact, P_d_one_zero, rfl⟩

example : torDecoder torClass = 1 ∧ torClass ≠ 0 :=
  ⟨torClass_decode, torClass_nonzero⟩

example : f.Flat ∧ extendedDecoder extendedClass = 1 ∧ extendedClass ≠ 0 :=
  ⟨f_flat, extendedClass_decode, extendedClass_nonzero⟩

example : localClass ≠ 0 := localClass_nonzero

end MathlibExtTest.TorLocalizationBaseChange
