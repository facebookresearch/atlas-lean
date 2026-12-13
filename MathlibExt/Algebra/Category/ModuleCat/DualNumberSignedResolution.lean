/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.ModuleCat.DualNumberPeriodicModels
public import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Signed native coinduced resolutions over an arbitrary field

The differential with scalar `s` has coordinates `(s E x, x + s E y)`.
Adjacent scalars that sum to zero give an exact complex. Taking
`s_n = (-1)^(n+1)` starts with a differential killing the original
augmentation `(E m,m)` and gives a native injective resolution over any
field. In characteristic two the original uniform differential is recovered.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace ModuleCat.DualNumberCoinduction

variable (k : Type u) [Field k]

def scaledPeriodicLinear (X : ModuleCat.{max u v} (Ring k)) (s : k) :
    (forget k).obj ((coinduction k).obj X) →ₗ[k] (forget k).obj X :=
  ((LinearMap.fst k _ _).comp (coordinates k ((forget k).obj X)).toLinearMap) +
    s • ((epsilonLinear k X).comp
      ((LinearMap.snd k _ _).comp (coordinates k ((forget k).obj X)).toLinearMap))

@[simp]
theorem scaledPeriodicLinear_apply (X : ModuleCat.{max u v} (Ring k))
    (s : k) (g : (coinduction k).obj X) :
    scaledPeriodicLinear k X s g = (coordinates k ((forget k).obj X) g).1 +
      s • epsilonLinear k X (coordinates k ((forget k).obj X) g).2 := rfl

/-- The signed operator is an actual original-ring morphism via the
native adjunction, rather than a guessed pair-module action. -/
def scaledPeriodicDifferential (X : ModuleCat.{max u v} (Ring k)) (s : k) :
    (coinduction k).obj X ⟶ (coinduction k).obj X :=
  ModuleCat.RestrictionCoextensionAdj.HomEquiv.fromRestriction (scalarMap k)
    (ModuleCat.ofHom (scaledPeriodicLinear k X s))

@[simp]
theorem coordinates_scaledPeriodicDifferential (X : ModuleCat.{max u v} (Ring k))
    (s : k) (g : (coinduction k).obj X) :
    coordinates k ((forget k).obj X) (scaledPeriodicDifferential k X s g) =
      (s • epsilonLinear k X (coordinates k ((forget k).obj X) g).1,
        (coordinates k ((forget k).obj X) g).1 +
          s • epsilonLinear k X (coordinates k ((forget k).obj X) g).2) := by
  apply Prod.ext
  · change scaledPeriodicLinear k X s (epsilon k • g) = _
    rw [scaledPeriodicLinear_apply, coordinates_epsilon]
    simp
  · change scaledPeriodicLinear k X s ((1 : Ring k) • g) = _
    rw [one_smul, scaledPeriodicLinear_apply]

theorem scaledPeriodicDifferential_one (X : ModuleCat.{max u v} (Ring k)) :
    scaledPeriodicDifferential k X 1 = periodicDifferential k X := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro g
  apply (coordinates k ((forget k).obj X)).injective
  simp only [coordinates_scaledPeriodicDifferential, coordinates_periodicDifferential, one_smul]

private theorem epsilon_square_value (X : ModuleCat.{max u v} (Ring k)) (x : X) :
    epsilonLinear k X (epsilonLinear k X x) = 0 :=
  LinearMap.congr_fun (epsilonLinear_square_zero k X) x

theorem scaledPeriodicDifferential_naturality
    {X Y : ModuleCat.{max u v} (Ring k)} (f : X ⟶ Y) (s : k) :
    scaledPeriodicDifferential k X s ≫ (coinduction k).map f =
      (coinduction k).map f ≫ scaledPeriodicDifferential k Y s := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro g
  apply (coordinates k ((forget k).obj Y)).injective
  simp only [coordinates_coinduction_map, coordinates_scaledPeriodicDifferential,
    map_add, map_smul, epsilonLinear_naturality]

/-- Opposite adjacent signs cancel the square in the actual original ring. -/
theorem scaledPeriodicDifferential_comp_zero
    (X : ModuleCat.{max u v} (Ring k)) (s t : k) (hst : s + t = 0) :
    scaledPeriodicDifferential k X s ≫ scaledPeriodicDifferential k X t = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro g
  apply (coordinates k ((forget k).obj X)).injective
  rw [coordinates_scaledPeriodicDifferential, coordinates_scaledPeriodicDifferential, map_zero]
  simp only [map_smul, map_add, epsilon_square_value, smul_zero, add_zero,
    ← add_smul, hst, zero_smul]

theorem augmentation_scaled_zero (X : ModuleCat.{max u v} (Ring k)) :
    augmentation k X ≫ scaledPeriodicDifferential k X (-1) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (coordinates k ((forget k).obj X)).injective
  rw [coordinates_scaledPeriodicDifferential, coordinates_augmentation, map_zero]
  change ((-1 : k) • epsilonLinear k X (epsilonLinear k X x),
    epsilonLinear k X x + (-1 : k) • epsilonLinear k X x) = 0
  rw [epsilon_square_value, smul_zero, neg_one_smul, add_neg_cancel]

def scaledShortComplex (X : ModuleCat.{max u v} (Ring k))
    (s t : k) (hst : s + t = 0) : ShortComplex (ModuleCat.{max u v} (Ring k)) :=
  ShortComplex.mk (scaledPeriodicDifferential k X s) (scaledPeriodicDifferential k X t)
    (scaledPeriodicDifferential_comp_zero k X s t hst)

/-- Every kernel value has the actual preceding signed preimage. -/
theorem scaledShortComplex_exact (X : ModuleCat.{max u v} (Ring k))
    (s t : k) (hst : s + t = 0) : (scaledShortComplex k X s t hst).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).2
  intro g hg
  have h : (coordinates k ((forget k).obj X) g).1 +
      t • epsilonLinear k X (coordinates k ((forget k).obj X) g).2 = 0 := by
    have hc := congrArg (fun y => (coordinates k ((forget k).obj X) y).2) hg
    simpa only [scaledShortComplex, coordinates_scaledPeriodicDifferential, map_zero] using hc
  have hs : s = -t := eq_neg_of_add_eq_zero_left hst
  have hx : (coordinates k ((forget k).obj X) g).1 =
      -(t • epsilonLinear k X (coordinates k ((forget k).obj X) g).2) :=
    eq_neg_of_add_eq_zero_left h
  refine ⟨(coordinates k ((forget k).obj X)).symm
    ((coordinates k ((forget k).obj X) g).2, 0), ?_⟩
  apply (coordinates k ((forget k).obj X)).injective
  rw [coordinates_scaledPeriodicDifferential, LinearEquiv.apply_symm_apply]
  apply Prod.ext
  · rw [hs, neg_smul, hx]
  · rw [map_zero, smul_zero, add_zero]

def signedAugmentationShortComplex (X : ModuleCat.{max u v} (Ring k)) :
    ShortComplex (ModuleCat.{max u v} (Ring k)) :=
  ShortComplex.mk (augmentation k X) (scaledPeriodicDifferential k X (-1))
    (augmentation_scaled_zero k X)

theorem signedAugmentationShortComplex_exact (X : ModuleCat.{max u v} (Ring k)) :
    (signedAugmentationShortComplex k X).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).2
  intro g hg
  have h : (coordinates k ((forget k).obj X) g).1 +
      (-1 : k) • epsilonLinear k X (coordinates k ((forget k).obj X) g).2 = 0 := by
    have hc := congrArg (fun y => (coordinates k ((forget k).obj X) y).2) hg
    simpa only [signedAugmentationShortComplex, coordinates_scaledPeriodicDifferential,
      map_zero] using hc
  have hx : (coordinates k ((forget k).obj X) g).1 =
      epsilonLinear k X (coordinates k ((forget k).obj X) g).2 := by
    have hx := eq_neg_of_add_eq_zero_left h
    simpa only [neg_one_smul, neg_neg] using hx
  refine ⟨(coordinates k ((forget k).obj X) g).2, ?_⟩
  apply (coordinates k ((forget k).obj X)).injective
  rw [coordinates_augmentation]
  exact Prod.ext hx.symm rfl

def resolutionSign (n : ℕ) : k := (-1) ^ (n + 1)

@[simp]
theorem resolutionSign_zero : resolutionSign k 0 = -1 := by simp [resolutionSign]

theorem resolutionSign_succ (n : ℕ) : resolutionSign k (n + 1) = -resolutionSign k n := by
  change (-1 : k) ^ ((n + 1) + 1) = -((-1 : k) ^ (n + 1))
  rw [pow_succ, mul_neg_one]

theorem resolutionSign_add_succ (n : ℕ) :
    resolutionSign k n + resolutionSign k (n + 1) = 0 := by
  rw [resolutionSign_succ, add_neg_cancel]

theorem resolutionSign_eq_one_of_charTwo [CharP k 2] (n : ℕ) :
    resolutionSign k n = 1 := by simp [resolutionSign, CharTwo.neg_one_eq_one]

def signedCocomplex (X : ModuleCat.{max u v} (Ring k)) :
    CochainComplex (ModuleCat.{max u v} (Ring k)) ℕ :=
  CochainComplex.of (fun _ => (coinduction k).obj X)
    (fun n => scaledPeriodicDifferential k X (resolutionSign k n))
    (fun n => scaledPeriodicDifferential_comp_zero k X _ _ (resolutionSign_add_succ k n))

@[simp]
theorem signedCocomplex_d_succ (X : ModuleCat.{max u v} (Ring k)) (n : ℕ) :
    (signedCocomplex k X).d n (n + 1) =
      scaledPeriodicDifferential k X (resolutionSign k n) := CochainComplex.of_d _ _ n

def signedAugmentation (X : ModuleCat.{max u v} (Ring k)) :
    (CochainComplex.single₀ _).obj X ⟶ signedCocomplex k X :=
  (CochainComplex.fromSingle₀Equiv (signedCocomplex k X) X).symm
    ⟨augmentation k X, by simpa only [signedCocomplex_d_succ, resolutionSign_zero] using
      augmentation_scaled_zero k X⟩

@[simp]
theorem signedAugmentation_f_zero (X : ModuleCat.{max u v} (Ring k)) :
    (signedAugmentation k X).f 0 = augmentation k X :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

theorem signedCocomplex_exactAt_succ (X : ModuleCat.{max u v} (Ring k)) (n : ℕ) :
    (signedCocomplex k X).ExactAt (n + 1) := by
  apply (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2)
    (by simp) (by simp only [CochainComplex.next]; rfl)).2
  simpa only [scaledShortComplex, signedCocomplex_d_succ] using
    scaledShortComplex_exact k X _ _ (resolutionSign_add_succ k n)

theorem signedAugmentation_quasiIso (X : ModuleCat.{max u v} (Ring k)) :
    QuasiIso (signedAugmentation k X) := by
  rw [HomologicalComplex.quasiIso_iff]
  intro n
  cases n with
  | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff]
      apply (ShortComplex.quasiIso_iff_of_zeros _
        (by simp [HomologicalComplex.shortComplexFunctor'])
        (by simp [HomologicalComplex.shortComplexFunctor'])
        (by simp [HomologicalComplex.shortComplexFunctor', signedCocomplex, CochainComplex.of.d])).2
      constructor
      · simpa only [HomologicalComplex.shortComplexFunctor', signedAugmentation_f_zero,
          signedCocomplex_d_succ, resolutionSign_zero] using
            signedAugmentationShortComplex_exact k X
      · simpa only [HomologicalComplex.shortComplexFunctor', signedAugmentation_f_zero] using
          augmentation_mono k X
  | succ n =>
      rw [HomologicalComplex.quasiIsoAt_iff_exactAt _ (n + 1)
        (CochainComplex.exactAt_succ_single_obj _ _)]
      exact signedCocomplex_exactAt_succ k X n

/-- All native injective-resolution fields are supplied by actual
coinduced terms, the original unit, and the proved signed quasi-isomorphism. -/
def signedInjectiveResolution (X : ModuleCat.{max u v} (Ring k)) : InjectiveResolution X where
  cocomplex := signedCocomplex k X
  injective _ := coinduced_injective k ((forget k).obj X)
  hasHomology _ := inferInstance
  ι := signedAugmentation k X
  quasiIso := signedAugmentation_quasiIso k X

/-- The actual signed vertical map under the coefficient functor. -/
theorem fixedCoinducedEquiv_scaledPeriodicDifferential
    (X : ModuleCat.{max u v} (Ring k)) (s : k)
    (x : (fixedFunctor k).obj ((coinduction k).obj X)) :
    fixedCoinducedEquiv k ((forget k).obj X)
        ((fixedFunctor k).map (scaledPeriodicDifferential k X s) x) =
      s • epsilonLinear k X (fixedCoinducedEquiv k ((forget k).obj X) x) := by
  change (coordinates k ((forget k).obj X) (scaledPeriodicDifferential k X s x.val)).2 = _
  rw [coordinates_scaledPeriodicDifferential]
  change (coordinates k ((forget k).obj X) x.val).1 +
    s • epsilonLinear k X (coordinates k ((forget k).obj X) x.val).2 = _
  rw [coinduced_fixed_first_zero, zero_add]
  rfl

theorem realized_signed_vertical (V : ModuleCat.{max u v} k) (s : k)
    (x : (fixedFunctor k).obj ((coinduction k).obj (Coinduced k V))) :
    realizedTermEquiv k V
        ((fixedFunctor k).map (scaledPeriodicDifferential k (Coinduced k V) s) x) =
      (0, s • (realizedTermEquiv k V x).1) := by
  change coordinates k V
    (fixedCoinducedEquiv k ((forget k).obj (Coinduced k V))
      ((fixedFunctor k).map (scaledPeriodicDifferential k (Coinduced k V) s) x)) = _
  rw [fixedCoinducedEquiv_scaledPeriodicDifferential, map_smul]
  change s • coordinates k V (epsilon k •
    fixedCoinducedEquiv k ((forget k).obj (Coinduced k V)) x) = _
  rw [coordinates_epsilon]
  simp

end ModuleCat.DualNumberCoinduction
