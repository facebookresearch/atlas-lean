/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CompletionDiagrams
import MathlibExt.Algebra.Homology.ScalarRestrictionCompletion
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic

/-!
# A constructed mixed product fixture for completion clients

The internal differential is zero and epsilon sends (a,b) to (b,0).
The resulting negative differential reads the predecessor's second entry.
This gives an actual square-zero product cochain model in every degree,
with coefficient maps fixed on all product entries. The polynomial
characteristic-two module over ℤ is nonflat and has nonzero epsilon values.
This weighted fixture does not identify an unbounded localized Laurent
carrier with a full periodic product.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open CochainComplex.HomComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic

universe u

namespace MathlibExtTest.NegativeCyclicCompletionFixture

variable {R : Type u} [CommRing R]

abbrev pair (M : ModuleCat.{u} R) := ModuleCat.of R (M × M)

def tau (M : ModuleCat.{u} R) : pair M ⟶ pair M := ModuleCat.ofHom
  { toFun x := (x.2, 0)
    map_add' := by intro x y; simp
    map_smul' := by intro r x; simp }

theorem tau_square (M : ModuleCat.{u} R) : tau M ≫ tau M = 0 := by
  apply ModuleCat.hom_ext
  ext x <;> rfl

def factor (M : ModuleCat.{u} R) : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of (fun _ => pair M) (fun _ => 0) (fun _ => by simp)

theorem factor_d (M : ModuleCat.{u} R) (a b : ℤ) : (factor M).d a b = 0 := by
  by_cases h : a + 1 = b
  · subst b
    simp [factor]
  · exact (factor M).shape _ _ h

def epsilon (M : ModuleCat.{u} R) : Cochain (factor M) (factor M) (-1) :=
  Cochain.mk (fun _ _ _ => tau M)

theorem epsilon_closed (M : ModuleCat.{u} R) : δ (-1) 0 (epsilon M) = 0 := by
  apply Cochain.ext
  intro a b hab
  obtain rfl : b = a := by omega
  rw [δ_v (-1) 0 rfl (epsilon M) a a (by omega) (a - 1) (a + 1) rfl rfl]
  simp [factor_d, epsilon, Cochain.mk_v]

theorem epsilon_square (M : ModuleCat.{u} R) :
    (epsilon M).comp (epsilon M) (show (-1 : ℤ) + -1 = -2 by omega) = 0 := by
  apply Cochain.ext
  intro a b hab
  rw [Cochain.comp_v _ _ (show (-1 : ℤ) + -1 = -2 by omega)
    a (a - 1) b (by omega) (by omega)]
  simp [epsilon, Cochain.mk_v, tau_square]

def graded (M : ModuleCat.{u} R) : GradedMixed R where
  weight _ := factor M
  epsilon _ := epsilon M
  closed _ := epsilon_closed M
  square _ := epsilon_square M

def previous (M : ModuleCat.{u} R) (x : ℕ → pair M) : ℕ → M
  | 0 => 0
  | j + 1 => (x j).2

theorem raw_apply (M : ModuleCat.{u} R) (n : ℤ) (x : ℕ → pair M) (i : ℕ) :
    GradedMixedCochainModels.differential (graded M) 0 n x i =
      (previous M x i, 0) := by
  change (factor M).d _ _ (x i) + incoming (graded M) 0 n i x = _
  rw [factor_d]
  cases i <;> simp [previous, incoming, graded, epsilon, Cochain.mk_v, tau, factor]

theorem raw_square (M : ModuleCat.{u} R) (n : ℤ) :
    GradedMixedCochainModels.differential (graded M) 0 n ≫
      GradedMixedCochainModels.differential (graded M) 0 (n + 1) = 0 := by
  apply ModuleCat.hom_ext
  ext x i
  change GradedMixedCochainModels.differential (graded M) 0 (n + 1)
    (GradedMixedCochainModels.differential (graded M) 0 n x) i = 0
  rw [raw_apply]
  cases i <;> simp [previous, raw_apply]

def fullComplex (M : ModuleCat.{u} R) : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of (fun n => GradedMixedCochainModels.term (graded M) 0 n)
    (fun n => GradedMixedCochainModels.differential (graded M) 0 n) (raw_square M)

def model (M : ModuleCat.{u} R) : NegativeCyclicModel (graded M) 0 where
  complex := fullComplex M
  termIso _ := Iso.refl _
  differential_eq _ := by
    simp [fullComplex, CochainComplex.of_d]

def pairMap {M N : ModuleCat.{u} R} (f : M ⟶ N) : pair M ⟶ pair N := ModuleCat.ofHom
  { toFun x := (f x.1, f x.2)
    map_add' := by intro x y; simp
    map_smul' := by intro r x; simp }

theorem tau_naturality {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    pairMap f ≫ tau N = tau M ≫ pairMap f := by
  apply ModuleCat.hom_ext
  ext x <;> simp [pairMap, tau]

def factorMap {M N : ModuleCat.{u} R} (f : M ⟶ N) : factor M ⟶ factor N :=
  CochainComplex.ofHom (fun _ => pairMap f) (fun _ => by simp [factor_d])

def mixedMap {M N : ModuleCat.{u} R} (f : M ⟶ N) : MixedMap (graded M) (graded N) where
  map _ := factorMap f
  epsilon _ _ _ _ := by
    simpa [graded, epsilon, Cochain.mk_v] using (tau_naturality f).symm

def fullMap {M N : ModuleCat.{u} R} (f : M ⟶ N) : (model M).complex ⟶ (model N).complex :=
  CochainComplex.ofHom (fun n => GradedMixedCochainModels.termMap (mixedMap f) 0 n)
    (fun n => by
      simp only [model, fullComplex, CochainComplex.of_d]
      apply ModuleCat.hom_ext
      ext x i
      cases i <;> simp [raw_apply, previous, GradedMixedCochainModels.termMap,
        mixedMap, factorMap, pairMap])

theorem fullMap_normalized {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    IsNegativeCyclicMap (mixedMap f) 0 (model M) (model N) (fullMap f) := by
  intro n
  simp [model, fullMap]

/-- This fixture is an actual coefficient diagram, not a family of unrelated complexes. -/
def gradedFunctor : ModuleCat.{u} R ⥤ GradedMixed R where
  obj := graded
  map := mixedMap
  map_id M := by
    apply MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams.mixedMap_ext
    intro w
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    ext x <;> rfl
  map_comp f g := by
    apply MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams.mixedMap_ext
    intro w
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    ext x <;> rfl

def fullFunctor : ModuleCat.{u} R ⥤ CochainComplex (ModuleCat.{u} R) ℤ where
  obj M := (model M).complex
  map := fullMap
  map_id M := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    ext x i <;> rfl
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    ext x i <;> rfl

def diagram :
    MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams.NegativeCyclicDiagram
      (gradedFunctor (R := R)) 0 where
  complex := fullFunctor
  termIso _ _ := Iso.refl _
  differential_eq _ _ := by simp [fullFunctor, model, fullComplex]
  map_eq _ _ f _ := by simp [fullFunctor, fullMap]

def everywhere (M : ModuleCat.{u} R) (m : M) : ℕ → pair M := fun _ => (m, 0)

theorem everywhere_cycle (M : ModuleCat.{u} R) (m : M) (n : ℤ) :
    ((model M).complex.d n (n + 1)) (everywhere M m) = 0 := by
  ext i
  simp [model, fullComplex, CochainComplex.of_d, raw_apply, previous, everywhere]

def incomingState (M : ModuleCat.{u} R) (m : M) : ℕ → pair M :=
  fun i => if i = 0 then (0, m) else 0

theorem incoming_read (M : ModuleCat.{u} R) (m : M) (n : ℤ) :
    (((model M).complex.d n (n + 1)) (incomingState M m) 1).1 = m := by
  simp [model, fullComplex, CochainComplex.of_d, raw_apply, previous, incomingState]

abbrev F2 := ZMod 2
abbrev polynomial := Polynomial F2
abbrev torsion : ModuleCat ℤ := ModuleCat.of ℤ polynomial
abbrev fieldPolynomial : ModuleCat F2 := ModuleCat.of F2 polynomial

theorem polynomial_nonflat : ¬ Module.Flat ℤ polynomial := by
  intro h
  letI : Module.Flat ℤ polynomial := h
  have hr : IsRegular (2 : ℤ) := by constructor <;> intro x y h <;> omega
  have hi : Function.Injective (fun x : polynomial => (2 : ℤ) • x) :=
    Module.Flat.isSMulRegular_of_isRegular hr
  have h2 : (2 : polynomial) = 0 := by change Polynomial.C (2 : F2) = 0; norm_num
  exact one_ne_zero (hi (by norm_num [zsmul_eq_mul, h2]))

def substitution : polynomial →ₐ[ℤ] polynomial :=
  (Polynomial.aeval ((Polynomial.X : polynomial) ^ 2 + Polynomial.X)).restrictScalars ℤ

def coefficient : torsion ⟶ torsion := ModuleCat.ofHom substitution.toLinearMap

theorem coefficient_not_identity : coefficient ≠ 𝟙 torsion := by
  intro h
  have hc := congrArg (fun f : torsion ⟶ torsion => (f.hom Polynomial.X).coeff 2) h
  norm_num [coefficient, substitution] at hc

end MathlibExtTest.NegativeCyclicCompletionFixture
