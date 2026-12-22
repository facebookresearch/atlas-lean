/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ConcreteCokernelNaturality
public import Mathlib.Data.ZMod.Basic

/-!
# Integer multiples and actual modular coefficient cokernels

The ordinary integer cast is proved to be a cokernel of multiplication by n.
Its factor maps therefore have the original modular coefficients as targets,
with projection laws earned from the native cofork. The case n = 0 remains
the identity quotient; no positive modulus is needed for this module API.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

/-- Multiplication by n on the actual integer coefficient module. -/
def integerMultiple (n : ℕ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := n • 𝟙 _

@[simp]
lemma integerMultiple_apply (n : ℕ) (x : ℤ) : (integerMultiple n).hom x = (n : ℤ) * x := by
  simp only [integerMultiple, ModuleCat.hom_nsmul, ModuleCat.hom_id,
    LinearMap.smul_apply, LinearMap.id_apply, nsmul_eq_mul]

/-- The native integer cast, regarded as an actual coefficient morphism. -/
def integerModuloProjection (n : ℕ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod n) :=
  ModuleCat.ofHom (Int.castAddHom (ZMod n)).toIntLinearMap

@[simp]
lemma integerModuloProjection_apply (n : ℕ) (x : ℤ) :
    (integerModuloProjection n).hom x = (x : ZMod n) := rfl

lemma integerModulo_exact (n : ℕ) :
    Function.Exact (integerMultiple n).hom (integerModuloProjection n).hom := by
  intro x
  change (x : ZMod n) = 0 ↔ ∃ y : ℤ, (integerMultiple n).hom y = x
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, by simpa only [integerMultiple_apply] using hy.symm⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, by simpa only [integerMultiple_apply] using hy.symm⟩

lemma integerModulo_surjective (n : ℕ) :
    Function.Surjective (integerModuloProjection n).hom := by
  intro x
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective x
  exact ⟨a, ha⟩

/-- The original ZMod target is a native cokernel cofork. -/
def integerModuloCofork (n : ℕ) : CokernelCofork (integerMultiple n) :=
  CokernelCofork.ofπ (integerModuloProjection n) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (integerModulo_exact n).apply_apply_eq_zero x)

def integerModuloIsColimit (n : ℕ) : IsColimit (integerModuloCofork n) :=
  ModuleCat.isColimitCokernelCofork (integerMultiple n) (integerModuloProjection n)
    (integerModulo_exact n) (integerModulo_surjective n)

/-- The concrete range quotient agrees with the actual modular coefficient. -/
def integerModuloConcreteIso (n : ℕ) :
    (ModuleCat.cokernelCocone (integerMultiple n)).pt ≅ ModuleCat.of ℤ (ZMod n) :=
  (ModuleCat.cokernelIsColimit (integerMultiple n)).coconePointUniqueUpToIso
    (integerModuloIsColimit n)

@[reassoc]
lemma integerModuloConcreteIso_π (n : ℕ) :
    (ModuleCat.cokernelCocone (integerMultiple n)).π ≫
      (integerModuloConcreteIso n).hom = integerModuloProjection n :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (ModuleCat.cokernelIsColimit (integerMultiple n)) (integerModuloIsColimit n)
      WalkingParallelPair.one

/-- A coefficient homomorphism killed by n factors through the actual ZMod module. -/
def integerModuloDesc (n : ℕ) {M : ModuleCat ℤ}
    (f : ModuleCat.of ℤ ℤ ⟶ M) (hf : integerMultiple n ≫ f = 0) :
    ModuleCat.of ℤ (ZMod n) ⟶ M :=
  (integerModuloIsColimit n).desc (CokernelCofork.ofπ f hf)

@[reassoc]
lemma integerModuloDesc_π (n : ℕ) {M : ModuleCat ℤ}
    (f : ModuleCat.of ℤ ℤ ⟶ M) (hf : integerMultiple n ≫ f = 0) :
    integerModuloProjection n ≫ integerModuloDesc n f hf = f :=
  (integerModuloIsColimit n).fac (CokernelCofork.ofπ f hf) WalkingParallelPair.one

@[simp]
lemma integerModuloDesc_intCast (n : ℕ) {M : ModuleCat ℤ}
    (f : ModuleCat.of ℤ ℤ ⟶ M) (hf : integerMultiple n ≫ f = 0) (a : ℤ) :
    (integerModuloDesc n f hf).hom (a : ZMod n) = f.hom a := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
    integerModuloProjection_apply] using
      congrArg (fun g : ModuleCat.of ℤ ℤ ⟶ M => g.hom a) (integerModuloDesc_π n f hf)

end ModuleCat
