/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.StupidLowerStep
meta import Lean.Elab.Tactic.Omega

/-!
# Uniform K-flatness of a finite projective interval

A projective cochain complex supported between a and a+n is uniformly K-flat. Induction
removes its actual lowest module through the degreewise-split lower stupid-truncation step.
The single-column base is flat; exact total coproducts and the existing middle-term
quasi-isomorphism theorem give the inductive extension for arbitrary unbounded coefficients.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R]

/-- A degreewise-flat complex in a finite integer interval preserves all unbounded tensor
quasi-isomorphisms. The interval bound provides the finite induction, not a bound on the
coefficient complexes. -/
theorem finiteFlat_uniform_isKFlat (K : Complex R) (a : ℤ) (n : ℕ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE (a + (n : ℤ))]
    [∀ i : ℤ, Module.Flat R (K.X i)] : IsKFlat K := by
  induction n generalizing K a with
  | zero =>
      letI : K.IsStrictlyLE a := by
        simpa only [Nat.cast_zero, add_zero] using
          (inferInstance : K.IsStrictlyLE (a + ((0 : ℕ) : ℤ)))
      obtain ⟨M, ⟨e⟩⟩ := K.exists_iso_single a
      let eM := (HomologicalComplex.eval (ModuleCat.{u} R)
        (ComplexShape.up ℤ) a).mapIso e ≪≫
          HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) a M
      letI : Module.Flat R M := Module.Flat.of_linearEquiv eM.symm.toLinearEquiv
      letI : IsKFlat ((CochainComplex.singleFunctor (ModuleCat.{u} R) a).obj M) :=
        flatSingle_isKFlat M a
      exact isKFlat_of_iso e.symm
  | succ n ih =>
      let T := stupidLower K (a + 1)
      letI : T.IsStrictlyGE (a + 1) := inferInstance
      letI : T.IsStrictlyLE ((a + 1) + (n : ℤ)) := by
        have heq : (a + 1) + (n : ℤ) = a + ((n + 1 : ℕ) : ℤ) := by omega
        rw [heq]
        infer_instance
      letI : ∀ i : ℤ, Module.Flat R (T.X i) := fun i => inferInstance
      letI : IsKFlat T := ih T (a + 1)
      letI : IsKFlat ((CochainComplex.singleFunctor (ModuleCat.{u} R) a).obj (K.X a)) :=
        flatSingle_isKFlat (K.X a) a
      exact degreewiseSplit_middle_isKFlat (stupidLowerStep K a)
        (fun i => stupidLowerStepDegreeSplitting K a i)

/-- A finite-interval projective complex is uniformly K-flat by native projective flatness. -/
theorem finiteProjective_uniform_isKFlat (K : Complex R) (a : ℤ) (n : ℕ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE (a + (n : ℤ))]
    [∀ i : ℤ, Projective (K.X i)] : IsKFlat K := by
  letI : ∀ i : ℤ, Module.Flat R (K.X i) := fun i => inferInstance
  exact finiteFlat_uniform_isKFlat K a n

end ModuleCat.DerivedTensor
