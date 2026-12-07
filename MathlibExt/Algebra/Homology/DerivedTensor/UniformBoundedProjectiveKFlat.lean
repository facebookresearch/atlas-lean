/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.FiniteProjectiveKFlat
public import MathlibExt.Algebra.Homology.DerivedTensor.StupidLowerColimit
public import MathlibExt.Algebra.Homology.DerivedTensor.TensorSequentialColimits
meta import Lean.Elab.Tactic.Omega

/-!
# Uniform K-flatness of bounded-above projective complexes

A bounded-above projective integer cochain complex K is the actual sequential colimit of its
native lower stupid truncations. The stage with lower bound d-n has support in the finite
interval [d-n,d], so its K-flatness is proved by the actual degreewise-split column induction.
Native module AB4 makes infinite total coproducts exact; AB5 makes sequential homology
colimits exact. The exhaustive truncation cocone proves the required convergence.

Consequently both actual tensor actions of K preserve every quasi-isomorphism between
arbitrary unbounded integer coefficient complexes. Only bounded-above support and actual
term projectivity are hypotheses. There is no global replacement-functor or output K-flatness
premise, and the coefficient complexes are not assumed bounded, flat or projective.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R]

/-- Every actual lower stage of a bounded-above degreewise-flat complex is uniformly
K-flat; the fixed factor has the genuine finite support interval [d-n,d]. -/
theorem stupidLowerFlatStage_uniform_isKFlat (K : Complex R) (d : ℤ)
    [K.IsStrictlyLE d] [∀ i : ℤ, Module.Flat R (K.X i)] (n : ℕ) :
    IsKFlat ((stupidLowerDiagram K d).obj n) := by
  let T := stupidLower K (d - (n : ℤ))
  letI : T.IsStrictlyGE (d - (n : ℤ)) := inferInstance
  letI : T.IsStrictlyLE ((d - (n : ℤ)) + (n : ℤ)) := by
    rw [sub_add_cancel]
    infer_instance
  letI : ∀ i : ℤ, Module.Flat R (T.X i) := fun i => inferInstance
  exact finiteFlat_uniform_isKFlat T (d - (n : ℤ)) n

/-- A bounded-above degreewise-flat complex is uniformly K-flat, with no bound or
flatness requirement on either moving coefficient complex. Exact total coproducts and
sequential homology colimits provide the actual convergence. -/
theorem boundedFlat_uniform_isKFlat (K : Complex R) (d : ℤ)
    [K.IsStrictlyLE d] [∀ i : ℤ, Module.Flat R (K.X i)] : IsKFlat K := by
  let F := stupidLowerDiagram K d
  letI : IsKFlat (colimit F) := sequentialColimit_isKFlat F
    (fun n => stupidLowerFlatStage_uniform_isKFlat K d n)
  exact isKFlat_of_iso (stupidLowerColimitIso K d)

/-- Each native lower-truncation stage of a bounded-above projective complex is uniformly
K-flat. Its support interval has the actual finite length n. -/
theorem stupidLowerStage_uniform_isKFlat (K : Complex R) (d : ℤ)
    [K.IsStrictlyLE d] [∀ i : ℤ, Projective (K.X i)] (n : ℕ) :
    IsKFlat ((stupidLowerDiagram K d).obj n) := by
  let T := stupidLower K (d - (n : ℤ))
  letI : T.IsStrictlyGE (d - (n : ℤ)) := inferInstance
  letI : T.IsStrictlyLE ((d - (n : ℤ)) + (n : ℤ)) := by
    have h : (d - (n : ℤ)) + (n : ℤ) = d := sub_add_cancel _ _
    rw [h]
    infer_instance
  letI : ∀ i : ℤ, Projective (T.X i) := fun i => inferInstance
  exact finiteProjective_uniform_isKFlat T (d - (n : ℤ)) n

/-- A bounded-above actual complex of projective modules is uniformly K-flat against
arbitrary unbounded coefficient complexes. The proof earns the full existing two-sided
K-flat predicate through actual finite stages and an exact exhaustive sequential colimit. -/
theorem boundedProjective_uniform_isKFlat (K : Complex R) (d : ℤ)
    [K.IsStrictlyLE d] [∀ i : ℤ, Projective (K.X i)] : IsKFlat K := by
  letI : ∀ i : ℤ, Module.Flat R (K.X i) := fun i => inferInstance
  exact boundedFlat_uniform_isKFlat K d


/-- The full left tensor action preserves every actual QI of unbounded coefficient complexes. -/
theorem boundedProjective_tensorLeft_quasiIso (K : Complex R) (d : ℤ)
    [K.IsStrictlyLE d] [∀ i : ℤ, Projective (K.X i)]
    {L L' : Complex R} (f : L ⟶ L') [QuasiIso f] : QuasiIso (K ◁ f) := by
  letI := boundedProjective_uniform_isKFlat K d
  infer_instance

/-- The full right tensor action also preserves every actual unbounded coefficient QI,
using the existing signed Koszul tensor braiding. -/
theorem boundedProjective_tensorRight_quasiIso (K : Complex R) (d : ℤ)
    [K.IsStrictlyLE d] [∀ i : ℤ, Projective (K.X i)]
    {L L' : Complex R} (f : L ⟶ L') [QuasiIso f] : QuasiIso (f ▷ K) := by
  letI := boundedProjective_uniform_isKFlat K d
  infer_instance

/-- Every actual nonnegative projective complex becomes uniformly K-flat after native
degree-negation extension, with arbitrary unbounded coefficient complexes on either side. -/
theorem extendProjective_uniform_isKFlat
    (K : ChainComplex (ModuleCat.{u} R) ℕ) [∀ n : ℕ, Projective (K.X n)] :
    IsKFlat (K.extend ComplexShape.embeddingDownNat) :=
  boundedProjective_uniform_isKFlat _ 0

end ModuleCat.DerivedTensor
