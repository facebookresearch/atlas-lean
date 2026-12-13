/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.IntegralBlocks.Assembly
public import MathlibExt.Algebra.Module.PIDProjectiveSubmodule
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic

/-!
# Free integral chains split without any hypothesis on homology
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace ChainComplex.AdjacentBlocks
universe u
variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable (K : ChainComplex (ModuleCat.{u} R) ℕ) [∀ i, Module.Free R (K.X i)]

private lemma freeSubobject {M N : ModuleCat.{u} R} (f : M ⟶ N) [Mono f] [Module.Free R N] :
    Module.Free R M := by
  let _ := Module.Free.submodule_of_isPrincipalIdealRing f.hom.range
  exact Module.Free.of_equiv (LinearEquiv.ofInjective f.hom ((ModuleCat.mono_iff_injective f).mp
    inferInstance)).symm

lemma cycles_free (n : ℕ) : Module.Free R (K.cycles n) := freeSubobject (K.iCycles n)
lemma incoming_free (n : ℕ) : Module.Free R ↥(incoming (C := ModuleCat.{u} R) K n) :=
  freeSubobject (Abelian.image.ι (K.d (n + 1) n))

def termSplitting (n : ℕ) : (cyclesImageSequence K (n + 1) n).Splitting := by
  let _ := incoming_free K n
  exact cyclesImageSequenceSplitting K (n + 1) n (by simp)

/-- **Free chain complexes over a principal ideal domain are sums of two-term blocks.**
For a nonnegative chain complex of free modules over a principal ideal domain, the coproduct
of the inclusions of boundaries into cycles, supported in their adjacent degrees, is isomorphic
to the complex. The free terms may have arbitrary rank and the homology may have torsion. Thus
the construction does not split the inclusion of boundaries into cycles itself.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.2, Exercise 43(a), printed p. 159. The same proof over a principal ideal domain is
derived here, using freeness of submodules of free modules without a finite-rank assumption. -/
def decomposition : (∐ fun n => block K n) ≅ K :=
  (colimit.isColimit _).coconePointUniqueUpToIso (isCoproduct K (termSplitting K))

lemma inclusion_decomposition (n : ℕ) : Sigma.ι (block K) n ≫ (decomposition K).hom =
    leg K (termSplitting K) n :=
  (colimit.isColimit (Discrete.functor (block K))).comp_coconePointUniqueUpToIso_hom
    (isCoproduct K (termSplitting K)) (Discrete.mk n)

lemma block_splitMono (n : ℕ) : IsSplitMono (leg K (termSplitting K) n) := by
  refine ⟨⟨(decomposition K).inv ≫ Sigma.π (block K) n, ?_⟩⟩
  rw [← inclusion_decomposition, Category.assoc, Iso.hom_inv_id_assoc, Sigma.ι_π_eq_id]

end ChainComplex.AdjacentBlocks
