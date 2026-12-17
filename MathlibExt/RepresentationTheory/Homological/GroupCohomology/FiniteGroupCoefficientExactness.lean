/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Functor.EpiMono
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.H0CoefficientsAdjunction
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.AveragingClassProjection
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteGroupOrderCohomology

/-!
# **Exact original group-cohomology coefficient functors for unit group order**

Let \(G\) be finite and \(|G|\in k^\times\). The actual averaging map
\(A\to H^0(G,A)\) is split epic and natural. Thus the degree-zero functor preserves
epimorphisms; its existing coefficient adjunction supplies kernel preservation.
The native criterion for epimorphisms and kernels makes \(H^0(G,-)\) exact.
Every positive-degree functor is already the original zero-object functor.
All \(H^n(G,-)\) therefore preserve homology and coefficient short exact sequences.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Limits

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] [Fintype G]
  [Invertible (Fintype.card G : k)]

/-- **The actual averaging class projection is epic.**
Its original invariant inclusion is a section, so \(p_A:A\to H^0(G,A)\) is an epimorphism.

Source: derived here. -/
instance averagingClassProjection_epi (A : Rep.{u} k G) :
    Epi (averagingClassProjection A) := by
  have hs : ((H0Iso A).hom ≫ (shortComplexH0 A).f) ≫ averagingClassProjection A = 𝟙 _ := by
    simpa only [Category.assoc] using H0Iso_inclusion_comp_averagingClassProjection A
  haveI : Epi (((H0Iso A).hom ≫ (shortComplexH0 A).f) ≫ averagingClassProjection A) := by
    rw [hs]
    infer_instance
  exact epi_of_epi ((H0Iso A).hom ≫ (shortComplexH0 A).f) (averagingClassProjection A)

/-- **The original degree-zero cohomology preserves coefficient epimorphisms.**
The split epic natural projection from the actual underlying-module functor gives
\(H^0(G,f)\) epic whenever \(f:A\to B\) is epic.

Source: derived here. -/
instance H0Functor_preservesEpimorphisms : (functor k G 0).PreservesEpimorphisms := by
  letI : (forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).PreservesEpimorphisms :=
    { preserves := fun {A B} f hf => by
        apply (ModuleCat.epi_iff_surjective _).2
        exact (Rep.epi_iff_surjective f).1 hf }
  exact Functor.PreservesEpimorphisms.of_natTrans
    (averagingClassProjectionNatTrans (k := k) (G := G))

/-- **The actual invariants functor preserves epimorphisms for unit group order.**
The original natural chart \(H^0(G,-)\cong(-)^G\) transports epic coefficient maps.

Source: derived here. -/
instance invariantsFunctor_preservesEpimorphisms :
    (Rep.invariantsFunctor k G).PreservesEpimorphisms :=
  Functor.PreservesEpimorphisms.of_iso (H0InvariantsNatIso (k := k) (G := G))

/-- **The actual invariants functor preserves homology of coefficient short complexes.**
The native invariants right adjoint supplies kernels, and averaging supplies epimorphisms;
their native combination preserves homology with no extra exactness premise.

Source: derived here. -/
instance invariantsFunctor_preservesHomology : (Rep.invariantsFunctor k G).PreservesHomology := by
  letI : ∀ {A B : Rep.{u} k G} (f : A ⟶ B),
      PreservesLimit (parallelPair f 0) (Rep.invariantsFunctor k G) :=
    fun {_ _} f => inferInstance
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- **Every original group-cohomology coefficient functor preserves homology.**
For each \(n\ge0\), \(H^n(G,-)\) preserves kernels and cokernels of actual coefficient maps.
Degree zero uses averaging and its native right adjoint; positive degrees use the
earned original zero objects, rather than an assumed vanishing condition.

Source: derived here. -/
instance groupCohomologyFunctor_preservesHomology (n : ℕ) :
    (functor k G n).PreservesHomology := by
  letI : Invertible (Nat.card G : k) := by
    simpa only [Fintype.card_eq_nat_card] using
      (inferInstance : Invertible (Fintype.card G : k))
  cases n with
  | zero =>
      letI : ∀ {A B : Rep.{u} k G} (f : A ⟶ B),
          PreservesLimit (parallelPair f 0) (functor k G 0) :=
        fun {_ _} f => inferInstance
      exact Functor.preservesHomology_of_preservesEpis_and_kernels _
  | succ n =>
      apply Functor.preservesHomology_of_map_exact
      intro S _
      exact ShortComplex.exact_of_isZero_X₂ (isZero_succ_of_invertible_card S.X₂ n)

/-- **Every original degree maps coefficient short exact sequences to short exact sequences.**
For \(0\to A\to B\to C\to0\), the native sequence
\(0\to H^n(G,A)\to H^n(G,B)\to H^n(G,C)\to0\) is short exact for every \(n\).

Source: derived here. -/
theorem groupCohomology_shortExact (S : ShortComplex (Rep.{u} k G))
    (hS : S.ShortExact) (n : ℕ) : (S.map (functor k G n)).ShortExact := by
  letI := hS.mono_f
  letI := hS.epi_g
  letI : (functor k G n).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_of_map_exact _ (fun T hT => hT.map _)
  letI : (functor k G n).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_map_exact _ (fun T hT => hT.map _)
  exact hS.map _

/-- **Actual invariants preserve coefficient short exact sequences.**
For unit group order, \(0\to A^G\to B^G\to C^G\to0\) is short exact with the original maps.

Source: derived here. -/
theorem invariants_shortExact (S : ShortComplex (Rep.{u} k G))
    (hS : S.ShortExact) : (S.map (Rep.invariantsFunctor k G)).ShortExact := by
  letI := hS.mono_f
  letI := hS.epi_g
  exact hS.map _

end groupCohomology
