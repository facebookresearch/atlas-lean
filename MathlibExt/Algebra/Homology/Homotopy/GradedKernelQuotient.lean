/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Quotient complexes from differential-stable kernels

Let \(C\) be abelian, \(K\) a homological complex of shape \(c\), and \(\pi_i:K_i\to Z_i\) maps to a graded family
of objects. Suppose \(\ker(\pi_i)\hookrightarrow K_i\xrightarrow{d_{ij}}K_j\xrightarrow{\pi_j}Z_j\) is zero for
every pair of indices. The kernels then form a complex with an inclusion into \(K\), and its cokernel is a quotient
complex.

A chain map carrying these kernels into a second such family induces maps of the kernel and quotient complexes.
Evaluation identifies each quotient term with the cokernel of its degreewise kernel inclusion. The family \(Z_i\)
itself need not carry a differential.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}
  (K : HomologicalComplex C c) (Z : ι → C) (π : ∀ i, K.X i ⟶ Z i)
  (closed : ∀ i j, (kernel.ι (π i) ≫ K.d i j) ≫ π j = 0)

/--
The degreewise kernels \(\ker\pi_i\), with the differentials determined by their inclusions into \(K_i\), form a
homological complex.
-/
def gradedKernelComplex : HomologicalComplex C c where
  X i := kernel (π i)
  d i j := kernel.lift (π j) (kernel.ι (π i) ≫ K.d i j) (closed i j)
  shape i j hij := by
    apply (cancel_mono (kernel.ι (π j))).1
    rw [kernel.lift_ι, K.shape i j hij, comp_zero, zero_comp]
  d_comp_d' i j k _ _ := by
    apply (cancel_mono (kernel.ι (π k))).1
    rw [Category.assoc, kernel.lift_ι, ← Category.assoc, kernel.lift_ι,
      Category.assoc, K.d_comp_d, comp_zero, zero_comp]

@[reassoc]
theorem gradedKernelComplex_d_ι (i j : ι) :
    (gradedKernelComplex K Z π closed).d i j ≫ kernel.ι (π j) =
      kernel.ι (π i) ≫ K.d i j := kernel.lift_ι _ _ _

/--
The degreewise kernel inclusions define a chain map from the kernel complex to \(K\).
-/
def gradedKernelInclusion : gradedKernelComplex K Z π closed ⟶ K where
  f i := kernel.ι (π i)
  comm' i j _ := (gradedKernelComplex_d_ι K Z π closed i j).symm

instance gradedKernelInclusion_mono : Mono (gradedKernelInclusion K Z π closed) := by
  apply Preadditive.mono_of_cancel_zero
  intro A f hf
  apply Hom.ext
  funext i
  change f.f i = 0
  apply (cancel_mono (kernel.ι (π i))).1
  rw [zero_comp]
  simpa only [comp_f, zero_f, gradedKernelInclusion] using
    congrArg (fun g => g.f i) hf

/--
The quotient complex is the cokernel of the differential-stable kernel inclusion into \(K\).
-/
def gradedKernelQuotient : HomologicalComplex C c :=
  cokernel (gradedKernelInclusion K Z π closed)

/--
The cokernel projection gives the chain map from \(K\) to its quotient complex.
-/
def gradedKernelQuotientProjection : K ⟶ gradedKernelQuotient K Z π closed :=
  cokernel.π (gradedKernelInclusion K Z π closed)

/--
Evaluation in degree \(i\) identifies the quotient term with \(\operatorname{coker}(\ker\pi_i\hookrightarrow
K_i)\).
-/
def gradedKernelQuotientXIso (i : ι) :
    (gradedKernelQuotient K Z π closed).X i ≅ cokernel (kernel.ι (π i)) :=
  PreservesCokernel.iso (eval C c i) (gradedKernelInclusion K Z π closed)

@[reassoc]
theorem gradedKernelQuotientProjection_f_XIso (i : ι) :
    (gradedKernelQuotientProjection K Z π closed).f i ≫
        (gradedKernelQuotientXIso K Z π closed i).hom =
      cokernel.π (kernel.ι (π i)) :=
  PreservesCokernel.π_iso_hom (eval C c i) (gradedKernelInclusion K Z π closed)

section Maps

variable {L : HomologicalComplex C c} (W : ι → C) (ρ : ∀ i, L.X i ⟶ W i)
  (closed' : ∀ i j, (kernel.ι (ρ i) ≫ L.d i j) ≫ ρ j = 0)
  (f : K ⟶ L) (hf : ∀ i, (kernel.ι (π i) ≫ f.f i) ≫ ρ i = 0)

/--
A chain map \(f:K\to L\) carrying \(\ker\pi_i\) into \(\ker\rho_i\) induces the corresponding chain map between the
kernel complexes.
-/
def gradedKernelComplexMap : gradedKernelComplex K Z π closed ⟶
    gradedKernelComplex L W ρ closed' where
  f i := kernel.lift (ρ i) (kernel.ι (π i) ≫ f.f i) (hf i)
  comm' i j _ := by
    apply (cancel_mono (kernel.ι (ρ j))).1
    change
      (kernel.lift (ρ i) (kernel.ι (π i) ≫ f.f i) (hf i) ≫
        (gradedKernelComplex L W ρ closed').d i j) ≫ kernel.ι (ρ j) =
      ((gradedKernelComplex K Z π closed).d i j ≫
        kernel.lift (ρ j) (kernel.ι (π j) ≫ f.f j) (hf j)) ≫ kernel.ι (ρ j)
    simp only [Category.assoc, gradedKernelComplex_d_ι, gradedKernelComplex_d_ι_assoc,
      kernel.lift_ι, kernel.lift_ι_assoc, f.comm]

@[reassoc]
theorem gradedKernelComplexMap_inclusion :
    gradedKernelComplexMap K Z π closed W ρ closed' f hf ≫
        gradedKernelInclusion L W ρ closed' =
      gradedKernelInclusion K Z π closed ≫ f := by
  apply Hom.ext
  funext i
  change kernel.lift (ρ i) (kernel.ι (π i) ≫ f.f i) (hf i) ≫ kernel.ι (ρ i) =
    kernel.ι (π i) ≫ f.f i
  exact kernel.lift_ι _ _ _

/--
The square formed by the kernel inclusions and \(f\) induces a map between their cokernel complexes.
-/
def gradedKernelQuotientMap : gradedKernelQuotient K Z π closed ⟶
    gradedKernelQuotient L W ρ closed' :=
  cokernel.map (gradedKernelInclusion K Z π closed) (gradedKernelInclusion L W ρ closed')
    (gradedKernelComplexMap K Z π closed W ρ closed' f hf) f
    (gradedKernelComplexMap_inclusion K Z π closed W ρ closed' f hf).symm

@[reassoc]
theorem gradedKernelQuotientMap_projection :
    gradedKernelQuotientProjection K Z π closed ≫
        gradedKernelQuotientMap K Z π closed W ρ closed' f hf =
      f ≫ gradedKernelQuotientProjection L W ρ closed' :=
  cokernel.π_desc _ _ _

end Maps

end HomologicalComplex
