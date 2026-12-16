/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.BoundaryFunctor
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntegerHorseshoeData
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntegerRestrictionCoefficient
public import MathlibExt.Algebra.Homology.KernelBoundaryRows
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Functorial boundary rows of an integer-indexed complex

The boundary object is the existing kernel of the native cycles-to-homology
projection. Native cycles and homology maps induce its maps. These maps
make both short exact rows of `IntegerHorseshoeData` functorial and retain
the original differential factored through the outgoing boundary.

Cycles, homology and this boundary functor may then be applied as
coefficients to an independent integer resolution complex. Restriction
of that resolution to natural numbers commutes with each coefficient
functor by the identity-component comparison. No CE record, resolution
isomorphism or preservation of homology is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex.IntegerCartanEilenberg

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A B E : ChainComplex C ℤ}

/-- **Boundary map.** Let $\mathcal C$ be an abelian category and $A$ an integer-indexed chain
complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and $B_p(A)=\ker(Z_p(A)\to
H_p(A))$ for its boundary object. For a chain map $f:A\to A^{\prime}$, the boundary map
$B_p(f)$ is induced on the kernels of the cycles-to-homology square.

Source: derived here. -/
def boundaryMap (φ : A ⟶ B) (p : ℤ) : boundary A p ⟶ boundary B p :=
  HomologicalComplex.boundariesMap φ p

@[reassoc (attr := simp)]
theorem boundaryMap_ι (φ : A ⟶ B) (p : ℤ) :
    boundaryMap φ p ≫ kernel.ι (B.homologyπ p) =
      kernel.ι (A.homologyπ p) ≫ HomologicalComplex.cyclesMap φ p :=
  kernel.lift_ι _ _ _

@[simp]
theorem boundaryMap_id (A : ChainComplex C ℤ) (p : ℤ) :
    boundaryMap (𝟙 A) p = 𝟙 _ := by
  apply kernel.hom_ext
  simp only [boundaryMap_ι, HomologicalComplex.cyclesMap_id,
    Category.comp_id, Category.id_comp]

@[reassoc]
theorem boundaryMap_comp (φ : A ⟶ B) (ψ : B ⟶ E) (p : ℤ) :
    boundaryMap (φ ≫ ψ) p = boundaryMap φ p ≫ boundaryMap ψ p := by
  apply kernel.hom_ext
  simp only [Category.assoc, boundaryMap_ι, boundaryMap_ι_assoc,
    HomologicalComplex.cyclesMap_comp]

@[simp]
theorem boundaryMap_zero (A B : ChainComplex C ℤ) (p : ℤ) :
    boundaryMap (0 : A ⟶ B) p = 0 := by
  apply kernel.hom_ext
  simp only [boundaryMap_ι, HomologicalComplex.cyclesMap_zero,
    CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp]

/-- **Cycles Map add.** Let $\mathcal C$ be an abelian category and $A$ an integer-indexed chain
complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and $B_p(A)=\ker(Z_p(A)\to
H_p(A))$ for its boundary object. The cycles maps are additive: $Z_p(f+g)=Z_p(f)+Z_p(g)$.

Source: derived here. -/
theorem integerCyclesMap_add (φ ψ : A ⟶ B) (p : ℤ) :
    HomologicalComplex.cyclesMap (φ + ψ) p =
      HomologicalComplex.cyclesMap φ p + HomologicalComplex.cyclesMap ψ p := by
  apply (cancel_mono (B.iCycles p)).1
  rw [HomologicalComplex.cyclesMap_i, Preadditive.add_comp,
    HomologicalComplex.cyclesMap_i, HomologicalComplex.cyclesMap_i]
  change A.iCycles p ≫ (φ.f p + ψ.f p) = _
  exact Preadditive.comp_add _ _ _

theorem boundaryMap_add (φ ψ : A ⟶ B) (p : ℤ) :
    boundaryMap (φ + ψ) p = boundaryMap φ p + boundaryMap ψ p := by
  apply kernel.hom_ext
  simp only [boundaryMap_ι, Preadditive.add_comp,
    integerCyclesMap_add, Preadditive.comp_add]

variable (C)

/-- **Boundary functor.** Let $\mathcal C$ be an abelian category and $A$ an integer-indexed chain
complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and $B_p(A)=\ker(Z_p(A)\to
H_p(A))$ for its boundary object. The assignments $A\mapsto B_p(A)$ and $f\mapsto B_p(f)$
define an additive functor from integer chain complexes to $\mathcal C$.

Source: derived here. -/
def boundaryFunctor (p : ℤ) : ChainComplex C ℤ ⥤ C :=
  HomologicalComplex.boundariesFunctor C (.down ℤ) p

instance (p : ℤ) : (boundaryFunctor C p).Additive where
  map_add {A B} {φ ψ} := boundaryMap_add φ ψ p

variable {C}

@[simp]
theorem boundaryMap_neg (φ : A ⟶ B) (p : ℤ) :
    boundaryMap (-φ) p = -boundaryMap φ p :=
  (boundaryFunctor C p).map_neg (f := φ)

@[simp]
theorem boundaryMap_sub (φ ψ : A ⟶ B) (p : ℤ) :
    boundaryMap (φ - ψ) p = boundaryMap φ p - boundaryMap ψ p :=
  (boundaryFunctor C p).map_sub (f := φ) (g := ψ)

/-- **Boundary Inclusion.** Let $\mathcal C$ be an abelian category and $A$ an integer-indexed
chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. The inclusions $B_p(A)\to Z_p(A)$
form a natural transformation from the boundary functor to the cycles functor.

Source: derived here. -/
def boundaryInclusion (p : ℤ) :
    boundaryFunctor C p ⟶ HomologicalComplex.cyclesFunctor C (.down ℤ) p where
  app A := kernel.ι (A.homologyπ p)
  naturality _ _ φ := boundaryMap_ι φ p

/-- **To Boundary naturality.** Let $\mathcal C$ be an abelian category and $A$ an integer-indexed
chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For a chain map $f:A\to A^{\prime}$,
the differential factorization satisfies $b_p(A^{\prime})\circ f_p=B_{p-1}(f)\circ b_p(A)$.

Source: derived here. -/
@[reassoc]
theorem toBoundary_naturality (φ : A ⟶ B) (p : ℤ) :
    φ.f p ≫ toBoundary B p = toBoundary A p ≫ boundaryMap φ (p - 1) := by
  apply (cancel_mono (kernel.ι (B.homologyπ (p - 1)))).1
  rw [Category.assoc, toBoundary_kernel_ι, Category.assoc,
    boundaryMap_ι, ← Category.assoc, toBoundary_kernel_ι]
  apply (cancel_mono (B.iCycles (p - 1))).1
  rw [Category.assoc, HomologicalComplex.toCycles_i, Category.assoc,
    HomologicalComplex.cyclesMap_i, ← Category.assoc, HomologicalComplex.toCycles_i]
  exact φ.comm p (p - 1)

/-- **Outgoing Boundary.** Let $\mathcal C$ be an abelian category and $A$ an integer-indexed
chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. The maps $b_p:A_p\to B_{p-1}(A)$ form
a natural transformation from evaluation in degree $p$ to the outgoing-boundary functor.

Source: derived here. -/
def outgoingBoundary (p : ℤ) :
    HomologicalComplex.eval C (.down ℤ) p ⟶ boundaryFunctor C (p - 1) where
  app A := toBoundary A p
  naturality _ _ φ := toBoundary_naturality φ p

/-- **Boundary Cycle Homology Map.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. A chain map induces a map of the
short complexes $B_p(A)\to Z_p(A)\to H_p(A)$, with components $B_p(f)$, $Z_p(f)$ and $H_p(f)$.

Source: derived here. -/
def boundaryCycleHomologyMap (φ : A ⟶ B) (p : ℤ) :
    boundaryCycleHomology A p ⟶ boundaryCycleHomology B p :=
  ShortComplex.homMk (boundaryMap φ p) (HomologicalComplex.cyclesMap φ p)
    (HomologicalComplex.homologyMap φ p) (boundaryMap_ι φ p)
    (HomologicalComplex.homologyπ_naturality φ p).symm

/-- **Cycle Term Boundary Map.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. A chain map induces a map of
$Z_p(A)\to A_p\to B_{p-1}(A)$, with components $Z_p(f)$, $f_p$ and $B_{p-1}(f)$.

Source: derived here. -/
def cycleTermBoundaryMap (φ : A ⟶ B) (p : ℤ) :
    cycleTermBoundary A p ⟶ cycleTermBoundary B p :=
  ShortComplex.homMk (HomologicalComplex.cyclesMap φ p) (φ.f p)
    (boundaryMap φ (p - 1)) (HomologicalComplex.cyclesMap_i φ p)
    (toBoundary_naturality φ p)

variable (C)

/-- **Boundary Cycle Homology Functor.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. The short complex $B_p(A)\to
Z_p(A)\to H_p(A)$ depends functorially on $A$.

Source: derived here. -/
def boundaryCycleHomologyFunctor (p : ℤ) : ChainComplex C ℤ ⥤ ShortComplex C where
  obj A := boundaryCycleHomology A p
  map φ := boundaryCycleHomologyMap φ p
  map_id A := by
    ext <;> simp [boundaryCycleHomologyMap, ShortComplex.homMk]
  map_comp φ ψ := by
    ext <;> simp [boundaryCycleHomologyMap, ShortComplex.homMk,
      boundaryMap_comp, HomologicalComplex.cyclesMap_comp,
      HomologicalComplex.homologyMap_comp]

/-- **Cycle Term Boundary Functor.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. The short complex $Z_p(A)\to A_p\to
B_{p-1}(A)$ depends functorially on $A$.

Source: derived here. -/
def cycleTermBoundaryFunctor (p : ℤ) : ChainComplex C ℤ ⥤ ShortComplex C where
  obj A := cycleTermBoundary A p
  map φ := cycleTermBoundaryMap φ p
  map_id A := by
    ext <;> simp [cycleTermBoundaryMap, ShortComplex.homMk]
  map_comp φ ψ := by
    ext <;> simp [cycleTermBoundaryMap, ShortComplex.homMk,
      boundaryMap_comp, HomologicalComplex.cyclesMap_comp]

variable {C}

/-- **Cycles coefficient restriction comparison.** Let $\mathcal C$ be an abelian category and
$A$ an integer-indexed
chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For an independent integer resolution
complex of chain complexes, restricting its resolution degree to $\mathbb N$ commutes with
applying the cycles functor $Z_p$. The comparison has identity components.

Source: derived here. -/
def resolutionCyclesIso (p : ℤ) (K : ChainComplex (ChainComplex C ℤ) ℤ) :
    (((HomologicalComplex.cyclesFunctor C (.down ℤ) p).mapHomologicalComplex
        (.down ℤ)).obj K).restriction ComplexShape.embeddingUpNat.op ≅
      ((HomologicalComplex.cyclesFunctor C (.down ℤ) p).mapHomologicalComplex
        (.down ℕ)).obj (K.restriction ComplexShape.embeddingUpNat.op) :=
  (HomologicalComplex.IntegerResolution.downIntNatCoefficientIso
    (HomologicalComplex.cyclesFunctor C (.down ℤ) p)).app K

/-- **Homology coefficient restriction comparison.** Let $\mathcal C$ be an abelian category and
$A$ an
integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. Restriction of an independent
resolution direction commutes with applying $H_p$ in the integer complex direction, via
identity components.

Source: derived here. -/
def resolutionHomologyIso (p : ℤ) (K : ChainComplex (ChainComplex C ℤ) ℤ) :
    (((HomologicalComplex.homologyFunctor C (.down ℤ) p).mapHomologicalComplex
        (.down ℤ)).obj K).restriction ComplexShape.embeddingUpNat.op ≅
      ((HomologicalComplex.homologyFunctor C (.down ℤ) p).mapHomologicalComplex
        (.down ℕ)).obj (K.restriction ComplexShape.embeddingUpNat.op) :=
  (HomologicalComplex.IntegerResolution.downIntNatCoefficientIso
    (HomologicalComplex.homologyFunctor C (.down ℤ) p)).app K

/-- **Boundary coefficient restriction comparison.** Let $\mathcal C$ be an abelian category and
$A$ an
integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. Restriction of an independent
resolution direction commutes with applying $B_p$, via identity components.

Source: derived here. -/
def resolutionBoundaryIso (p : ℤ) (K : ChainComplex (ChainComplex C ℤ) ℤ) :
    (((boundaryFunctor C p).mapHomologicalComplex (.down ℤ)).obj K).restriction
        ComplexShape.embeddingUpNat.op ≅
      ((boundaryFunctor C p).mapHomologicalComplex (.down ℕ)).obj
        (K.restriction ComplexShape.embeddingUpNat.op) :=
  (HomologicalComplex.IntegerResolution.downIntNatCoefficientIso (boundaryFunctor C p)).app K

@[simp]
theorem resolutionCyclesIso_hom_f_zero
    (p : ℤ) (K : ChainComplex (ChainComplex C ℤ) ℤ) :
    (resolutionCyclesIso p K).hom.f 0 = 𝟙 _ := rfl

@[simp]
theorem resolutionHomologyIso_hom_f_zero
    (p : ℤ) (K : ChainComplex (ChainComplex C ℤ) ℤ) :
    (resolutionHomologyIso p K).hom.f 0 = 𝟙 _ := rfl

@[simp]
theorem resolutionBoundaryIso_hom_f_zero
    (p : ℤ) (K : ChainComplex (ChainComplex C ℤ) ℤ) :
    (resolutionBoundaryIso p K).hom.f 0 = 𝟙 _ := rfl

/-- **Boundary Resolution Projection.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For a nonnegative complex $T$ of
integer chain complexes, the maps $Z_p(T_r)\to H_p(T_r)$ form a map of nonnegative complexes.

Source: derived here. -/
def boundaryResolutionProjection (p : ℤ) (T : ChainComplex (ChainComplex C ℤ) ℕ) :
    ((HomologicalComplex.cyclesFunctor C (.down ℤ) p).mapHomologicalComplex
        (.down ℕ)).obj T ⟶
      ((HomologicalComplex.homologyFunctor C (.down ℤ) p).mapHomologicalComplex
        (.down ℕ)).obj T :=
  HomologicalComplex.KernelBoundary.resolutionProjection
    (c := .down ℤ) (ρ := .down ℕ) p T

/-- **Boundary Resolution Inclusion.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. The maps $B_p(T_r)\to Z_p(T_r)$ form
the inclusion of the boundary coefficient complex into the cycles coefficient complex.

Source: derived here. -/
def boundaryResolutionInclusion (p : ℤ) (T : ChainComplex (ChainComplex C ℤ) ℕ) :
    ((boundaryFunctor C p).mapHomologicalComplex (.down ℕ)).obj T ⟶
      ((HomologicalComplex.cyclesFunctor C (.down ℤ) p).mapHomologicalComplex
        (.down ℕ)).obj T :=
  ((boundaryInclusion (C := C) p).mapHomologicalComplex (.down ℕ)).app T

@[simp]
theorem boundaryResolutionInclusion_comp_projection
    (p : ℤ) (T : ChainComplex (ChainComplex C ℤ) ℕ) :
    boundaryResolutionInclusion p T ≫ boundaryResolutionProjection p T = 0 := by
  ext n
  change kernel.ι ((T.X n).homologyπ p) ≫ (T.X n).homologyπ p = 0
  exact kernel.condition _

/-- **Boundary Resolution Is Kernel.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. The boundary coefficient complex is
the kernel of the map of complexes $Z_p(T)\to H_p(T)$; the kernel property follows by
evaluating in each resolution degree.

Source: derived here. -/
def boundaryResolutionIsKernel
    (p : ℤ) (T : ChainComplex (ChainComplex C ℤ) ℕ) :
    IsLimit (KernelFork.ofι (boundaryResolutionInclusion p T)
      (boundaryResolutionInclusion_comp_projection p T)) := by
  refine HomologicalComplex.isLimitOfEval _ _ (fun n => ?_)
  refine (KernelFork.isLimitMapConeEquiv
    (KernelFork.ofι (boundaryResolutionInclusion p T)
      (boundaryResolutionInclusion_comp_projection p T))
    (HomologicalComplex.eval C (.down ℕ) n)).symm ?_
  change IsLimit (KernelFork.ofι (kernel.ι ((T.X n).homologyπ p))
    (kernel.condition ((T.X n).homologyπ p)))
  exact kernelIsKernel _

/-- **Boundary coefficient kernel comparison.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. The coefficient complex $B_p(T)$ is
canonically isomorphic to $\ker(Z_p(T)\to H_p(T))$ in the category of nonnegative chain
complexes.

Source: derived here. -/
def boundaryResolutionKernelIso
    (p : ℤ) (T : ChainComplex (ChainComplex C ℤ) ℕ) :
    ((boundaryFunctor C p).mapHomologicalComplex (.down ℕ)).obj T ≅
      kernel (boundaryResolutionProjection p T) :=
  HomologicalComplex.KernelBoundary.resolutionKernelIso
    (c := .down ℤ) (ρ := .down ℕ) p T

@[reassoc (attr := simp)]
theorem boundaryResolutionKernelIso_hom_ι
    (p : ℤ) (T : ChainComplex (ChainComplex C ℤ) ℕ) :
    (boundaryResolutionKernelIso p T).hom ≫ kernel.ι (boundaryResolutionProjection p T) =
      boundaryResolutionInclusion p T :=
  HomologicalComplex.KernelBoundary.resolutionKernelIso_hom_ι
    (c := .down ℤ) (ρ := .down ℕ) p T

@[reassoc (attr := simp)]
theorem boundaryResolutionKernelIso_inv_ι
    (p : ℤ) (T : ChainComplex (ChainComplex C ℤ) ℕ) :
    (boundaryResolutionKernelIso p T).inv ≫ boundaryResolutionInclusion p T =
      kernel.ι (boundaryResolutionProjection p T) :=
  HomologicalComplex.KernelBoundary.resolutionKernelIso_inv_ι
    (c := .down ℤ) (ρ := .down ℕ) p T

/-- **Boundary Resolution Kernel Iso hom f ι.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. In each resolution degree $r$, the
kernel comparison followed by the kernel inclusion is the inclusion $B_p(T_r)\to Z_p(T_r)$.

Source: derived here. -/
@[reassoc]
theorem boundaryResolutionKernelIso_hom_f_ι
    (p : ℤ) (T : ChainComplex (ChainComplex C ℤ) ℕ) (n : ℕ) :
    (boundaryResolutionKernelIso p T).hom.f n ≫
        (kernel.ι (boundaryResolutionProjection p T)).f n =
      kernel.ι ((T.X n).homologyπ p) :=
  congrArg
    (fun φ : ((boundaryFunctor C p).mapHomologicalComplex (.down ℕ)).obj T ⟶
      ((HomologicalComplex.cyclesFunctor C (.down ℤ) p).mapHomologicalComplex
        (.down ℕ)).obj T => φ.f n)
    (boundaryResolutionKernelIso_hom_ι p T)

/-- **Boundary Resolution Kernel Iso hom f zero ι.** Let $\mathcal C$ be an abelian category and
$A$ an integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology,
and $B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. In resolution degree zero, the
kernel comparison followed by inclusion is the boundary inclusion $B_p(T_0)\to Z_p(T_0)$.

Source: derived here. -/
theorem boundaryResolutionKernelIso_hom_f_zero_ι
    (p : ℤ) (T : ChainComplex (ChainComplex C ℤ) ℕ) :
    (boundaryResolutionKernelIso p T).hom.f 0 ≫
        (kernel.ι (boundaryResolutionProjection p T)).f 0 =
      kernel.ι ((T.X 0).homologyπ p) :=
  boundaryResolutionKernelIso_hom_f_ι p T 0

end HomologicalComplex.IntegerCartanEilenberg
