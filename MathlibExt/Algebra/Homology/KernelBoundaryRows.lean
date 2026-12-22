/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.BoundaryFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Original short-complex rows over the canonical Main boundary functor

The boundary object is the kernel of the native cycles-to-homology map.
This file supplies its induced maps, the two short-complex rows and their
naturality for every native `ComplexShape`. The outgoing row is short exact
when its two indices are the native successor and predecessor of each other.
An actual shape edge supplies both equations; a missing edge need not do so.

Applying the boundary functor in one direction of a complex of complexes
gives the kernel of the actual cycles-to-homology projection complex in the
other direction. Evaluation proves the kernel property and determines its
canonical comparison, without assuming a model isomorphism.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace HomologicalComplex.KernelBoundary

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} {c : ComplexShape I} {K L M : HomologicalComplex C c}

/-- **Canonical boundary map.** Let $\mathcal C$ be an abelian category, let $c$ be a complex shape
on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical boundary object of a
complex $K$ of shape $c$. A complex map $\varphi:K\to L$ induces $B_i(\varphi):B_i(K)\to B_i(L)$
through its maps on cycles and homology.

Source: derived here. -/
abbrev map (φ : K ⟶ L) (i : I) : K.boundaries i ⟶ L.boundaries i :=
  HomologicalComplex.boundariesMap φ i

@[reassoc (attr := simp)]
theorem map_ι (φ : K ⟶ L) (i : I) :
    map φ i ≫ kernel.ι (L.homologyπ i) =
      kernel.ι (K.homologyπ i) ≫ HomologicalComplex.cyclesMap φ i :=
  HomologicalComplex.boundariesMap_ι φ i

@[simp]
theorem map_id (K : HomologicalComplex C c) (i : I) : map (𝟙 K) i = 𝟙 _ :=
  HomologicalComplex.boundariesMap_id K i

@[reassoc]
theorem map_comp (φ : K ⟶ L) (ψ : L ⟶ M) (i : I) :
    map (φ ≫ ψ) i = map φ i ≫ map ψ i :=
  HomologicalComplex.boundariesMap_comp φ ψ i

@[simp]
theorem map_zero (K L : HomologicalComplex C c) (i : I) : map (0 : K ⟶ L) i = 0 :=
  HomologicalComplex.boundariesMap_zero K L i

theorem cyclesMap_add (φ ψ : K ⟶ L) (i : I) :
    HomologicalComplex.cyclesMap (φ + ψ) i =
      HomologicalComplex.cyclesMap φ i + HomologicalComplex.cyclesMap ψ i := by
  apply (cancel_mono (L.iCycles i)).1
  rw [HomologicalComplex.cyclesMap_i, Preadditive.add_comp,
    HomologicalComplex.cyclesMap_i, HomologicalComplex.cyclesMap_i]
  change K.iCycles i ≫ (φ.f i + ψ.f i) = _
  exact Preadditive.comp_add _ _ _

theorem map_add (φ ψ : K ⟶ L) (i : I) : map (φ + ψ) i = map φ i + map ψ i :=
  (HomologicalComplex.boundariesFunctor C c i).map_add (f := φ) (g := ψ)

variable (C c)

/-- **Canonical boundary functor.** Let $\mathcal C$ be an abelian category, let $c$ be a complex
shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical boundary object
of a complex $K$ of shape $c$. The existing boundary functor sends $K$ to $B_i(K)$ and $\varphi$
to $B_i(\varphi)$ for each degree $i$.

Source: derived here. -/
abbrev functor (i : I) : HomologicalComplex C c ⥤ C :=
  HomologicalComplex.boundariesFunctor C c i

variable {C c}

/-- **Natural inclusion of boundaries into cycles.** Let $\mathcal C$ be an abelian category, let
$c$ be a complex shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical
boundary object of a complex $K$ of shape $c$. The kernel inclusions $B_i(K)\to Z_i(K)$ form a
natural transformation from the boundary functor to the cycles functor.

Source: derived here. -/
def cyclesInclusion (i : I) : functor C c i ⟶ HomologicalComplex.cyclesFunctor C c i where
  app K := kernel.ι (K.homologyπ i)
  naturality _ _ φ := map_ι φ i

/-- **Boundary inclusion in the degree object.** Let $\mathcal C$ be an abelian category, let $c$ be
a complex shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical
boundary object of a complex $K$ of shape $c$. The composite of the kernel inclusion and the
cycle inclusion gives $\beta_i:B_i(K)\to K_i$.

Source: derived here. -/
def inclusion (K : HomologicalComplex C c) (i : I) :
    K.boundaries i ⟶ K.X i :=
  kernel.ι (K.homologyπ i) ≫ K.iCycles i

instance (K : HomologicalComplex C c) (i : I) : Mono (inclusion K i) := by
  dsimp [inclusion]
  infer_instance

@[reassoc]
theorem map_inclusion (φ : K ⟶ L) (i : I) :
    map φ i ≫ inclusion L i = inclusion K i ≫ φ.f i := by
  simp only [inclusion, Category.assoc, map_ι_assoc, HomologicalComplex.cyclesMap_i]

/-- **Differential with boundary codomain.** Let $\mathcal C$ be an abelian category, let $c$ be a
complex shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical boundary
object of a complex $K$ of shape $c$. For every $i,j$, the differential $d^K_{ij}:K_i\to K_j$
factors canonically as $K_i\xrightarrow{b_{ij}}B_j(K)\xrightarrow{\beta_j}K_j$.

Source: derived here. -/
def toBoundary (K : HomologicalComplex C c) (i j : I) : K.X i ⟶ K.boundaries j :=
  kernel.lift (K.homologyπ j) (K.toCycles i j) (K.toCycles_comp_homologyπ i j)

@[reassoc (attr := simp)]
theorem toBoundary_ι (K : HomologicalComplex C c) (i j : I) :
    toBoundary K i j ≫ kernel.ι (K.homologyπ j) = K.toCycles i j :=
  kernel.lift_ι _ _ _

@[reassoc (attr := simp)]
theorem toBoundary_inclusion (K : HomologicalComplex C c) (i j : I) :
    toBoundary K i j ≫ inclusion K j = K.d i j := by
  rw [inclusion, toBoundary_ι_assoc, HomologicalComplex.toCycles_i]

@[reassoc]
theorem iCycles_toBoundary (K : HomologicalComplex C c) (i j : I) :
    K.iCycles i ≫ toBoundary K i j = 0 := by
  apply (cancel_mono (inclusion K j)).1
  simp only [Category.assoc, toBoundary_inclusion, CategoryTheory.Limits.zero_comp]
  exact K.iCycles_d i j

@[reassoc]
theorem toBoundary_naturality (φ : K ⟶ L) (i j : I) :
    φ.f i ≫ toBoundary L i j = toBoundary K i j ≫ map φ j := by
  apply (cancel_mono (kernel.ι (L.homologyπ j))).1
  rw [Category.assoc, toBoundary_ι, Category.assoc, map_ι, ← Category.assoc, toBoundary_ι]
  apply (cancel_mono (L.iCycles j)).1
  rw [Category.assoc, HomologicalComplex.toCycles_i, Category.assoc,
    HomologicalComplex.cyclesMap_i, ← Category.assoc, HomologicalComplex.toCycles_i]
  exact φ.comm i j

/-- **Epimorphic incoming differential factor.** Let $\mathcal C$ be an abelian category, let $c$ be
a complex shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical
boundary object of a complex $K$ of shape $c$. If the native predecessor of $j$ is $i$, then
$b_{ij}:K_i\to B_j(K)$ is epic.

Source: derived here. -/
theorem toBoundary_epi (K : HomologicalComplex C c) (i j : I) (hi : c.prev j = i) :
    Epi (toBoundary K i j) := by
  let S := ShortComplex.mk (K.toCycles i j) (K.homologyπ j)
    (K.toCycles_comp_homologyπ i j)
  have hS : S.Exact := ShortComplex.exact_of_g_is_cokernel S (K.homologyIsCokernel i j hi)
  exact hS.epi_kernelLift

/-- **Boundary-cycle-homology row.** Let $\mathcal C$ be an abelian category, let $c$ be a complex
shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical boundary object
of a complex $K$ of shape $c$. The kernel inclusion and homology projection form the short
complex $B_i(K)\to Z_i(K)\to H_i(K)$.

Source: derived here. -/
def cycleRow (K : HomologicalComplex C c) (i : I) : ShortComplex C :=
  ShortComplex.mk (kernel.ι (K.homologyπ i)) (K.homologyπ i) (kernel.condition _)

theorem cycleRow_shortExact (K : HomologicalComplex C c) (i : I) :
    (cycleRow K i).ShortExact := by
  let S := cycleRow K i
  exact
    { exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel (K.homologyπ i))
      mono_f := by dsimp [S, cycleRow]; infer_instance
      epi_g := by dsimp [S, cycleRow]; infer_instance }

/-- **Cycle-term-boundary row.** Let $\mathcal C$ be an abelian category, let $c$ be a complex shape
on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical boundary object of a
complex $K$ of shape $c$. For every $i,j$, the cycle inclusion and boundary factor form the
short complex $Z_i(K)\to K_i\xrightarrow{b_{ij}}B_j(K)$.

Source: derived here. -/
def outgoingRow (K : HomologicalComplex C c) (i j : I) : ShortComplex C :=
  ShortComplex.mk (K.iCycles i) (toBoundary K i j) (iCycles_toBoundary K i j)

/-- **Short exact adjacent row.** Let $\mathcal C$ be an abelian category, let $c$ be a complex
shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical boundary object
of a complex $K$ of shape $c$. If the native successor of $i$ is $j$ and the native predecessor
of $j$ is $i$, the row $0\to Z_i(K)\to K_i\to B_j(K)\to0$ is short exact.

Source: derived here. -/
theorem outgoingRow_shortExact (K : HomologicalComplex C c) (i j : I)
    (hj : c.next i = j) (hi : c.prev j = i) : (outgoingRow K i j).ShortExact := by
  let S := outgoingRow K i j
  have hKernel : IsLimit (KernelFork.ofι S.f S.zero) := by
    dsimp only [S, outgoingRow]
    exact isKernelOfComp (inclusion K j) (K.d i j) (K.cyclesIsKernel i j hj)
      (iCycles_toBoundary K i j) (toBoundary_inclusion K i j)
  exact
    { exact := ShortComplex.exact_of_f_is_kernel S hKernel
      mono_f := by dsimp [S, outgoingRow]; infer_instance
      epi_g := toBoundary_epi K i j hi }

theorem outgoingRow_shortExact_of_rel (K : HomologicalComplex C c) (i j : I)
    (hij : c.Rel i j) : (outgoingRow K i j).ShortExact :=
  outgoingRow_shortExact K i j (c.next_eq' hij) (c.prev_eq' hij)

/-- **Map of boundary-cycle-homology rows.** Let $\mathcal C$ be an abelian category, let $c$ be a
complex shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical boundary
object of a complex $K$ of shape $c$. A complex map $\varphi:K\to L$ induces a row map with
components $B_i(\varphi)$, $Z_i(\varphi)$ and $H_i(\varphi)$.

Source: derived here. -/
def cycleRowMap (φ : K ⟶ L) (i : I) : cycleRow K i ⟶ cycleRow L i :=
  ShortComplex.homMk (map φ i) (HomologicalComplex.cyclesMap φ i)
    (HomologicalComplex.homologyMap φ i) (map_ι φ i)
    (HomologicalComplex.homologyπ_naturality φ i).symm

/-- **Map of cycle-term-boundary rows.** Let $\mathcal C$ be an abelian category, let $c$ be a
complex shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical boundary
object of a complex $K$ of shape $c$. A complex map $\varphi:K\to L$ induces a row map with
components $Z_i(\varphi)$, $\varphi_i$ and $B_j(\varphi)$ for every pair $i,j$.

Source: derived here. -/
def outgoingRowMap (φ : K ⟶ L) (i j : I) : outgoingRow K i j ⟶ outgoingRow L i j :=
  ShortComplex.homMk (HomologicalComplex.cyclesMap φ i) (φ.f i) (map φ j)
    (HomologicalComplex.cyclesMap_i φ i) (toBoundary_naturality φ i j)

variable (C c)

/-- **Functor of boundary-cycle-homology rows.** Let $\mathcal C$ be an abelian category, let $c$ be
a complex shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical
boundary object of a complex $K$ of shape $c$. For a fixed $i$, assigning the short complex
$B_i(K)\to Z_i(K)\to H_i(K)$ and its induced row maps defines a functor to short complexes in
$\mathcal C$.

Source: derived here. -/
def cycleRowFunctor (i : I) : HomologicalComplex C c ⥤ ShortComplex C where
  obj K := cycleRow K i
  map φ := cycleRowMap φ i
  map_id K := by ext <;> simp [cycleRowMap, ShortComplex.homMk]
  map_comp φ ψ := by
    ext <;> simp [cycleRowMap, ShortComplex.homMk, map_comp,
      HomologicalComplex.cyclesMap_comp, HomologicalComplex.homologyMap_comp]

/-- **Functor of cycle-term-boundary rows.** Let $\mathcal C$ be an abelian category, let $c$ be a
complex shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical boundary
object of a complex $K$ of shape $c$. For fixed $i,j$, assigning $Z_i(K)\to K_i\to B_j(K)$ and
its induced row maps defines a functor to short complexes in $\mathcal C$.

Source: derived here. -/
def outgoingRowFunctor (i j : I) : HomologicalComplex C c ⥤ ShortComplex C where
  obj K := outgoingRow K i j
  map φ := outgoingRowMap φ i j
  map_id K := by ext <;> simp [outgoingRowMap, ShortComplex.homMk]
  map_comp φ ψ := by
    ext <;> simp [outgoingRowMap, ShortComplex.homMk, map_comp,
      HomologicalComplex.cyclesMap_comp]

variable {C c} {J : Type w'} {ρ : ComplexShape J}

/-- **Homology projection in an independent complex direction.** Let $\mathcal C$ be an abelian
category, let $c$ be a complex shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for
the canonical boundary object of a complex $K$ of shape $c$. For another shape $\rho$ on $J$ and
a complex $T$ of $c$-shaped complexes with shape $\rho$, the projections $Z_i(T_j)\to H_i(T_j)$
form a map of $\rho$-shaped complexes.

Source: derived here. -/
def resolutionProjection (i : I) (T : HomologicalComplex (HomologicalComplex C c) ρ) :
    ((HomologicalComplex.cyclesFunctor C c i).mapHomologicalComplex ρ).obj T ⟶
      ((HomologicalComplex.homologyFunctor C c i).mapHomologicalComplex ρ).obj T :=
  ((HomologicalComplex.natTransHomologyπ C c i).mapHomologicalComplex ρ).app T

/-- **Boundary inclusion in an independent complex direction.** Let $\mathcal C$ be an abelian
category, let $c$ be a complex shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for
the canonical boundary object of a complex $K$ of shape $c$. For another shape $\rho$ on $J$ and
a complex $T$ of $c$-shaped complexes with shape $\rho$, the inclusions $B_i(T_j)\to Z_i(T_j)$
form a map of $\rho$-shaped complexes.

Source: derived here. -/
def resolutionInclusion (i : I) (T : HomologicalComplex (HomologicalComplex C c) ρ) :
    ((functor C c i).mapHomologicalComplex ρ).obj T ⟶
      ((HomologicalComplex.cyclesFunctor C c i).mapHomologicalComplex ρ).obj T :=
  ((cyclesInclusion (C := C) (c := c) i).mapHomologicalComplex ρ).app T

@[simp]
theorem resolutionInclusion_comp_projection
    (i : I) (T : HomologicalComplex (HomologicalComplex C c) ρ) :
    resolutionInclusion i T ≫ resolutionProjection i T = 0 := by
  ext j
  change kernel.ι ((T.X j).homologyπ i) ≫ (T.X j).homologyπ i = 0
  exact kernel.condition _

/-- **Kernel property of the boundary complex.** Let $\mathcal C$ be an abelian category, let $c$ be
a complex shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical
boundary object of a complex $K$ of shape $c$. For a complex $T$ of $c$-shaped complexes with
any independent shape $\rho$, the complex with terms $B_i(T_j)$ and their induced maps is a
kernel of the projection complex $Z_i(T)\to H_i(T)$.

Source: derived here. -/
def resolutionIsKernel (i : I) (T : HomologicalComplex (HomologicalComplex C c) ρ) :
    IsLimit (KernelFork.ofι (resolutionInclusion i T)
      (resolutionInclusion_comp_projection i T)) := by
  refine HomologicalComplex.isLimitOfEval _ _ (fun j => ?_)
  refine (KernelFork.isLimitMapConeEquiv
    (KernelFork.ofι (resolutionInclusion i T) (resolutionInclusion_comp_projection i T))
    (HomologicalComplex.eval C ρ j)).symm ?_
  change IsLimit (KernelFork.ofι (kernel.ι ((T.X j).homologyπ i))
    (kernel.condition ((T.X j).homologyπ i)))
  exact kernelIsKernel _

/-- **Boundary complex as the projection kernel.** Let $\mathcal C$ be an abelian category, let $c$
be a complex shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical
boundary object of a complex $K$ of shape $c$. For a complex $T$ of $c$-shaped complexes with
any independent shape $\rho$, evaluation gives a canonical isomorphism between the complex
$B_i(T)$ and $\ker(Z_i(T)\to H_i(T))$.

Source: derived here. -/
def resolutionKernelIso (i : I) (T : HomologicalComplex (HomologicalComplex C c) ρ) :
    ((functor C c i).mapHomologicalComplex ρ).obj T ≅ kernel (resolutionProjection i T) :=
  IsLimit.conePointUniqueUpToIso (resolutionIsKernel i T) (kernelIsKernel _)

@[reassoc (attr := simp)]
theorem resolutionKernelIso_hom_ι
    (i : I) (T : HomologicalComplex (HomologicalComplex C c) ρ) :
    (resolutionKernelIso i T).hom ≫ kernel.ι (resolutionProjection i T) =
      resolutionInclusion i T :=
  IsLimit.conePointUniqueUpToIso_hom_comp (resolutionIsKernel i T) (kernelIsKernel _)
    WalkingParallelPair.zero

@[reassoc (attr := simp)]
theorem resolutionKernelIso_inv_ι
    (i : I) (T : HomologicalComplex (HomologicalComplex C c) ρ) :
    (resolutionKernelIso i T).inv ≫ resolutionInclusion i T =
      kernel.ι (resolutionProjection i T) :=
  IsLimit.conePointUniqueUpToIso_inv_comp (resolutionIsKernel i T) (kernelIsKernel _)
    WalkingParallelPair.zero

end HomologicalComplex.KernelBoundary
