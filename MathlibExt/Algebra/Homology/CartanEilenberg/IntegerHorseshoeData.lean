/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import MathlibExt.Algebra.Homology.ProjectiveResolutionNormalization
public import MathlibExt.CategoryTheory.Abelian.Projective.Horseshoe
import Mathlib.Tactic

/-!
# Integer-indexed Cartan--Eilenberg horseshoe data

The original complex is indexed by all integers. Its actual boundaries are
the kernel of the native cycles-to-homology projection. The two native
short exact rows supply the existing horseshoe engine, with zero-normalized
projective resolutions of boundaries and homology. No CE record or total
comparison is assumed.

The existing nonnegative Cartan--Eilenberg implementation supplies the
horseshoe pattern. This file keeps that engine and removes the restriction
on the original complex index; resolution indices remain natural numbers.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex.IntegerCartanEilenberg

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **Kernel boundary.** Let $\mathcal C$ be an abelian category and $A$ an integer-indexed chain
complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and $B_p(A)=\ker(Z_p(A)\to
H_p(A))$ for its boundary object. For chosen projective resolutions of $B_p(A)$ and $H_p(A)$,
the two horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. Let
$Q_{p,r}$ be the integer extension in resolution degree $r$, and let $u_p:Q_{p,0}\to A_p$ be
its augmentation. The boundary object is $B_p(A)=\ker(Z_p(A)\xrightarrow{\pi_p}H_p(A))$.

Source: derived here. -/
abbrev boundary (A : ChainComplex C ℤ) (p : ℤ) : C :=
  kernel (A.homologyπ p)

/-- **Boundary Cycle Homology.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. The maps $B_p(A)\to Z_p(A)\to H_p(A)$ form the
boundary-cycle-homology short complex.

Source: derived here. -/
def boundaryCycleHomology (A : ChainComplex C ℤ) (p : ℤ) : ShortComplex C :=
  ShortComplex.mk (kernel.ι (A.homologyπ p)) (A.homologyπ p)
    (kernel.condition (A.homologyπ p))

/-- **Boundary Cycle Homology short Exact.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. The sequence $0\to B_p(A)\to Z_p(A)\to H_p(A)\to0$
is exact.

Source: derived here. -/
theorem boundaryCycleHomology_shortExact (A : ChainComplex C ℤ) (p : ℤ) :
    (boundaryCycleHomology A p).ShortExact := by
  let S := boundaryCycleHomology A p
  exact
    { exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel (A.homologyπ p))
      mono_f := by dsimp [S, boundaryCycleHomology]; infer_instance
      epi_g := by dsimp [S, boundaryCycleHomology]; infer_instance }

/-- **To Boundary.** Let $\mathcal C$ be an abelian category and $A$ an integer-indexed chain
complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and $B_p(A)=\ker(Z_p(A)\to
H_p(A))$ for its boundary object. For chosen projective resolutions of $B_p(A)$ and $H_p(A)$,
the two horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. Let
$Q_{p,r}$ be the integer extension in resolution degree $r$, and let $u_p:Q_{p,0}\to A_p$ be
its augmentation. The differential $d_p:A_p\to A_{p-1}$ factors through $b_p:A_p\to
B_{p-1}(A)$; its composite with $B_{p-1}(A)\to A_{p-1}$ is $d_p$.

Source: derived here. -/
def toBoundary (A : ChainComplex C ℤ) (p : ℤ) : A.X p ⟶ boundary A (p - 1) :=
  kernel.lift (A.homologyπ (p - 1)) (A.toCycles p (p - 1))
    (A.toCycles_comp_homologyπ p (p - 1))

@[reassoc (attr := simp)]
theorem toBoundary_kernel_ι (A : ChainComplex C ℤ) (p : ℤ) :
    toBoundary A p ≫ kernel.ι (A.homologyπ (p - 1)) = A.toCycles p (p - 1) :=
  kernel.lift_ι _ _ _

@[reassoc (attr := simp)]
theorem toBoundary_original_d (A : ChainComplex C ℤ) (p : ℤ) :
    toBoundary A p ≫ kernel.ι (A.homologyπ (p - 1)) ≫ A.iCycles (p - 1) =
      A.d p (p - 1) := by
  rw [toBoundary_kernel_ι_assoc, A.toCycles_i]

instance (A : ChainComplex C ℤ) (p : ℤ) : Epi (toBoundary A p) := by
  let S := ShortComplex.mk (A.toCycles p (p - 1)) (A.homologyπ (p - 1))
    (A.toCycles_comp_homologyπ p (p - 1))
  have hS : S.Exact := ShortComplex.exact_of_g_is_cokernel S
    (A.homologyIsCokernel p (p - 1) (by simp))
  exact hS.epi_kernelLift

private theorem iCycles_toBoundary (A : ChainComplex C ℤ) (p : ℤ) :
    A.iCycles p ≫ toBoundary A p = 0 := by
  apply (cancel_mono (kernel.ι (A.homologyπ (p - 1)) ≫ A.iCycles (p - 1))).1
  simp only [Category.assoc, toBoundary_original_d, comp_zero, zero_comp]
  exact A.iCycles_d p (p - 1)

/-- **Cycle Term Boundary.** Let $\mathcal C$ be an abelian category and $A$ an integer-indexed
chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. The maps $Z_p(A)\to A_p\xrightarrow{b_p}B_{p-1}(A)$
form the cycle-term-boundary short complex.

Source: derived here. -/
def cycleTermBoundary (A : ChainComplex C ℤ) (p : ℤ) : ShortComplex C :=
  ShortComplex.mk (A.iCycles p) (toBoundary A p) (by exact iCycles_toBoundary A p)

/-- **Cycle Term Boundary short Exact.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. The sequence $0\to Z_p(A)\to A_p\to B_{p-1}(A)\to0$
is exact for every $p\in\mathbb Z$.

Source: derived here. -/
theorem cycleTermBoundary_shortExact (A : ChainComplex C ℤ) (p : ℤ) :
    (cycleTermBoundary A p).ShortExact := by
  let S := cycleTermBoundary A p
  have hKernel : IsLimit (KernelFork.ofι S.f S.zero) := by
    dsimp only [S, cycleTermBoundary]
    exact isKernelOfComp
      (kernel.ι (A.homologyπ (p - 1)) ≫ A.iCycles (p - 1))
      (A.d p (p - 1)) (A.cyclesIsKernel p (p - 1)
        ((ComplexShape.down ℤ).next_eq' (by change (p - 1) + 1 = p; omega)))
      (iCycles_toBoundary A p) (toBoundary_original_d A p)
  exact
    { exact := ShortComplex.exact_of_f_is_kernel S hKernel
      mono_f := by dsimp [S, cycleTermBoundary]; infer_instance
      epi_g := by dsimp [S, cycleTermBoundary]; infer_instance }

/-- **Two projective horseshoes.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. Choose projective resolutions of all $B_p(A)$ and
$H_p(A)$. A first horseshoe resolves $Z_p(A)$, and a second resolves $A_p$, with endpoint
coordinate specifications for both constructions.

Source: derived here. -/
structure Data (A : ChainComplex C ℤ) where
  boundaryResolution (p : ℤ) : ProjectiveResolution (boundary A p)
  homologyResolution (p : ℤ) : ProjectiveResolution (A.homology p)
  cycleHorseshoe (p : ℤ) : ProjectiveResolution.HorseshoeData
    (boundaryCycleHomology_shortExact A p) (boundaryResolution p) (homologyResolution p)
  cycleSpec (p : ℤ) : (cycleHorseshoe p).Spec
  termHorseshoe (p : ℤ) : ProjectiveResolution.HorseshoeData
    (cycleTermBoundary_shortExact A p) (cycleHorseshoe p).middle (boundaryResolution (p - 1))
  termSpec (p : ℤ) : (termHorseshoe p).Spec

namespace Data

variable {A : ChainComplex C ℤ} (P : Data A)

/-- **Cycle Resolution.** Let $\mathcal C$ be an abelian category and $A$ an integer-indexed chain
complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and $B_p(A)=\ker(Z_p(A)\to
H_p(A))$ for its boundary object. For chosen projective resolutions of $B_p(A)$ and $H_p(A)$,
the two horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. Let
$Q_{p,r}$ be the integer extension in resolution degree $r$, and let $u_p:Q_{p,0}\to A_p$ be
its augmentation. The middle resolution in the boundary-cycle-homology horseshoe is the
projective resolution $S_p\to Z_p(A)$.

Source: derived here. -/
abbrev cycleResolution (p : ℤ) : ProjectiveResolution (A.cycles p) :=
  (P.cycleHorseshoe p).middle

/-- **Term Resolution.** Let $\mathcal C$ be an abelian category and $A$ an integer-indexed chain
complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and $B_p(A)=\ker(Z_p(A)\to
H_p(A))$ for its boundary object. For chosen projective resolutions of $B_p(A)$ and $H_p(A)$,
the two horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. Let
$Q_{p,r}$ be the integer extension in resolution degree $r$, and let $u_p:Q_{p,0}\to A_p$ be
its augmentation. The middle resolution in the cycle-term-boundary horseshoe is the projective
resolution $R_p\to A_p$.

Source: derived here. -/
abbrev termResolution (p : ℤ) : ProjectiveResolution (A.X p) :=
  (P.termHorseshoe p).middle

/-- **Projective horseshoes from endpoint resolutions.** Let $\mathcal C$ be an abelian category
and $A$ an integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and
homology, and $B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective
resolutions of $B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a
term resolution $R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$,
and let $u_p:Q_{p,0}\to A_p$ be its augmentation. From the supplied projective resolutions of
$B_p(A)$ and $H_p(A)$, the horseshoe construction provides $S_p$ and $R_p$, together with the
maps and coordinate specifications in both short exact rows.

Source: derived here. -/
def ofResolutions (A : ChainComplex C ℤ)
    (PB : ∀ p : ℤ, ProjectiveResolution (boundary A p))
    (PH : ∀ p : ℤ, ProjectiveResolution (A.homology p)) : Data A := by
  let HC (p : ℤ) :=
    (ProjectiveResolution.horseshoe_spec_nonempty
      (boundaryCycleHomology_shortExact A p) (PB p) (PH p)).some
  let HT (p : ℤ) :=
    (ProjectiveResolution.horseshoe_spec_nonempty
      (cycleTermBoundary_shortExact A p) (HC p).1.middle (PB (p - 1))).some
  exact
    { boundaryResolution := PB
      homologyResolution := PH
      cycleHorseshoe := fun p => (HC p).1
      cycleSpec := fun p => (HC p).2
      termHorseshoe := fun p => (HT p).1
      termSpec := fun p => (HT p).2 }

/-- **Zero-normalized projective horseshoes.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. Assume every object of $\mathcal C$ admits a
projective resolution. Choose resolutions of $B_p(A)$ and $H_p(A)$ that have zero terms
whenever the resolved object is zero, and form the two horseshoes from these choices.

Source: derived here. -/
def ofNormalized [HasProjectiveResolutions C] (A : ChainComplex C ℤ) : Data A :=
  ofResolutions A
    (fun p => (CategoryTheory.projectiveResolution (boundary A p)).zeroNormalized)
    (fun p => (CategoryTheory.projectiveResolution (A.homology p)).zeroNormalized)

/-- **Of Normalized term Resolution X is Zero.** Let $\mathcal C$ be an abelian category and $A$
an integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. For the zero-normalized choices, $A_p=0$ implies
$R_{p,r}=0$ for every $r\in\mathbb N$.

Source: derived here. -/
theorem ofNormalized_termResolution_X_isZero [HasProjectiveResolutions C]
    (A : ChainComplex C ℤ) (p : ℤ) (r : ℕ) (hX : IsZero (A.X p)) :
    IsZero (((ofNormalized A).termResolution p).complex.X r) := by
  let P := ofNormalized A
  have hZ : IsZero (A.cycles p) := IsZero.of_mono (A.iCycles p) hX
  have hB : IsZero (boundary A p) := IsZero.of_mono (kernel.ι (A.homologyπ p)) hZ
  have hH : IsZero (A.homology p) := IsZero.of_epi (A.homologyπ p) hZ
  have hPrev : IsZero (boundary A (p - 1)) := IsZero.of_epi (toBoundary A p) hX
  have hPB : IsZero ((P.boundaryResolution p).complex.X r) := by
    change IsZero ((CategoryTheory.projectiveResolution (boundary A p)).zeroNormalized.complex.X r)
    exact (CategoryTheory.projectiveResolution (boundary A p)).zeroNormalized_complex_X_isZero hB r
  have hPH : IsZero ((P.homologyResolution p).complex.X r) := by
    change IsZero ((CategoryTheory.projectiveResolution (A.homology p)).zeroNormalized.complex.X r)
    exact (CategoryTheory.projectiveResolution (A.homology p)).zeroNormalized_complex_X_isZero hH r
  have hPBPrev : IsZero ((P.boundaryResolution (p - 1)).complex.X r) := by
    change IsZero ((CategoryTheory.projectiveResolution (boundary A (p - 1))).zeroNormalized.complex.X r)
    exact (CategoryTheory.projectiveResolution (boundary A (p - 1))).zeroNormalized_complex_X_isZero
      hPrev r
  have hCycles : IsZero ((P.cycleResolution p).complex.X r) := by
    apply (Iso.isZero_iff ((P.cycleSpec p).middleXIso r)).2
    rw [biprod_isZero_iff]
    exact ⟨hPB, hPH⟩
  apply (Iso.isZero_iff ((P.termSpec p).middleXIso r)).2
  rw [biprod_isZero_iff]
  exact ⟨hCycles, hPBPrev⟩

/-- **Boundary Complex Iso.** Let $\mathcal C$ be an abelian category and $A$ an integer-indexed
chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. An equality $i=j$ induces the transport isomorphism
between the chosen boundary resolution complexes at $i$ and $j$.

Source: derived here. -/
def boundaryComplexIso (i j : ℤ) (h : i = j) :
    (P.boundaryResolution i).complex ≅ (P.boundaryResolution j).complex :=
  eqToIso (congrArg (fun p => (P.boundaryResolution p).complex) h)

@[reassoc]
theorem boundaryComplexIso_hom_π (i j : ℤ) (h : i = j) :
    (P.boundaryComplexIso i j h).hom ≫ (P.boundaryResolution j).π =
      (P.boundaryResolution i).π ≫
        (ChainComplex.single₀ C).map (eqToHom (congrArg (boundary A) h)) := by
  cases h
  simp [boundaryComplexIso]

/-- **Term Differential.** Let $\mathcal C$ be an abelian category and $A$ an integer-indexed
chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. The lifted differential $R_{p+1}\to R_p$ is the
composite of the second horseshoe projection to the boundary resolution, index transport, the
first horseshoe inclusion to $S_p$, and the second inclusion to $R_p$.

Source: derived here. -/
def termDifferential (p : ℤ) :
    (P.termResolution (p + 1)).complex ⟶ (P.termResolution p).complex :=
  (P.termHorseshoe (p + 1)).p ≫
    (P.boundaryComplexIso ((p + 1) - 1) p (by omega)).hom ≫
      (P.cycleHorseshoe p).i ≫ (P.termHorseshoe p).i

theorem termDifferential_comp (p : ℤ) :
    P.termDifferential (p + 1) ≫ P.termDifferential p = 0 := by
  simp only [termDifferential, Category.assoc]
  rw [← Category.assoc (P.termHorseshoe (p + 1)).i]
  rw [(P.termHorseshoe (p + 1)).zero]
  simp

private theorem original_d_cast (p : ℤ) (h : (p + 1) - 1 = p) :
    toBoundary A (p + 1) ≫ eqToHom (congrArg (boundary A) h) ≫
      kernel.ι (A.homologyπ p) ≫ A.iCycles p = A.d (p + 1) p := by
  simpa only [h, eqToHom_refl, Category.id_comp, Category.comp_id] using
    (toBoundary_original_d A (p + 1))

@[reassoc]
theorem termDifferential_comp_π (p : ℤ) :
    P.termDifferential p ≫ (P.termResolution p).π =
      (P.termResolution (p + 1)).π ≫ (ChainComplex.single₀ C).map (A.d (p + 1) p) := by
  let T := P.termHorseshoe (p + 1)
  let B := P.cycleHorseshoe p
  let D := P.termHorseshoe p
  let h : (p + 1) - 1 = p := by omega
  have hT := T.p_augmentation
  have hB := B.i_augmentation
  have hD := D.i_augmentation
  change T.p ≫ (P.boundaryResolution ((p + 1) - 1)).π =
    T.middle.π ≫ (ChainComplex.single₀ C).map (toBoundary A (p + 1)) at hT
  change B.i ≫ B.middle.π = (P.boundaryResolution p).π ≫
    (ChainComplex.single₀ C).map (kernel.ι (A.homologyπ p)) at hB
  change D.i ≫ D.middle.π = B.middle.π ≫
    (ChainComplex.single₀ C).map (A.iCycles p) at hD
  change (T.p ≫ (P.boundaryComplexIso _ _ h).hom ≫ B.i ≫ D.i) ≫ D.middle.π =
    T.middle.π ≫ (ChainComplex.single₀ C).map (A.d (p + 1) p)
  simp only [Category.assoc]
  rw [hD, reassoc_of% hB, P.boundaryComplexIso_hom_π, reassoc_of% hT]
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  rw [original_d_cast (A := A) p h]

/-- **Term Complex.** Let $\mathcal C$ be an abelian category and $A$ an integer-indexed chain
complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and $B_p(A)=\ker(Z_p(A)\to
H_p(A))$ for its boundary object. For chosen projective resolutions of $B_p(A)$ and $H_p(A)$,
the two horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. Let
$Q_{p,r}$ be the integer extension in resolution degree $r$, and let $u_p:Q_{p,0}\to A_p$ be
its augmentation. The term resolution complexes $R_p$ and their lifted differentials form an
integer-indexed chain complex in the category of nonnegative chain complexes.

Source: derived here. -/
def termComplex : ChainComplex (ChainComplex C ℕ) ℤ :=
  ChainComplex.of (fun p => (P.termResolution p).complex)
    (fun p => P.termDifferential p) (fun p => P.termDifferential_comp p)

@[simp]
theorem termComplex_d (p : ℤ) :
    P.termComplex.d (p + 1) p = P.termDifferential p :=
  ChainComplex.of_d _ _ p

/-- **Bicomplex.** Let $\mathcal C$ be an abelian category and $A$ an integer-indexed chain
complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and $B_p(A)=\ker(Z_p(A)\to
H_p(A))$ for its boundary object. For chosen projective resolutions of $B_p(A)$ and $H_p(A)$,
the two horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. Let
$Q_{p,r}$ be the integer extension in resolution degree $r$, and let $u_p:Q_{p,0}\to A_p$ be
its augmentation. Flipping that complex gives a commuting bicomplex with nonnegative
resolution degree and unrestricted integer complex degree; its $(r,p)$-term is $R_{p,r}$.

Source: derived here. -/
def bicomplex : HomologicalComplex₂ C (.down ℕ) (.down ℤ) :=
  P.termComplex.flip

@[simp]
theorem bicomplex_X (r : ℕ) (p : ℤ) :
    ((P.bicomplex.X r).X p) = (P.termResolution p).complex.X r :=
  rfl

theorem bicomplex_projective (r : ℕ) (p : ℤ) :
    Projective ((P.bicomplex.X r).X p) := by
  change Projective ((P.termResolution p).complex.X r)
  infer_instance

/-- **Term-resolution augmentation.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. The degree-zero resolution maps $R_{p,0}\to A_p$
assemble into a chain map to $A$.

Source: derived here. -/
def rowZeroAugmentation :
    (((HomologicalComplex.eval C (.down ℕ) 0).mapHomologicalComplex (.down ℤ)).obj
      P.termComplex) ⟶ A where
  f p := (P.termResolution p).π.f 0
  comm' i j hij := by
    have h : i = j + 1 := hij.symm
    subst i
    have w := HomologicalComplex.congr_hom (P.termDifferential_comp_π j) 0
    change (P.termResolution (j + 1)).π.f 0 ≫ A.d (j + 1) j =
      (P.termComplex.d (j + 1) j).f 0 ≫ (P.termResolution j).π.f 0
    rw [P.termComplex_d]
    simpa only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero] using w.symm

end Data
end HomologicalComplex.IntegerCartanEilenberg
