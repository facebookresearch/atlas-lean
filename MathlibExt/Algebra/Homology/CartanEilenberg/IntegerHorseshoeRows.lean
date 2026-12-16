/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntegerHorseshoeData

/-!
# Actual integer-row homology of the two horseshoe complexes

Degreewise native kernel and cokernel properties identify actual cycles
and homology of every integer original row with the stored cycle and
homology resolutions. The resolution-direction maps are unchanged.
This extends the existing nonnegative-row construction, keeping its
native homology-data method and all integer index casts explicit.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex.IntegerCartanEilenberg.Data

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A : ChainComplex C ℤ} (P : Data A)

/-- **Term Short Complex.** Let $\mathcal C$ be abelian and $A$ an integer-indexed chain complex.
Choose projective resolutions of its boundaries $B_p(A)$ and homology $H_p(A)$; the two
horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. The maps $S_p\to
R_p\to P^B_{p-1}$ form the second horseshoe short complex of resolutions.

Source: derived here. -/
def termShortComplex (p : ℤ) : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk (P.termHorseshoe p).i (P.termHorseshoe p).p (P.termHorseshoe p).zero

/-- **Cycle Short Complex.** Let $\mathcal C$ be abelian and $A$ an integer-indexed chain complex.
Choose projective resolutions of its boundaries $B_p(A)$ and homology $H_p(A)$; the two
horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. The maps
$P^B_p\to S_p\to P^H_p$ form the first horseshoe short complex of resolutions.

Source: derived here. -/
def cycleShortComplex (p : ℤ) : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk (P.cycleHorseshoe p).i (P.cycleHorseshoe p).p (P.cycleHorseshoe p).zero

/-- **Term Component Short Complex.** Let $\mathcal C$ be abelian and $A$ an integer-indexed chain
complex. Choose projective resolutions of its boundaries $B_p(A)$ and homology $H_p(A)$; the
two horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. Evaluating
the second horseshoe short complex in resolution degree $r$ gives the row $S_{p,r}\to
R_{p,r}\to P^B_{p-1,r}$.

Source: derived here. -/
def termComponentShortComplex (r : ℕ) (p : ℤ) : ShortComplex C :=
  (P.termShortComplex p).map (HomologicalComplex.eval C (.down ℕ) r)

/-- **Cycle Component Short Complex.** Let $\mathcal C$ be abelian and $A$ an integer-indexed
chain complex. Choose projective resolutions of its boundaries $B_p(A)$ and homology $H_p(A)$;
the two horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$.
Evaluating the first horseshoe short complex in degree $r$ gives $P^B_{p,r}\to S_{p,r}\to
P^H_{p,r}$.

Source: derived here. -/
def cycleComponentShortComplex (r : ℕ) (p : ℤ) : ShortComplex C :=
  (P.cycleShortComplex p).map (HomologicalComplex.eval C (.down ℕ) r)

theorem termComponentShortExact (r : ℕ) (p : ℤ) :
    (P.termComponentShortComplex r p).ShortExact :=
  (P.termHorseshoe p).shortExact.map_of_exact (HomologicalComplex.eval C (.down ℕ) r)

theorem cycleComponentShortExact (r : ℕ) (p : ℤ) :
    (P.cycleComponentShortComplex r p).ShortExact :=
  (P.cycleHorseshoe p).shortExact.map_of_exact (HomologicalComplex.eval C (.down ℕ) r)

@[simp]
theorem bicomplex_d₁ (r : ℕ) (p : ℤ) :
    (P.bicomplex.d (r + 1) r).f p = (P.termResolution p).complex.d (r + 1) r :=
  rfl

@[simp]
theorem bicomplex_d₂ (r : ℕ) (p : ℤ) :
    (P.bicomplex.X r).d (p + 1) p = (P.termDifferential p).f r := by
  change (P.termComplex.d (p + 1) p).f r = _
  rw [P.termComplex_d]

/-- **Row Homology Left Data.** Let $\mathcal C$ be abelian and $A$ an integer-indexed chain
complex. Choose projective resolutions of its boundaries $B_p(A)$ and homology $H_p(A)$; the
two horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. The cycles of
the integer row are identified with $S_{p,r}$ and its homology with $P^H_{p,r}$.

Source: derived here. -/
def rowHomologyLeftData (r : ℕ) (q : ℤ) :
    ((P.bicomplex.X r).sc' (q + 2) (q + 1) q).LeftHomologyData := by
  let S := (P.bicomplex.X r).sc' (q + 2) (q + 1) q
  let tI := (P.termHorseshoe (q + 1)).i.f r
  let tP := (P.termHorseshoe (q + 1)).p.f r
  let cI := (P.cycleHorseshoe q).i.f r
  let tI₀ := (P.termHorseshoe q).i.f r
  let ePrev := ((HomologicalComplex.eval C (.down ℕ) r).mapIso
    (P.boundaryComplexIso ((q + 1) - 1) q (by omega)))
  let eNext := ((HomologicalComplex.eval C (.down ℕ) r).mapIso
    (P.boundaryComplexIso ((q + 2) - 1) (q + 1) (by omega)))
  let tPnext := (P.termHorseshoe (q + 2)).p.f r ≫ eNext.hom
  let cIcur := (P.cycleHorseshoe (q + 1)).i.f r
  let cPcur := (P.cycleHorseshoe (q + 1)).p.f r
  letI : Mono tI := (P.termComponentShortExact r (q + 1)).mono_f
  letI : Mono cI := (P.cycleComponentShortExact r q).mono_f
  letI : Mono tI₀ := (P.termComponentShortExact r q).mono_f
  letI : Mono (ePrev.hom ≫ cI ≫ tI₀) := inferInstance
  letI : Epi ((P.termHorseshoe (q + 2)).p.f r) :=
    (P.termComponentShortExact r (q + 2)).epi_g
  letI : Epi tPnext := inferInstance
  have hfactor : S.g = tP ≫ (ePrev.hom ≫ cI ≫ tI₀) := by
    dsimp only [S, tP, cI, tI₀, ePrev]
    change (P.bicomplex.X r).d (q + 1) q = _
    rw [P.bicomplex_d₂]
    rfl
  have wi : tI ≫ S.g = 0 := by
    rw [hfactor, ← Category.assoc]
    change ((P.termComponentShortComplex r (q + 1)).f ≫
      (P.termComponentShortComplex r (q + 1)).g) ≫ _ = 0
    rw [(P.termComponentShortComplex r (q + 1)).zero, zero_comp]
  let hi₀ := (P.termComponentShortExact r (q + 1)).fIsKernel
  let hi : IsLimit (KernelFork.ofι tI wi) :=
    Limits.isKernelCompMono hi₀ (ePrev.hom ≫ cI ≫ tI₀) hfactor
  let f' := hi.lift (KernelFork.ofι S.f S.zero)
  have hf' : f' = tPnext ≫ cIcur := by
    apply (cancel_mono tI).1
    calc
      f' ≫ tI = S.f := Fork.IsLimit.lift_ι hi
      _ = tPnext ≫ cIcur ≫ tI := by
        dsimp only [S, tPnext, cIcur, tI, eNext]
        change (P.bicomplex.X r).d (q + 2) (q + 1) = _
        rw [show q + 2 = (q + 1) + 1 by omega, P.bicomplex_d₂]
        simp only [termDifferential, HomologicalComplex.comp_f, Category.assoc]
        rfl
      _ = (tPnext ≫ cIcur) ≫ tI := (Category.assoc _ _ _).symm
  have wπ : f' ≫ cPcur = 0 := by
    rw [hf', Category.assoc]
    change tPnext ≫ ((P.cycleComponentShortComplex r (q + 1)).f ≫
      (P.cycleComponentShortComplex r (q + 1)).g) = 0
    rw [(P.cycleComponentShortComplex r (q + 1)).zero, comp_zero]
  let hπ₀ := (P.cycleComponentShortExact r (q + 1)).gIsCokernel
  let hπ : IsColimit (CokernelCofork.ofπ cPcur wπ) :=
    Limits.isCokernelEpiComp hπ₀ tPnext hf'
  exact
    { K := (P.cycleResolution (q + 1)).complex.X r
      H := (P.homologyResolution (q + 1)).complex.X r
      i := tI
      π := cPcur
      wi := wi
      hi := hi
      wπ := wπ
      hπ := hπ }

/-- **Row Cycles Iso.** Let $\mathcal C$ be abelian and $A$ an integer-indexed chain complex.
Choose projective resolutions of its boundaries $B_p(A)$ and homology $H_p(A)$; the two
horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. The cycles in
integer degree $p$ of resolution row $r$ are isomorphic to $S_{p,r}$.

Source: derived here. -/
def rowCyclesIso (r : ℕ) (q : ℤ) :
    (P.bicomplex.X r).cycles (q + 1) ≅ (P.cycleResolution (q + 1)).complex.X r :=
  (P.bicomplex.X r).cyclesIsoSc' (q + 2) (q + 1) q (by simp) (by simp) ≪≫
    (P.rowHomologyLeftData r q).cyclesIso

/-- **Row Homology Iso.** Let $\mathcal C$ be abelian and $A$ an integer-indexed chain complex.
Choose projective resolutions of its boundaries $B_p(A)$ and homology $H_p(A)$; the two
horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. The homology in
integer degree $p$ of resolution row $r$ is isomorphic to $P^H_{p,r}$.

Source: derived here. -/
def rowHomologyIso (r : ℕ) (q : ℤ) :
    (P.bicomplex.X r).homology (q + 1) ≅ (P.homologyResolution (q + 1)).complex.X r :=
  (P.bicomplex.X r).homologyIsoSc' (q + 2) (q + 1) q (by simp) (by simp) ≪≫
    (P.rowHomologyLeftData r q).homologyIso

theorem rowHomologyIso_naturality (r : ℕ) (q : ℤ) :
    homologyMap (P.bicomplex.d (r + 1) r) (q + 1) ≫ (P.rowHomologyIso r q).hom =
      (P.rowHomologyIso (r + 1) q).hom ≫
        (P.homologyResolution (q + 1)).complex.d (r + 1) r := by
  let φ := P.bicomplex.d (r + 1) r
  let ψ := (HomologicalComplex.shortComplexFunctor' C (.down ℤ) (q + 2) (q + 1) q).map φ
  let hSrc := P.rowHomologyLeftData (r + 1) q
  let hTgt := P.rowHomologyLeftData r q
  let γ := ShortComplex.leftHomologyMapData ψ hSrc hTgt
  have hK : γ.φK = (P.cycleResolution (q + 1)).complex.d (r + 1) r := by
    apply (cancel_mono hTgt.i).1
    rw [γ.commi]
    dsimp only [hSrc, hTgt, ψ, φ, rowHomologyLeftData]
    change (P.termHorseshoe (q + 1)).i.f (r + 1) ≫
      (P.termResolution (q + 1)).complex.d (r + 1) r =
      (P.cycleResolution (q + 1)).complex.d (r + 1) r ≫ (P.termHorseshoe (q + 1)).i.f r
    exact (P.termHorseshoe (q + 1)).i.comm (r + 1) r
  have hH : γ.φH = (P.homologyResolution (q + 1)).complex.d (r + 1) r := by
    apply (cancel_epi hSrc.π).1
    rw [γ.commπ, hK]
    dsimp only [hSrc, hTgt, rowHomologyLeftData]
    exact ((P.cycleHorseshoe (q + 1)).p.comm (r + 1) r).symm
  dsimp only [rowHomologyIso]
  simp only [Iso.trans_hom, Category.assoc]
  rw [HomologicalComplex.homologyIsoSc'_hom_naturality_assoc
    φ (q + 2) (q + 1) q (by simp) (by simp)]
  rw [γ.homologyMap_comm, hH]

/-- **Row Homology.** Let $\mathcal C$ be abelian and $A$ an integer-indexed chain complex. Choose
projective resolutions of its boundaries $B_p(A)$ and homology $H_p(A)$; the two horseshoes
give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. Applying $H_p$ along the
integer direction gives a nonnegative chain complex in the resolution direction.

Source: derived here. -/
def rowHomology (p : ℤ) : ChainComplex C ℕ :=
  ((homologyFunctor C (.down ℤ) p).mapHomologicalComplex (.down ℕ)).obj P.bicomplex

/-- **Row Homology Complex Iso.** Let $\mathcal C$ be abelian and $A$ an integer-indexed chain
complex. Choose projective resolutions of its boundaries $B_p(A)$ and homology $H_p(A)$; the
two horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. This
homology-row complex is isomorphic to the chosen projective resolution $P^H_p$.

Source: derived here. -/
def rowHomologyComplexIso (p : ℤ) :
    P.rowHomology p ≅ (P.homologyResolution p).complex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun r => by simpa only [Int.sub_add_cancel] using P.rowHomologyIso r (p - 1))
    (fun r s hrs => by
      obtain rfl : s + 1 = r := hrs
      simpa only [Int.sub_add_cancel] using (P.rowHomologyIso_naturality s (p - 1)).symm)

/-- **Homology resolution from row coordinates.** Let $\mathcal C$ be abelian and $A$ an
integer-indexed chain
complex. Choose projective resolutions of its boundaries $B_p(A)$ and homology $H_p(A)$; the
two horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. The
homology-row complex with its transported augmentation is a projective resolution of $H_p(A)$.

Source: derived here. -/
def actualRowHomologyResolution (p : ℤ) : ProjectiveResolution (A.homology p) where
  complex := P.rowHomology p
  projective r := Projective.of_iso
    (((HomologicalComplex.eval C (.down ℕ) r).mapIso (P.rowHomologyComplexIso p)).symm)
    ((P.homologyResolution p).projective r)
  π := (P.rowHomologyComplexIso p).hom ≫ (P.homologyResolution p).π
  quasiIso := by infer_instance

end HomologicalComplex.IntegerCartanEilenberg.Data
