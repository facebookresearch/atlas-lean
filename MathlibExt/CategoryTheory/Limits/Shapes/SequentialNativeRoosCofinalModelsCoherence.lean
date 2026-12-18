/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosBackFunctorExchange

/-!
# Actual original native Roos cofinal model identity and composition coherence

Any two actual cofinal subsequence models are related by a native
homotopy equivalence through the original complex. Identity and three-model
composition are actual cochain homotopies, not assumed model Isos. Their
native homology natural Isos compose exactly, and arbitrary additive
functors retain the actual comparison square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open CategoryTheory.Limits.SequentialSubsequence

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C]

/-- **Actual native homotopy equivalence between arbitrary original cofinal models.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
For monotone cofinal $r,s$ (and $t$ when used), let
$e_r:\mathcal R_A\simeq\mathcal R_{r^*A}$ be the constructed native equivalence,
$m_{r,s}=e_r^{-1};e_s$ and $E_r^n=H^n(\rho_r)$, where $n\in\mathbb Z$.

The native homotopy equivalence $\mathcal R_{r^*A}\simeq\mathcal R_{s^*A}$
has actual forward map $m_{r,s}$ through the original complex.

Source: derived here.
-/
def nativeRoosCofinalModelsEquiv (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (hcr : ∀ n, ∃ k, n ≤ r k)
    (hcs : ∀ n, ∃ k, n ≤ s k) :
    HomotopyEquiv (originalRoosComplex (hr.functor.op ⋙ A))
      (originalRoosComplex (hs.functor.op ⋙ A)) :=
  (nativeRoosCofinalHomotopyEquiv r hr hcr A).symm.trans
    (nativeRoosCofinalHomotopyEquiv s hs hcs A)

/-- **The actual cofinal model identity comparison is homotopic to identity.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
For monotone cofinal $r,s$ (and $t$ when used), let
$e_r:\mathcal R_A\simeq\mathcal R_{r^*A}$ be the constructed native equivalence,
$m_{r,s}=e_r^{-1};e_s$ and $E_r^n=H^n(\rho_r)$, where $n\in\mathbb Z$.

The actual native map $m_{r,r}$ is homotopic to $1_{\mathcal R_{r^*A}}$,
using the selected return of $e_r$.

Source: derived here.
-/
def nativeRoosCofinalModelsIdentityHomotopy (A : ℕᵒᵖ ⥤ C) (r : ℕ → ℕ)
    (hr : Monotone r) (hcr : ∀ n, ∃ k, n ≤ r k) :
    Homotopy (nativeRoosCofinalModelsEquiv A r r hr hr hcr hcr).hom
      (𝟙 (originalRoosComplex (hr.functor.op ⋙ A))) :=
  (nativeRoosCofinalHomotopyEquiv r hr hcr A).homotopyInvHomId

/-- **Actual native comparisons among three cofinal models compose up to finite homotopy.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
For monotone cofinal $r,s$ (and $t$ when used), let
$e_r:\mathcal R_A\simeq\mathcal R_{r^*A}$ be the constructed native equivalence,
$m_{r,s}=e_r^{-1};e_s$ and $E_r^n=H^n(\rho_r)$, where $n\in\mathbb Z$.

The actual native composite $m_{r,s};m_{s,t}$ is homotopic to $m_{r,t}$,
using the source return of $e_s$ and explicit composition associativity.

Source: derived here.
-/
def nativeRoosCofinalModelsCompositionHomotopy (A : ℕᵒᵖ ⥤ C) (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (hcr : ∀ n, ∃ k, n ≤ r k) (hcs : ∀ n, ∃ k, n ≤ s k)
    (hct : ∀ n, ∃ k, n ≤ t k) :
    Homotopy ((nativeRoosCofinalModelsEquiv A r s hr hs hcr hcs).hom ≫
      (nativeRoosCofinalModelsEquiv A s t hs ht hcs hct).hom)
      (nativeRoosCofinalModelsEquiv A r t hr ht hcr hct).hom := by
  let er := nativeRoosCofinalHomotopyEquiv r hr hcr A
  let es := nativeRoosCofinalHomotopyEquiv s hs hcs A
  let et := nativeRoosCofinalHomotopyEquiv t ht hct A
  have hsource : (nativeRoosCofinalModelsEquiv A r s hr hs hcr hcs).hom ≫
      (nativeRoosCofinalModelsEquiv A s t hs ht hcs hct).hom =
      (er.inv ≫ (es.hom ≫ es.inv)) ≫ et.hom := by
    change (er.inv ≫ es.hom) ≫ (es.inv ≫ et.hom) = _
    simp only [Category.assoc]
  have htarget : (er.inv ≫ 𝟙 (originalRoosComplex A)) ≫ et.hom =
      (nativeRoosCofinalModelsEquiv A r t hr ht hcr hct).hom := by
    change _ = er.inv ≫ et.hom
    rw [Category.comp_id]
  exact (Homotopy.ofEq hsource).trans
    (((es.homotopyHomInvId.compLeft er.inv).compRight et.hom).trans (Homotopy.ofEq htarget))

/-- **Actual native homology comparisons among three cofinal models compose exactly.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
For monotone cofinal $r,s$ (and $t$ when used), let
$e_r:\mathcal R_A\simeq\mathcal R_{r^*A}$ be the constructed native equivalence,
$m_{r,s}=e_r^{-1};e_s$ and $E_r^n=H^n(\rho_r)$, where $n\in\mathbb Z$.

Assume native homology in degree $n$ for the three selected complexes.
Then $H^n(m_{r,s});H^n(m_{s,t})=H^n(m_{r,t})$ on the chosen objects.

Source: derived here.
-/
theorem nativeRoosCofinalModels_homology_comp (A : ℕᵒᵖ ⥤ C) (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (hcr : ∀ n, ∃ k, n ≤ r k) (hcs : ∀ n, ∃ k, n ≤ s k)
    (hct : ∀ n, ∃ k, n ≤ t k) (n : ℤ)
    [(originalRoosComplex (hr.functor.op ⋙ A)).HasHomology n]
    [(originalRoosComplex (hs.functor.op ⋙ A)).HasHomology n]
    [(originalRoosComplex (ht.functor.op ⋙ A)).HasHomology n] :
    HomologicalComplex.homologyMap (nativeRoosCofinalModelsEquiv A r s hr hs hcr hcs).hom n ≫
      HomologicalComplex.homologyMap (nativeRoosCofinalModelsEquiv A s t hs ht hcs hct).hom n =
      HomologicalComplex.homologyMap (nativeRoosCofinalModelsEquiv A r t hr ht hcr hct).hom n := by
  simpa only [HomologicalComplex.homologyMap_comp] using
    (nativeRoosCofinalModelsCompositionHomotopy A r s t hr hs ht hcr hcs hct).homologyMap_eq n

section NativeHomology

variable [CategoryWithHomology C]

/-- **Actual native homology natural Iso between arbitrary original cofinal models.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
For monotone cofinal $r,s$ (and $t$ when used), let
$e_r:\mathcal R_A\simeq\mathcal R_{r^*A}$ be the constructed native equivalence,
$m_{r,s}=e_r^{-1};e_s$ and $E_r^n=H^n(\rho_r)$, where $n\in\mathbb Z$.

Assume $C$ has native homology. The actual natural Iso
$H^n\mathcal R_{r^*(-)}\cong H^n\mathcal R_{s^*(-)}$ is
$(E_r^n)^{-1};E_s^n$ and retains arbitrary tower coefficients.

Source: derived here.
-/
def nativeRoosCofinalModelsHomologyNatIso (r s : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s)
    (hcr : ∀ n, ∃ k, n ≤ r k) (hcs : ∀ n, ∃ k, n ≤ s k) (n : ℤ) :
    ((Functor.whiskeringLeft ℕᵒᵖ ℕᵒᵖ C).obj hr.functor.op) ⋙ originalRoosComplexFunctor (C := C) ⋙
        HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n ≅
      ((Functor.whiskeringLeft ℕᵒᵖ ℕᵒᵖ C).obj hs.functor.op) ⋙ originalRoosComplexFunctor (C := C) ⋙
        HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n :=
  (nativeRoosCofinalHomologyNatIso r hr hcr n).symm ≪≫ nativeRoosCofinalHomologyNatIso s hs hcs n

/-- **The actual native cofinal homology model Iso is identity when the schedules agree.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
For monotone cofinal $r,s$ (and $t$ when used), let
$e_r:\mathcal R_A\simeq\mathcal R_{r^*A}$ be the constructed native equivalence,
$m_{r,s}=e_r^{-1};e_s$ and $E_r^n=H^n(\rho_r)$, where $n\in\mathbb Z$.

Assume $C$ has native homology. The actual natural Iso for $r=s$
is the identity on the $r$-model functor.

Source: derived here.
-/
theorem nativeRoosCofinalModelsHomologyNatIso_id (r : ℕ → ℕ) (hr : Monotone r)
    (hcr : ∀ n, ∃ k, n ≤ r k) (n : ℤ) :
    nativeRoosCofinalModelsHomologyNatIso r r hr hr hcr hcr n = Iso.refl _ := by
  apply Iso.ext
  simp only [nativeRoosCofinalModelsHomologyNatIso, Iso.trans_hom, Iso.symm_hom,
    Iso.inv_hom_id]

/-- **The actual native cofinal homology model Isos compose exactly among three schedules.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
For monotone cofinal $r,s$ (and $t$ when used), let
$e_r:\mathcal R_A\simeq\mathcal R_{r^*A}$ be the constructed native equivalence,
$m_{r,s}=e_r^{-1};e_s$ and $E_r^n=H^n(\rho_r)$, where $n\in\mathbb Z$.

Assume $C$ has native homology. The actual natural Isos satisfy
$\eta_{r,s}^n;\eta_{s,t}^n=\eta_{r,t}^n$, with $\eta_{r,s}^n=(E_r^n)^{-1};E_s^n$.

Source: derived here.
-/
theorem nativeRoosCofinalModelsHomologyNatIso_comp (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (hcr : ∀ n, ∃ k, n ≤ r k) (hcs : ∀ n, ∃ k, n ≤ s k)
    (hct : ∀ n, ∃ k, n ≤ t k) (n : ℤ) :
    nativeRoosCofinalModelsHomologyNatIso r s hr hs hcr hcs n ≪≫
        nativeRoosCofinalModelsHomologyNatIso s t hs ht hcs hct n =
      nativeRoosCofinalModelsHomologyNatIso r t hr ht hcr hct n := by
  apply Iso.ext
  simp only [nativeRoosCofinalModelsHomologyNatIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- **The actual native homology model Iso has the original cochain comparison readout.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
For monotone cofinal $r,s$ (and $t$ when used), let
$e_r:\mathcal R_A\simeq\mathcal R_{r^*A}$ be the constructed native equivalence,
$m_{r,s}=e_r^{-1};e_s$ and $E_r^n=H^n(\rho_r)$, where $n\in\mathbb Z$.

Assume $C$ has native homology. The actual component of
$\eta_{r,s}^n=(E_r^n)^{-1};E_s^n$ at $A$ is $H^n(m_{r,s})$.

Source: derived here.
-/
theorem nativeRoosCofinalModelsHomologyNatIso_hom (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (hcr : ∀ n, ∃ k, n ≤ r k)
    (hcs : ∀ n, ∃ k, n ≤ s k) (n : ℤ) :
    (nativeRoosCofinalModelsHomologyNatIso r s hr hs hcr hcs n).hom.app A =
      HomologicalComplex.homologyMap (nativeRoosCofinalModelsEquiv A r s hr hs hcr hcs).hom n := by
  simp only [nativeRoosCofinalModelsHomologyNatIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, nativeRoosCofinalHomologyNatIso_inv, nativeRoosCofinalHomologyNatIso_hom,
    nativeRoosCofinalModelsEquiv, HomotopyEquiv.trans_hom, HomotopyEquiv.symm_hom,
    HomologicalComplex.homologyMap_comp]

end NativeHomology

variable {D : Type uD} [Category.{vD} D] [Preadditive D]
  [HasZeroObject D] [HasCountableProducts D] (F : C ⥤ D) [F.Additive]

/-- **Actual cofinal native model comparisons exchange with every additive functor.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
For monotone cofinal $r,s$ (and $t$ when used), let
$e_r:\mathcal R_A\simeq\mathcal R_{r^*A}$ be the constructed native equivalence,
$m_{r,s}=e_r^{-1};e_s$ and $E_r^n=H^n(\rho_r)$, where $n\in\mathbb Z$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.

The actual model exchange square is
$F_*(m_{r,s});c_{F,s^*A}=c_{F,r^*A};m_{r,s}^{AF}$.
It retains both original maps without product or homology preservation.

Source: derived here.
-/
theorem nativeRoosCofinalModelsFunctor_exchange (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (hcr : ∀ n, ∃ k, n ≤ r k)
    (hcs : ∀ n, ∃ k, n ≤ s k) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (nativeRoosCofinalModelsEquiv A r s hr hs hcr hcs).hom ≫
      originalRoosFunctorComparison F (hs.functor.op ⋙ A) =
    originalRoosFunctorComparison F (hr.functor.op ⋙ A) ≫
      (nativeRoosCofinalModelsEquiv (A ⋙ F) r s hr hs hcr hcs).hom := by
  let back := nativeRoosBack r (leastCofinalIndex r hcr) hr (leastCofinalIndex_monotone r hcr)
    (leastCofinalIndex_spec r hcr) A
  let forward := nativeRoosRestriction s hs A
  change (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (back ≫ forward) ≫
      originalRoosFunctorComparison F (hs.functor.op ⋙ A) = _
  have hf := nativeRoosCofinalFunctor_exchange F s hs A
  have hb := nativeRoosBackFunctor_exchange F r (leastCofinalIndex r hcr) hr
    (leastCofinalIndex_monotone r hcr) (leastCofinalIndex_spec r hcr) A
  calc
    _ = (F.mapHomologicalComplex (ComplexShape.up ℤ)).map back ≫
        originalRoosFunctorComparison F A ≫ nativeRoosRestriction s hs (A ⋙ F) := by
      simpa only [Functor.map_comp, Category.assoc] using
        congrArg (fun q => (F.mapHomologicalComplex (ComplexShape.up ℤ)).map back ≫ q) hf
    _ = _ := by
      simpa only [Category.assoc] using
        congrArg (fun q => q ≫ nativeRoosRestriction s hs (A ⋙ F)) hb

end CategoryTheory.Limits
