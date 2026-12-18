/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosRefinementTwoCell
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosCofinalFunctorExchange
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosCofinalFunctorCoefficients

/-!
# Actual cofinal refinement invariance of native Roos functor-comparison quasi-isomorphism

The original refinement coefficient and actual cochain comparison satisfy
the existing coefficient naturality square. Its two cofinal vertical maps
are constructed homotopy equivalences, including after every additive
functor. Thus the horizontal comparison quasi-isomorphism criterion is
invariant under ordered or unrelated cofinal schedules.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open CategoryTheory.Limits.SequentialSubsequence

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  [HasZeroObject D] [HasCountableProducts D] (F : C ⥤ D) [F.Additive]

/-- **The actual original native refinement coefficient exchanges with an additive functor.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.
Fix monotone $r,s$ with $r\le s$ and the original bonding coefficient
$\beta:s^*A\to r^*A$. The finite $H_{r,s}:P_A\to P_{r^*A}$ satisfies
$D_AH=R_sP(\beta)-R_r$ and $HD_{r^*A}=Q_sP(\beta)-Q_r$; $N(H)$ is its native null map.

The actual refinement square is
$F_*(\mathcal R(\beta));c_{F,r^*A}=c_{F,s^*A};\mathcal R(\beta_{AF})$.

Source: derived here.
-/
theorem nativeRoosRefinementFunctor_exchange (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (originalRoosComplexMap (towerRefinement A r s hr hs h)) ≫
      originalRoosFunctorComparison F (hr.functor.op ⋙ A) =
    originalRoosFunctorComparison F (hs.functor.op ⋙ A) ≫
      originalRoosComplexMap (towerRefinement (A ⋙ F) r s hr hs h) := by
  have h := originalRoosFunctorComparison_naturality F (towerRefinement A r s hr hs h)
  simpa only [nativeTowerRefinement_functor] using h

/-- **The actual mapped original cofinal refinement coefficient is a native quasi-isomorphism.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.
Fix monotone $r,s$ with $r\le s$ and the original bonding coefficient
$\beta:s^*A\to r^*A$. The finite $H_{r,s}:P_A\to P_{r^*A}$ satisfies
$D_AH=R_sP(\beta)-R_r$ and $HD_{r^*A}=Q_sP(\beta)-Q_r$; $N(H)$ is its native null map.

Assume both schedules cofinal and $D$ has native homology.
Then the actual mapped original map $F_*(\mathcal R(\beta))$ is a quasi-isomorphism.

Source: derived here.
-/
theorem nativeRoosMappedCofinalRefinement_quasiIso [CategoryWithHomology D]
    (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s)
    (hcr : ∀ n, ∃ k, n ≤ r k) (hcs : ∀ n, ∃ k, n ≤ s k) (h : ∀ n, r n ≤ s n) :
    HomologicalComplex.QuasiIso
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (originalRoosComplexMap (towerRefinement A r s hr hs h))) := by
  let e := nativeRoosCofinalRefinementMappedHomotopyEquiv F A r s hr hs hcr hcs h
  change HomologicalComplex.QuasiIso e.hom
  infer_instance

/-- **Actual native functor-comparison quasi-isomorphism is invariant under cofinal refinement.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.
Fix monotone $r,s$ with $r\le s$ and the original bonding coefficient
$\beta:s^*A\to r^*A$. The finite $H_{r,s}:P_A\to P_{r^*A}$ satisfies
$D_AH=R_sP(\beta)-R_r$ and $HD_{r^*A}=Q_sP(\beta)-Q_r$; $N(H)$ is its native null map.

Assume both schedules cofinal and $D$ has native homology.
Then $c_{F,s^*A}$ is a quasi-isomorphism iff $c_{F,r^*A}$ is one, using the actual
refinement square and constructed vertical homotopy equivalences.

Source: derived here.
-/
theorem nativeRoosFunctorComparison_quasiIso_refinement_iff [CategoryWithHomology D]
    (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s)
    (hcr : ∀ n, ∃ k, n ≤ r k) (hcs : ∀ n, ∃ k, n ≤ s k) (h : ∀ n, r n ≤ s n) :
    HomologicalComplex.QuasiIso (originalRoosFunctorComparison F (hs.functor.op ⋙ A)) ↔
      HomologicalComplex.QuasiIso (originalRoosFunctorComparison F (hr.functor.op ⋙ A)) := by
  let a := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
    (originalRoosComplexMap (towerRefinement A r s hr hs h))
  let d := originalRoosComplexMap (towerRefinement (A ⋙ F) r s hr hs h)
  letI : HomologicalComplex.QuasiIso a := nativeRoosMappedCofinalRefinement_quasiIso F A r s
    hr hs hcr hcs h
  letI : HomologicalComplex.QuasiIso d := nativeRoosCofinalRefinement_quasiIso (A ⋙ F) r s
    hr hs hcr hcs h
  calc
    _ ↔ HomologicalComplex.QuasiIso
        (originalRoosFunctorComparison F (hs.functor.op ⋙ A) ≫ d) :=
      (HomologicalComplex.quasiIso_iff_comp_right
        (originalRoosFunctorComparison F (hs.functor.op ⋙ A)) d).symm
    _ ↔ HomologicalComplex.QuasiIso (a ≫ originalRoosFunctorComparison F (hr.functor.op ⋙ A)) := by
      rw [nativeRoosRefinementFunctor_exchange]
    _ ↔ _ := HomologicalComplex.quasiIso_iff_comp_left a
      (originalRoosFunctorComparison F (hr.functor.op ⋙ A))

/-- **Actual native functor-comparison quasi-isomorphism is independent of a cofinal schedule.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.
Fix monotone $r,s$ with $r\le s$ and the original bonding coefficient
$\beta:s^*A\to r^*A$. The finite $H_{r,s}:P_A\to P_{r^*A}$ satisfies
$D_AH=R_sP(\beta)-R_r$ and $HD_{r^*A}=Q_sP(\beta)-Q_r$; $N(H)$ is its native null map.

Assume $r,s$ monotone cofinal and $D$ has native homology, without requiring $r\le s$.
Then $c_{F,r^*A}$ is a quasi-isomorphism iff $c_{F,s^*A}$ is one.
The actual common maximum gives both finite-refinement comparisons.

Source: derived here.
-/
theorem nativeRoosFunctorComparison_quasiIso_schedule_iff [CategoryWithHomology D]
    (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s)
    (hcr : ∀ n, ∃ k, n ≤ r k) (hcs : ∀ n, ∃ k, n ≤ s k) :
    HomologicalComplex.QuasiIso (originalRoosFunctorComparison F (hr.functor.op ⋙ A)) ↔
      HomologicalComplex.QuasiIso (originalRoosFunctorComparison F (hs.functor.op ⋙ A)) := by
  let u : ℕ → ℕ := fun n => max (r n) (s n)
  have hu : Monotone u := by
    intro i j hij
    exact Nat.max_le_max (hr hij) (hs hij)
  have hcu : ∀ n, ∃ k, n ≤ u k := by
    intro n
    obtain ⟨k, hk⟩ := hcr n
    exact ⟨k, hk.trans (Nat.le_max_left _ _)⟩
  have hru : ∀ n, r n ≤ u n := fun n => Nat.le_max_left _ _
  have hsu : ∀ n, s n ≤ u n := fun n => Nat.le_max_right _ _
  exact (nativeRoosFunctorComparison_quasiIso_refinement_iff F A r u hr hu hcr hcu hru).symm.trans
    (nativeRoosFunctorComparison_quasiIso_refinement_iff F A s u hs hu hcs hcu hsu)

end CategoryTheory.Limits
