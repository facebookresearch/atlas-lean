/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosCofinalBackChoice
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceRefinementCoefficients

/-!
# Actual native finite refinement two-cells and cofinal refinement equivalences

The original finite refinement product homotopy gives an actual native
cochain two-cell between the two original restriction maps. For two
cofinal schedules, the constructed original homotopy equivalences and
this two-cell earn an actual native homotopy equivalence for the original
refinement coefficient, without assuming its components are Isos.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open CategoryTheory.Limits.SequentialSubsequence

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C]

/-- **The actual original refinement composite differs by the native finite null map.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix monotone $r,s$ with $r\le s$ and the original bonding coefficient
$\beta:s^*A\to r^*A$. The finite $H_{r,s}:P_A\to P_{r^*A}$ satisfies
$D_AH=R_sP(\beta)-R_r$ and $HD_{r^*A}=Q_sP(\beta)-Q_r$; $N(H)$ is its native null map.

Then $\rho_s;\mathcal R(\beta)=\rho_r+N(H_{r,s})$ as actual native cochain maps,
with the original positive finite-refinement sign.

Source: derived here.
-/
theorem nativeRoosRefinement_eq_add_null (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) :
    nativeRoosRestriction s hs A ≫ originalRoosComplexMap (towerRefinement A r s hr hs h) =
      nativeRoosRestriction r hr A + originalRoosNullMap (refinementHomotopy A r s hr hs h) := by
  apply originalRoosRead_faithful
  · simp only [originalRoosReadZero_comp, nativeRoosRestriction_read_zero,
      originalRoosReadZero_coefficient, originalRoosReadZero_add, originalRoosReadZero_null]
    rw [refinementHomotopy_left]
    abel
  · simp only [originalRoosReadOne_comp, nativeRoosRestriction_read_one,
      originalRoosReadOne_coefficient, originalRoosReadOne_add, originalRoosReadOne_null]
    rw [refinementHomotopy_right]
    abel

/-- **Actual finite native cochain refinement two-cell.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix monotone $r,s$ with $r\le s$ and the original bonding coefficient
$\beta:s^*A\to r^*A$. The finite $H_{r,s}:P_A\to P_{r^*A}$ satisfies
$D_AH=R_sP(\beta)-R_r$ and $HD_{r^*A}=Q_sP(\beta)-Q_r$; $N(H)$ is its native null map.

The native null homotopy gives an actual two-cell
$\rho_s;\mathcal R(\beta)\simeq\rho_r$, with the same displayed source and target.

Source: derived here.
-/
def nativeRoosRefinementHomotopy (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) :
    Homotopy (nativeRoosRestriction s hs A ≫
        originalRoosComplexMap (towerRefinement A r s hr hs h))
      (nativeRoosRestriction r hr A) :=
  (Homotopy.ofEq (nativeRoosRefinement_eq_add_null A r s hr hs h)).trans
    (((Homotopy.refl (nativeRoosRestriction r hr A)).add
      (Homotopy.nullHomotopy' (originalRoosHomotopyDatum
        (refinementHomotopy A r s hr hs h)))).trans
      (Homotopy.ofEq (add_zero (nativeRoosRestriction r hr A))))

/-- **The actual finite refinement two-cell identifies native homology comparisons.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix monotone $r,s$ with $r\le s$ and the original bonding coefficient
$\beta:s^*A\to r^*A$. The finite $H_{r,s}:P_A\to P_{r^*A}$ satisfies
$D_AH=R_sP(\beta)-R_r$ and $HD_{r^*A}=Q_sP(\beta)-Q_r$; $N(H)$ is its native null map.

Assume native homology exists in degree $n\in\mathbb Z$ for all three complexes.
Then $H^n(\rho_s);H^n(\mathcal R(\beta))=H^n(\rho_r)$ on the chosen objects.

Source: derived here.
-/
theorem nativeRoosRefinement_homology (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) (n : ℤ)
    [(originalRoosComplex A).HasHomology n]
    [(originalRoosComplex (hr.functor.op ⋙ A)).HasHomology n]
    [(originalRoosComplex (hs.functor.op ⋙ A)).HasHomology n] :
    HomologicalComplex.homologyMap (nativeRoosRestriction s hs A) n ≫
        HomologicalComplex.homologyMap (originalRoosComplexMap (towerRefinement A r s hr hs h)) n =
      HomologicalComplex.homologyMap (nativeRoosRestriction r hr A) n := by
  simpa only [HomologicalComplex.homologyMap_comp] using
    (nativeRoosRefinementHomotopy A r s hr hs h).homologyMap_eq n

/-- **The actual original cofinal refinement coefficient is a native homotopy equivalence.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix monotone $r,s$ with $r\le s$ and the original bonding coefficient
$\beta:s^*A\to r^*A$. The finite $H_{r,s}:P_A\to P_{r^*A}$ satisfies
$D_AH=R_sP(\beta)-R_r$ and $HD_{r^*A}=Q_sP(\beta)-Q_r$; $N(H)$ is its native null map.

Assume both schedules cofinal. The original map
$\mathcal R(\beta):\mathcal R_{s^*A}\to\mathcal R_{r^*A}$ is the forward map of a
constructed native homotopy equivalence, using both cofinal returns and the finite two-cell.

Source: derived here.
-/
def nativeRoosCofinalRefinementHomotopyEquiv (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (hcr : ∀ n, ∃ k, n ≤ r k)
    (hcs : ∀ n, ∃ k, n ≤ s k) (h : ∀ n, r n ≤ s n) :
    HomotopyEquiv (originalRoosComplex (hs.functor.op ⋙ A))
      (originalRoosComplex (hr.functor.op ⋙ A)) := by
  let er := nativeRoosCofinalHomotopyEquiv r hr hcr A
  let es := nativeRoosCofinalHomotopyEquiv s hs hcs A
  let β := originalRoosComplexMap (towerRefinement A r s hr hs h)
  have hleft : Homotopy ((es.inv ≫ es.hom) ≫ β) (es.inv ≫ er.hom) :=
    (Homotopy.ofEq (Category.assoc es.inv es.hom β)).trans
      ((nativeRoosRefinementHomotopy A r s hr hs h).compLeft es.inv)
  have hright : Homotopy ((es.inv ≫ es.hom) ≫ β) β :=
    (es.homotopyInvHomId.compRight β).trans (Homotopy.ofEq (Category.id_comp β))
  exact (es.symm.trans er).copy (hleft.symm.trans hright)

/-- **The actual original cofinal refinement coefficient is a native quasi-isomorphism.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix monotone $r,s$ with $r\le s$ and the original bonding coefficient
$\beta:s^*A\to r^*A$. The finite $H_{r,s}:P_A\to P_{r^*A}$ satisfies
$D_AH=R_sP(\beta)-R_r$ and $HD_{r^*A}=Q_sP(\beta)-Q_r$; $N(H)$ is its native null map.

Assume both schedules cofinal and $C$ has native homology.
Then the actual original map $\mathcal R(\beta)$ is a native quasi-isomorphism.

Source: derived here.
-/
theorem nativeRoosCofinalRefinement_quasiIso [CategoryWithHomology C]
    (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s)
    (hcr : ∀ n, ∃ k, n ≤ r k) (hcs : ∀ n, ∃ k, n ≤ s k) (h : ∀ n, r n ≤ s n) :
    HomologicalComplex.QuasiIso (originalRoosComplexMap (towerRefinement A r s hr hs h)) := by
  let e := nativeRoosCofinalRefinementHomotopyEquiv A r s hr hs hcr hcs h
  change HomologicalComplex.QuasiIso e.hom
  infer_instance

/-- **The actual native cofinal refinement equivalence is preserved by every additive functor.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix monotone $r,s$ with $r\le s$ and the original bonding coefficient
$\beta:s^*A\to r^*A$. The finite $H_{r,s}:P_A\to P_{r^*A}$ satisfies
$D_AH=R_sP(\beta)-R_r$ and $HD_{r^*A}=Q_sP(\beta)-Q_r$; $N(H)$ is its native null map.

Assume both schedules cofinal and fix a preadditive $D$ and additive $F:C\to D$.
The actual map $F_*(\mathcal R(\beta))$ is the forward map of its native mapped
homotopy equivalence, without preservation of products or homology.

Source: derived here.
-/
def nativeRoosCofinalRefinementMappedHomotopyEquiv {D : Type uD} [Category.{vD} D]
    [Preadditive D]
    (F : C ⥤ D) [F.Additive] (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (hcr : ∀ n, ∃ k, n ≤ r k)
    (hcs : ∀ n, ∃ k, n ≤ s k) (h : ∀ n, r n ≤ s n) :
    HomotopyEquiv ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (originalRoosComplex (hs.functor.op ⋙ A)))
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (originalRoosComplex (hr.functor.op ⋙ A))) :=
  F.mapHomotopyEquiv (nativeRoosCofinalRefinementHomotopyEquiv A r s hr hs hcr hcs h)

end CategoryTheory.Limits
