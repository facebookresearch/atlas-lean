/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationUniversalMorphisms

/-!
# Actual refinement morphisms and iteration of native smart cuts

For ordered integer cuts, a strictly upper-cut source maps canonically into the
larger upper cut. Dually a lower-cut source maps into the larger lower cut by
descent along its original projection. The original inclusion/projection
characteristics determine source naturality and composition. Native strict
support also makes a repeated cut redundant on the supported side; no new
truncation object or assumed iteration isomorphism is introduced.

Source: the actual universal upper lift/lower descent and native strict-support
monotonicity; the refinement maps, equations and iteration Isos are derived here.
-/

@[expose] public section

universe v u

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **Canonical refinement of upper cuts.**
For integer cochain `K` in the abelian category `C`, and `n ≤ m`, the original
native inclusion of `K.truncLE n` factors through the larger upper cut:
\[
 u_{n,m}:\tau_{\le n}K\longrightarrow\tau_{\le m}K,
 \qquad u_{n,m}\,\iota_m=\iota_n.
\]

Source: derived here using the actual universal upper lift and strict-support monotonicity. -/
noncomputable def smartUpperRefinement (K : CochainComplex C ℤ) (n m : ℤ)
    (hnm : n ≤ m) : K.truncLE n ⟶ K.truncLE m := by
  letI := (K.truncLE n).isStrictlyLE_of_le n m hnm
  exact liftToSmartUpper (K.ιTruncLE n) m

/-- **The upper refinement retains its original inclusion.**
For `K : CochainComplex C ℤ` in the abelian category `C` and integer cuts
`n ≤ m`, the actual refinement map has the defining original characteristic:
\[
 u_{n,m}\,\iota_m=\iota_n.
\]

Source: the characteristic equation of the actual universal upper lift. -/
@[reassoc] lemma smartUpperRefinement_comp_ι (K : CochainComplex C ℤ) (n m : ℤ)
    (hnm : n ≤ m) : smartUpperRefinement K n m hnm ≫ K.ιTruncLE m =
      K.ιTruncLE n := by
  letI := (K.truncLE n).isStrictlyLE_of_le n m hnm
  exact liftToSmartUpper_comp_ι (K.ιTruncLE n) m

/-- **Canonical refinement of lower cuts.**
For integer cochain `K` in the abelian category `C` and `n ≤ m`, the original
projection into `K.truncGE m` descends from the smaller lower cut:
\[
 v_{n,m}:\tau_{\ge n}K\longrightarrow\tau_{\ge m}K,
 \qquad \pi_n\,v_{n,m}=\pi_m.
\]

Source: derived here using actual universal lower descent and strict-support monotonicity. -/
noncomputable def smartLowerRefinement (K : CochainComplex C ℤ) (n m : ℤ)
    (hnm : n ≤ m) : K.truncGE n ⟶ K.truncGE m := by
  letI := (K.truncGE m).isStrictlyGE_of_ge n m hnm
  exact descendFromSmartLower (K.πTruncGE m) n

/-- **The lower refinement retains its original projection.**
For `K : CochainComplex C ℤ` in the abelian category `C` and integer cuts
`n ≤ m`, the actual refinement map satisfies the original projection equation:
\[
 \pi_n\,v_{n,m}=\pi_m.
\]

Source: the characteristic equation of the actual universal lower descent. -/
@[reassoc] lemma π_comp_smartLowerRefinement (K : CochainComplex C ℤ) (n m : ℤ)
    (hnm : n ≤ m) : K.πTruncGE n ≫ smartLowerRefinement K n m hnm =
      K.πTruncGE m := by
  letI := (K.truncGE m).isStrictlyGE_of_ge n m hnm
  exact π_comp_descendFromSmartLower (K.πTruncGE m) n

/-- **Upper refinement composes on the original cuts.**
For integer cochain `K` in abelian `C` and `n ≤ m ≤ p`, the three actual
upper refinement maps retain their original inclusions and obey
\[
 u_{n,m}\,u_{m,p}=u_{n,p}.
\]

Source: derived here by cancellation of the native monic upper inclusion at `p`. -/
lemma smartUpperRefinement_comp (K : CochainComplex C ℤ) (n m p : ℤ)
    (hnm : n ≤ m) (hmp : m ≤ p) :
    smartUpperRefinement K n m hnm ≫ smartUpperRefinement K m p hmp =
      smartUpperRefinement K n p (hnm.trans hmp) := by
  apply (cancel_mono (K.ιTruncLE p)).1
  rw [Category.assoc, smartUpperRefinement_comp_ι, smartUpperRefinement_comp_ι,
    smartUpperRefinement_comp_ι]

/-- **Lower refinement composes on the original cuts.**
For integer cochain `K` in abelian `C` and `n ≤ m ≤ p`, the actual lower
refinement maps retain their original projections and satisfy
\[
 v_{n,m}\,v_{m,p}=v_{n,p}.
\]

Source: derived here by cancellation of the native epic lower projection at `n`. -/
lemma smartLowerRefinement_comp (K : CochainComplex C ℤ) (n m p : ℤ)
    (hnm : n ≤ m) (hmp : m ≤ p) :
    smartLowerRefinement K n m hnm ≫ smartLowerRefinement K m p hmp =
      smartLowerRefinement K n p (hnm.trans hmp) := by
  apply (cancel_epi (K.πTruncGE n)).1
  rw [← Category.assoc, π_comp_smartLowerRefinement, π_comp_smartLowerRefinement,
    π_comp_smartLowerRefinement]

/-- **Upper refinement is natural in the original complex.**
For `φ : K ⟶ L` between integer complexes in abelian `C` and `n ≤ m`, the
native upper maps commute with the canonical refinement morphisms:
\[
 \tau_{\le n}\varphi\,u^L_{n,m}=u^K_{n,m}\,\tau_{\le m}\varphi.
\]

Source: derived here from original inclusion characteristics and native upper naturality. -/
lemma smartUpperRefinement_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (n m : ℤ) (hnm : n ≤ m) :
    truncLEMap φ n ≫ smartUpperRefinement L n m hnm =
      smartUpperRefinement K n m hnm ≫ truncLEMap φ m := by
  apply (cancel_mono (L.ιTruncLE m)).1
  calc
    _ = truncLEMap φ n ≫ L.ιTruncLE n := by
      rw [Category.assoc, smartUpperRefinement_comp_ι]
    _ = K.ιTruncLE n ≫ φ := ιTruncLE_naturality φ n
    _ = (smartUpperRefinement K n m hnm ≫ K.ιTruncLE m) ≫ φ := by
      rw [smartUpperRefinement_comp_ι]
    _ = smartUpperRefinement K n m hnm ≫ (truncLEMap φ m ≫ L.ιTruncLE m) := by
      rw [Category.assoc, ιTruncLE_naturality]
    _ = _ := (Category.assoc _ _ _).symm

/-- **Lower refinement is natural in the original complex.**
For `φ : K ⟶ L` between integer complexes in abelian `C` and `n ≤ m`, the
native lower maps commute with the actual refinement morphisms:
\[
 v^K_{n,m}\,\tau_{\ge m}\varphi=\tau_{\ge n}\varphi\,v^L_{n,m}.
\]

Source: derived here from original projection characteristics and native lower naturality. -/
lemma smartLowerRefinement_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (n m : ℤ) (hnm : n ≤ m) :
    smartLowerRefinement K n m hnm ≫ truncGEMap φ m =
      truncGEMap φ n ≫ smartLowerRefinement L n m hnm := by
  apply (cancel_epi (K.πTruncGE n)).1
  calc
    _ = K.πTruncGE m ≫ truncGEMap φ m := by
      rw [← Category.assoc, π_comp_smartLowerRefinement]
    _ = φ ≫ L.πTruncGE m := πTruncGE_naturality φ m
    _ = φ ≫ (L.πTruncGE n ≫ smartLowerRefinement L n m hnm) := by
      rw [π_comp_smartLowerRefinement]
    _ = (K.πTruncGE n ≫ truncGEMap φ n) ≫ smartLowerRefinement L n m hnm := by
      rw [← Category.assoc, πTruncGE_naturality]
    _ = _ := Category.assoc _ _ _

/-- **A larger repeated upper cut is redundant.**
For integer `K` in abelian `C` and `n ≤ m`, actual strict upper support of
`K.truncLE n` makes the native inclusion from the repeated cut invertible:
\[
 \tau_{\le m}\tau_{\le n}K\simeq\tau_{\le n}K.
\]

Source: derived here from native strict-support monotonicity and the native inclusion Iso. -/
noncomputable def smartUpperIterationIso (K : CochainComplex C ℤ) (n m : ℤ)
    (hnm : n ≤ m) : (K.truncLE n).truncLE m ≅ K.truncLE n := by
  letI := (K.truncLE n).isStrictlyLE_of_le n m hnm
  exact asIso ((K.truncLE n).ιTruncLE m)

/-- **A smaller repeated lower cut is redundant.**
For integer `K` in abelian `C` and `n ≤ m`, actual strict lower support of
`K.truncGE m` makes the native projection to the repeated cut invertible:
\[
 \tau_{\ge n}\tau_{\ge m}K\simeq\tau_{\ge m}K.
\]

Source: derived here from native strict-support monotonicity and the native projection Iso. -/
noncomputable def smartLowerIterationIso (K : CochainComplex C ℤ) (n m : ℤ)
    (hnm : n ≤ m) : (K.truncGE m).truncGE n ≅ K.truncGE m := by
  letI := (K.truncGE m).isStrictlyGE_of_ge n m hnm
  exact (asIso ((K.truncGE m).πTruncGE n)).symm

end CochainComplex
