/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartIntervalNativeHomologyNaturality
public import Mathlib.Algebra.Homology.Single

/-!
# Coincident native smart cuts give the original homology single complex

At coincident cuts the actual interval is strictly supported in one integer
degree. Native cycle inclusion and homology projection are invertible there,
because both adjacent differentials are actually zero. Combining these native
maps with the retained original homology comparison identifies its sole term
with the original homology object. Native `isoOfComponents` gives the canonical
whole-complex isomorphism to that object's single complex. Its characteristic
maps and source naturality are retained, without a supplied homology model.

Source: actual strict term support, native zero-differential cycle/homology maps,
the original interval homology comparison, and the native single-complex charts.
-/

@[expose] public section

universe v u

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

variable {C : Type u} [Category.{v} C] [Abelian C]

private lemma singletonTerm_isZero (A : CochainComplex C ℤ) (n i : ℤ)
    [A.IsStrictlyGE n] [A.IsStrictlyLE n] (hin : i ≠ n) : IsZero (A.X i) := by
  rcases lt_or_gt_of_ne hin with hi | hi
  · exact A.isZero_of_isStrictlyGE n i hi
  · exact A.isZero_of_isStrictlyLE n i hi

private lemma singletonDifferential_eq_zero (A : CochainComplex C ℤ) (n i j : ℤ)
    [A.IsStrictlyGE n] [A.IsStrictlyLE n] : A.d i j = 0 := by
  by_cases hi : i = n
  · by_cases hj : j = n
    · subst i; subst j
      exact A.shape n n (by change ¬ n + 1 = n; lia)
    · exact (singletonTerm_isZero A n j hj).eq_zero_of_tgt _
  · exact (singletonTerm_isZero A n i hi).eq_zero_of_src _

/-- **The actual coincident-cut term is the original homology object.**
For integer cochain `K` in abelian `C` and any integer `n`, put
`A=τ≤n τ≥n K`. Its native cycle inclusion and homology projection are invertible
at the sole term. With the original retained homology comparison, they give
\[
 t_{K,n}:A^n\simeq H^n(K).
\]

Source: derived here from actual singleton support, native zero maps and original homology. -/
noncomputable def coincidentSmartIntervalTermIso (K : CochainComplex C ℤ) (n : ℤ) :
    ((K.truncGE n).truncLE n).X n ≅ K.homology n := by
  let A := (K.truncGE n).truncLE n
  letI : IsIso (A.iCycles n) := ShortComplex.isIso_iCycles _ (by
    change A.d n ((ComplexShape.up ℤ).next n) = 0
    exact singletonDifferential_eq_zero A n _ _)
  letI : IsIso (A.homologyπ n) := ShortComplex.isIso_homologyπ _ (by
    change A.d ((ComplexShape.up ℤ).prev n) n = 0
    exact singletonDifferential_eq_zero A n _ _)
  exact (asIso (A.iCycles n)).symm ≪≫ asIso (A.homologyπ n) ≪≫
    smartIntervalNativeHomologyIso K n n n (by lia) (by lia)

/-- **The coincident term model retains the actual cycle and homology maps.**
For integer `K` in abelian `C`, degree `n`, and `A=τ≤n τ≥n K`, let
`t:A^n≅H^n(K)` and `e:H^n(A)≅H^n(K)` be the actual original comparisons. Then
\[
 i_A^n\,t_{K,n}=\pi_A^n\,e_{K,n}^{n,n}.
\]

Source: derived here by cancellation of the native cycle-inclusion inverse. -/
@[reassoc] lemma coincidentSmartIntervalTermIso_characteristic
    (K : CochainComplex C ℤ) (n : ℤ) :
    ((K.truncGE n).truncLE n).iCycles n ≫ (coincidentSmartIntervalTermIso K n).hom =
      ((K.truncGE n).truncLE n).homologyπ n ≫
        (smartIntervalNativeHomologyIso K n n n (by lia) (by lia)).hom := by
  let A := (K.truncGE n).truncLE n
  letI : IsIso (A.iCycles n) := ShortComplex.isIso_iCycles _ (by
    change A.d n ((ComplexShape.up ℤ).next n) = 0
    exact singletonDifferential_eq_zero A n _ _)
  dsimp [coincidentSmartIntervalTermIso]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]

/-- **The sole actual coincident-cut term comparison is natural in the original complex.**
For `φ:K→L` between integer cochains in abelian `C` and degree `n`, put
`Uφ=τ≤n τ≥n φ`. The actual original term-to-homology maps satisfy
\[
 (U\varphi)^n\,t_{L,n}=t_{K,n}\,H^n(\varphi).
\]

Source: derived here from native cycles, homology maps and original interval naturality. -/
lemma coincidentSmartIntervalTermIso_naturality {K L : CochainComplex C ℤ}
    (φ : K ⟶ L) (n : ℤ) :
    (truncLEMap (truncGEMap φ n) n).f n ≫ (coincidentSmartIntervalTermIso L n).hom =
      (coincidentSmartIntervalTermIso K n).hom ≫ homologyMap φ n := by
  let A := (K.truncGE n).truncLE n
  let B := (L.truncGE n).truncLE n
  let α := truncLEMap (truncGEMap φ n) n
  letI : IsIso (A.iCycles n) := ShortComplex.isIso_iCycles _ (by
    change A.d n ((ComplexShape.up ℤ).next n) = 0
    exact singletonDifferential_eq_zero A n _ _)
  have hπ := ShortComplex.homologyπ_naturality
    ((HomologicalComplex.shortComplexFunctor C (.up ℤ) n).map α)
  change A.homologyπ n ≫ homologyMap α n =
    HomologicalComplex.cyclesMap α n ≫ B.homologyπ n at hπ
  apply (cancel_epi (A.iCycles n)).1
  calc
    _ = (HomologicalComplex.cyclesMap α n ≫ B.iCycles n) ≫
        (coincidentSmartIntervalTermIso L n).hom := by
      rw [← Category.assoc, ← HomologicalComplex.cyclesMap_i]
    _ = HomologicalComplex.cyclesMap α n ≫ (B.homologyπ n ≫
        (smartIntervalNativeHomologyIso L n n n (by lia) (by lia)).hom) := by
      rw [Category.assoc, coincidentSmartIntervalTermIso_characteristic]
    _ = (A.homologyπ n ≫ homologyMap α n) ≫
        (smartIntervalNativeHomologyIso L n n n (by lia) (by lia)).hom := by
      rw [← Category.assoc, ← hπ]
    _ = A.homologyπ n ≫ ((smartIntervalNativeHomologyIso K n n n (by lia) (by lia)).hom ≫
        homologyMap φ n) := by
      rw [Category.assoc, smartIntervalNativeHomologyIso_naturality]
    _ = (A.iCycles n ≫ (coincidentSmartIntervalTermIso K n).hom) ≫ homologyMap φ n := by
      rw [Category.assoc, coincidentSmartIntervalTermIso_characteristic]
    _ = _ := Category.assoc _ _ _

private noncomputable def coincidentComponentIso (K : CochainComplex C ℤ) (n i : ℤ) :
    ((K.truncGE n).truncLE n).X i ≅ ((singleFunctor C n).obj (K.homology n)).X i :=
  if hi : i = n then by
    subst i
    exact coincidentSmartIntervalTermIso K n ≪≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) n (K.homology n)).symm
  else (singletonTerm_isZero ((K.truncGE n).truncLE n) n i hi).iso
    (HomologicalComplex.isZero_single_obj_X (.up ℤ) n (K.homology n) i hi)

private lemma coincidentComponentIso_self (K : CochainComplex C ℤ) (n : ℤ) :
    (coincidentComponentIso K n n).hom = (coincidentSmartIntervalTermIso K n).hom ≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) n (K.homology n)).inv := by
  simp only [coincidentComponentIso, dif_pos rfl, Iso.trans_hom, Iso.symm_hom]

/-- **The coincident native interval is the original homology single complex.**
For integer cochain `K` in abelian `C` and any integer `n`, the actual sole
term map and the actual zero terms away from `n` form the native whole-complex Iso
\[
 T_{K,n}:\tau_{\le n}\tau_{\ge n}K\simeq H^n(K)[-n].
\]
Here the right-hand notation means the native `singleFunctor C n` on `H^n(K)`,
with its original degree `n`, and uses no supplied homology-model field.

Source: derived here with native `Hom.isoOfComponents`, original term maps and actual zero data. -/
noncomputable def coincidentSmartIntervalComplexIso (K : CochainComplex C ℤ) (n : ℤ) :
    (K.truncGE n).truncLE n ≅ (singleFunctor C n).obj (K.homology n) :=
  HomologicalComplex.Hom.isoOfComponents (coincidentComponentIso K n) (by
    intro i j hij
    rw [show ((singleFunctor C n).obj (K.homology n)).d i j = 0 from rfl,
      singletonDifferential_eq_zero ((K.truncGE n).truncLE n) n i j, comp_zero, zero_comp])

/-- **The actual whole coincident-cut homology model is natural in the original complex.**
For `φ:K→L` between integer cochains in abelian `C`, degree `n`, and actual
`T:τ≤n τ≥n K≅single_n(H^nK)`, the original complex map satisfies
\[
 \tau_{\le n}\tau_{\ge n}\varphi\,T_{L,n}
   =T_{K,n}\,\operatorname{single}_n(H^n\varphi).
\]

Source: derived here from the actual term characteristic and the native single-map chart. -/
lemma coincidentSmartIntervalComplexIso_naturality {K L : CochainComplex C ℤ}
    (φ : K ⟶ L) (n : ℤ) :
    truncLEMap (truncGEMap φ n) n ≫ (coincidentSmartIntervalComplexIso L n).hom =
      (coincidentSmartIntervalComplexIso K n).hom ≫ (singleFunctor C n).map (homologyMap φ n) := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = n
  · subst i
    change (truncLEMap (truncGEMap φ n) n).f n ≫ (coincidentComponentIso L n n).hom =
      (coincidentComponentIso K n n).hom ≫ ((singleFunctor C n).map (homologyMap φ n)).f n
    rw [coincidentComponentIso_self, coincidentComponentIso_self,
      HomologicalComplex.single_map_f_self]
    have h := congrArg (fun f => f ≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) n (L.homology n)).inv)
      (coincidentSmartIntervalTermIso_naturality φ n)
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h
  · exact (singletonTerm_isZero ((K.truncGE n).truncLE n) n i hi).eq_of_src _ _

end CochainComplex
