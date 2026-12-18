/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartIntervalNativeHomology
public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartIntervalOneSidedComparisons
public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationComparisonIsomorphisms
public import Mathlib.Algebra.Homology.ShortComplex.QuasiIso

/-!
# The actual native smart cuts commute at all integer endpoints

The canonical interchange chain map is invertible in every degree. Away from
the cuts its characteristic uses native retained-term isomorphisms. At a strict
lower endpoint the native opcycle map of the upper inclusion is invertible;
at a strict upper endpoint the native cycle map of the lower projection is
invertible. At coincident cuts both complexes have actual singleton term support,
so the earned native homology isomorphism detects the component by the existing
short-complex zero-differential criterion. Outside the cuts both terms are zero.

Source: native cycle/opcycle comparison criteria, original truncation charts,
the earned interchange homology characteristic, and native componentwise Iso.
-/

@[expose] public section

universe v u

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

variable {C : Type u} [Category.{v} C] [Abelian C]

private lemma retainedUpperComponent_isIso (K : CochainComplex C ℤ)
    (b i : ℤ) (hib : i < b) : IsIso ((K.ιTruncLE b).f i) := by
  rw [ιTruncLE_f_eq_retained_of_lt K b i hib]
  infer_instance

private lemma retainedLowerComponent_isIso (K : CochainComplex C ℤ)
    (a i : ℤ) (hai : a < i) : IsIso ((K.πTruncGE a).f i) := by
  rw [πTruncGE_f_eq_retained_inv_of_lt K a i hai]
  infer_instance

private lemma cyclesMap_lowerProjection_isIso (K : CochainComplex C ℤ)
    (a i : ℤ) (hai : a < i) : IsIso (HomologicalComplex.cyclesMap (K.πTruncGE a) i) := by
  letI := retainedLowerComponent_isIso K a i hai
  letI : IsIso ((K.πTruncGE a).f ((ComplexShape.up ℤ).next i)) := by
    rw [CochainComplex.next]
    exact retainedLowerComponent_isIso K a (i + 1) (by lia)
  change IsIso (ShortComplex.cyclesMap
    ((HomologicalComplex.shortComplexFunctor C (.up ℤ) i).map (K.πTruncGE a)))
  infer_instance

private lemma opcyclesMap_upperInclusion_isIso (K : CochainComplex C ℤ)
    (b i : ℤ) (hib : i < b) : IsIso (HomologicalComplex.opcyclesMap (K.ιTruncLE b) i) := by
  letI := retainedUpperComponent_isIso K b i hib
  letI : IsIso ((K.ιTruncLE b).f ((ComplexShape.up ℤ).prev i)) := by
    rw [CochainComplex.prev]
    exact retainedUpperComponent_isIso K b (i - 1) (by lia)
  change IsIso (ShortComplex.opcyclesMap
    ((HomologicalComplex.shortComplexFunctor C (.up ℤ) i).map (K.ιTruncLE b)))
  infer_instance

private lemma interchange_component_characteristic (K : CochainComplex C ℤ)
    (a b i : ℤ) :
    ((K.truncLE b).πTruncGE a).f i ≫ (smartTruncationInterchange K a b).f i ≫
        ((K.truncGE a).ιTruncLE b).f i = (K.ιTruncLE b).f i ≫ (K.πTruncGE a).f i := by
  have h := congrArg (fun f : K.truncLE b ⟶ K.truncGE a => f.f i)
    (smartTruncationInterchange_characteristic K a b)
  simpa only [HomologicalComplex.comp_f] using h

private lemma interchange_component_eq_of_characteristic (K : CochainComplex C ℤ)
    (a b i : ℤ)
    (f : ((K.truncLE b).truncGE a).X i ⟶ ((K.truncGE a).truncLE b).X i)
    (hf : ((K.truncLE b).πTruncGE a).f i ≫ f ≫ ((K.truncGE a).ιTruncLE b).f i =
      (K.ιTruncLE b).f i ≫ (K.πTruncGE a).f i) :
    (smartTruncationInterchange K a b).f i = f := by
  apply (cancel_epi (((K.truncLE b).πTruncGE a).f i)).1
  apply (cancel_mono (((K.truncGE a).ιTruncLE b).f i)).1
  simpa only [Category.assoc] using
    (interchange_component_characteristic K a b i).trans hf.symm

private lemma interchange_component_isIso_between (K : CochainComplex C ℤ)
    (a b i : ℤ) (hai : a < i) (hib : i < b) :
    IsIso ((smartTruncationInterchange K a b).f i) := by
  letI := retainedLowerComponent_isIso (K.truncLE b) a i hai
  letI := retainedUpperComponent_isIso K b i hib
  letI := retainedLowerComponent_isIso K a i hai
  letI := retainedUpperComponent_isIso (K.truncGE a) b i hib
  let e : ((K.truncLE b).truncGE a).X i ≅ ((K.truncGE a).truncLE b).X i :=
    (asIso (((K.truncLE b).πTruncGE a).f i)).symm ≪≫
      asIso ((K.ιTruncLE b).f i) ≪≫ asIso ((K.πTruncGE a).f i) ≪≫
        (asIso (((K.truncGE a).ιTruncLE b).f i)).symm
  have he := interchange_component_eq_of_characteristic K a b i e.hom (by
    dsimp [e]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, IsIso.inv_hom_id,
      Category.comp_id])
  rw [he]
  infer_instance

private lemma interchange_component_isIso_lowerEndpoint (K : CochainComplex C ℤ)
    (a b : ℤ) (hab : a < b) : IsIso ((smartTruncationInterchange K a b).f a) := by
  letI := retainedUpperComponent_isIso (K.truncGE a) b a hab
  letI := opcyclesMap_upperInclusion_isIso K b a hab
  let e : ((K.truncLE b).truncGE a).X a ≅ ((K.truncGE a).truncLE b).X a :=
    (K.truncLE b).truncGEXIsoOpcycles a ≪≫
      asIso (HomologicalComplex.opcyclesMap (K.ιTruncLE b) a) ≪≫
        (K.truncGEXIsoOpcycles a).symm ≪≫
          (asIso (((K.truncGE a).ιTruncLE b).f a)).symm
  have hπ : K.pOpcycles a ≫ (K.truncGEXIsoOpcycles a).inv = (K.πTruncGE a).f a := by
    rw [← πTruncGE_endpoint_comp_opcyclesChart K a, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have he := interchange_component_eq_of_characteristic K a b a e.hom (by
    calc
      _ = (((K.truncLE b).πTruncGE a).f a ≫
          ((K.truncLE b).truncGEXIsoOpcycles a).hom) ≫
          HomologicalComplex.opcyclesMap (K.ιTruncLE b) a ≫
            (K.truncGEXIsoOpcycles a).inv := by
        dsimp [e]
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      _ = (K.truncLE b).pOpcycles a ≫
          HomologicalComplex.opcyclesMap (K.ιTruncLE b) a ≫
            (K.truncGEXIsoOpcycles a).inv := by
        rw [πTruncGE_endpoint_comp_opcyclesChart]
      _ = ((K.ιTruncLE b).f a ≫ K.pOpcycles a) ≫
          (K.truncGEXIsoOpcycles a).inv := by
        rw [← Category.assoc, HomologicalComplex.p_opcyclesMap]
      _ = (K.ιTruncLE b).f a ≫ (K.πTruncGE a).f a := by
        rw [Category.assoc, hπ])
  rw [he]
  infer_instance

private lemma interchange_component_isIso_upperEndpoint (K : CochainComplex C ℤ)
    (a b : ℤ) (hab : a < b) : IsIso ((smartTruncationInterchange K a b).f b) := by
  letI := retainedLowerComponent_isIso (K.truncLE b) a b hab
  letI := cyclesMap_lowerProjection_isIso K a b hab
  let e : ((K.truncLE b).truncGE a).X b ≅ ((K.truncGE a).truncLE b).X b :=
    (asIso (((K.truncLE b).πTruncGE a).f b)).symm ≪≫ K.truncLEXIsoCycles b ≪≫
      asIso (HomologicalComplex.cyclesMap (K.πTruncGE a) b) ≪≫
        ((K.truncGE a).truncLEXIsoCycles b).symm
  have he := interchange_component_eq_of_characteristic K a b b e.hom (by
    calc
      _ = (K.truncLEXIsoCycles b).hom ≫
          HomologicalComplex.cyclesMap (K.πTruncGE a) b ≫ (K.truncGE a).iCycles b := by
        dsimp [e]
        rw [ιTruncLE_endpoint_eq_cyclesChart_iCycles]
        simp only [Category.assoc, IsIso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
      _ = (K.truncLEXIsoCycles b).hom ≫ (K.iCycles b ≫ (K.πTruncGE a).f b) := by
        rw [HomologicalComplex.cyclesMap_i]
      _ = (K.ιTruncLE b).f b ≫ (K.πTruncGE a).f b := by
        rw [← Category.assoc, ← ιTruncLE_endpoint_eq_cyclesChart_iCycles])
  rw [he]
  infer_instance

private lemma outgoing_zero_of_singleton (K : CochainComplex C ℤ) (n : ℤ)
    [K.IsStrictlyLE n] : (K.sc n).g = 0 := by
  change K.d n ((ComplexShape.up ℤ).next n) = 0
  rw [CochainComplex.next]
  exact (K.isZero_of_isStrictlyLE n (n + 1) (by lia)).eq_zero_of_tgt _

private lemma interchange_component_isIso_singleton (K : CochainComplex C ℤ)
    (a : ℤ) : IsIso ((smartTruncationInterchange K a a).f a) := by
  let A := (K.truncGE a).truncLE a
  let B := (K.truncLE a).truncGE a
  let φ := (HomologicalComplex.shortComplexFunctor C (.up ℤ) a).map
    (smartTruncationInterchange K a a)
  have hfB : (B.sc a).f = 0 := smartInterval_incoming_eq_zero B a
  have hgB : (B.sc a).g = 0 := outgoing_zero_of_singleton B a
  have hfA : (A.sc a).f = 0 := smartInterval_incoming_eq_zero A a
  have hgA : (A.sc a).g = 0 := outgoing_zero_of_singleton A a
  letI : ShortComplex.QuasiIso φ := (ShortComplex.quasiIso_iff φ).2
    (smartTruncationInterchange_homology_isIso K a a a (by lia) (by lia))
  have hl := (ShortComplex.quasiIso_iff_isIso_liftCycles φ hfB hgB hfA).1
    (by infer_instance)
  letI := hl
  letI : IsIso (A.sc a).iCycles := ShortComplex.isIso_iCycles _ hgA
  have he : (A.sc a).liftCycles φ.τ₂ (by rw [φ.comm₂₃, hgB, zero_comp]) ≫
      (A.sc a).iCycles = (smartTruncationInterchange K a a).f a :=
    (A.sc a).liftCycles_i _ _
  rw [← he]
  infer_instance

private lemma interchange_component_isIso_outside (K : CochainComplex C ℤ)
    (a b i : ℤ) (hi : i < a ∨ b < i) : IsIso ((smartTruncationInterchange K a b).f i) := by
  have hA : IsZero (((K.truncGE a).truncLE b).X i) := by
    rcases hi with hi | hi
    · exact ((K.truncGE a).truncLE b).isZero_of_isStrictlyGE a i hi
    · exact ((K.truncGE a).truncLE b).isZero_of_isStrictlyLE b i hi
  have hB : IsZero (((K.truncLE b).truncGE a).X i) := by
    rcases hi with hi | hi
    · exact ((K.truncLE b).truncGE a).isZero_of_isStrictlyGE a i hi
    · exact ((K.truncLE b).truncGE a).isZero_of_isStrictlyLE b i hi
  have he : (smartTruncationInterchange K a b).f i = (hB.iso hA).hom :=
    hB.eq_of_src _ _
  rw [he]
  infer_instance

/-- **The actual interchange component is invertible at every integer degree.**
For integer cochain `K` in abelian `C`, arbitrary cuts `a,b` and degree `i`,
the original interchange map is invertible at the actual term:
\[
 (z_K^{a,b})^i:(\tau_{\ge a}\tau_{\le b}K)^i\simeq
   (\tau_{\le b}\tau_{\ge a}K)^i.
\]
At distinct endpoints this is the native cycle/opcycle comparison; at coincident
cuts it follows from the earned original homology map and actual singleton support.

Source: derived here by the original component characteristic and native endpoint criteria. -/
lemma smartTruncationInterchange_component_isIso (K : CochainComplex C ℤ)
    (a b i : ℤ) : IsIso ((smartTruncationInterchange K a b).f i) := by
  rcases lt_trichotomy i a with hi | rfl | hi
  · exact interchange_component_isIso_outside K a b i (Or.inl hi)
  · rcases lt_trichotomy a b with hab | rfl | hab
    · exact interchange_component_isIso_lowerEndpoint K a b hab
    · exact interchange_component_isIso_singleton K a
    · exact interchange_component_isIso_outside K a b a (Or.inr hab)
  · rcases lt_trichotomy i b with hib | rfl | hib
    · exact interchange_component_isIso_between K a b i hi hib
    · exact interchange_component_isIso_upperEndpoint K a b hi
    · exact interchange_component_isIso_outside K a b i (Or.inr hib)

/-- **The two actual native smart cuts commute for all integer endpoints.**
For any integer cochain `K` in the abelian category `C` and arbitrary integers
`a,b`, including coincident and reversed endpoints, the original canonical map gives
\[
 \tau_{\ge a}\tau_{\le b}K\simeq\tau_{\le b}\tau_{\ge a}K.
\]

Source: derived here from the actual all-degree component proof and native componentwise Iso. -/
lemma smartTruncationInterchange_isIso (K : CochainComplex C ℤ) (a b : ℤ) :
    IsIso (smartTruncationInterchange K a b) := by
  exact HomologicalComplex.isIso_of_components _
    (fun i => smartTruncationInterchange_component_isIso K a b i)

/-- **The all-cut native interchange isomorphism retains the original canonical map.**
For integer cochain `K` in abelian `C` and arbitrary cuts `a,b`, the proved
isomorphism has the actual lift/descent interchange as its hom:
\[
 Z_K^{a,b}:\tau_{\ge a}\tau_{\le b}K\simeq\tau_{\le b}\tau_{\ge a}K,
 \qquad (Z_K^{a,b})_{\mathrm{hom}}=z_K^{a,b}.
\]

Source: the actual interchange map and its proved all-cut isomorphy. -/
noncomputable def smartTruncationInterchangeIso (K : CochainComplex C ℤ) (a b : ℤ) :
    (K.truncLE b).truncGE a ≅ (K.truncGE a).truncLE b := by
  letI := smartTruncationInterchange_isIso K a b
  exact asIso (smartTruncationInterchange K a b)

end CochainComplex
