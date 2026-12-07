/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.GradedHomology.CyclesTensorConnecting
public import MathlibExt.Algebra.Homology.HomologicalComplex.FlatCyclesComplexSequence
public import MathlibExt.Algebra.Homology.ShortComplex.CokernelIsoComparison

/-!
# The canonical Künneth comparison for flat nonnegative complexes

Flat terms and flat native homology earn invertibility of the actual
graded homology tensorator. The zero-differential cycle and image end
complexes have flat terms. Their actual tensorators compare the graded
boundary sequence to the native tensor long exact sequence, and the
canonical cokernel comparison identifies the remaining map.

Projective terms supply the required flatness without projective
homology, finite generation, or a chosen output comparison.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ModuleCat.UniverseTensor

universe u v

namespace HomologicalComplex.GradedHomology.FlatKunneth

variable {R : Type u} [CommRing R]
local notation "MC" => ModuleCat.{max u v} R
local notation "Ch" => ChainComplex MC ℕ
local notation "H" => GradedHomology.homologyFunctor (V := MC)

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)

variable (K L : Ch)
  (hK : ∀ n : ℕ, Module.Flat R (K.X n))
  (hHK : ∀ n : ℕ, Module.Flat R (K.homology n))
  (hL : ∀ n : ℕ, Module.Flat R (L.X n))
  (hHL : ∀ n : ℕ, Module.Flat R (L.homology n))

/-- The actual graded boundary sequence tensored with the second homology object. -/
def tensorBoundarySource (n : ℕ) : ShortComplex MC :=
  ((cyclesBoundaryGradedSequence K).map (tensorRight (H.obj L))).map
    (GradedObject.eval (C := MC) n)

/-- Flat second homology components make the actual source sequence short exact. -/
theorem tensorBoundarySource_shortExact (n : ℕ) : (tensorBoundarySource K L n).ShortExact :=
  (GradedObject.tensorRight_map_shortExact_of_flat_components (cyclesBoundaryGradedSequence K)
    (cyclesBoundaryGradedSequence_shortExact K) (H.obj L) hHL).map_of_exact
      (GradedObject.eval (C := MC) n)

/-- The native tensor connecting map is monic by the two earned endpoint tensorators. -/
theorem cyclesTensorSequence_δ_mono (n : ℕ) :
    Mono ((cyclesTensorSequence_shortExact K L hL).δ (n + 1) n rfl) := by
  let O := outgoingImageZeroComplex K
  let Z := cyclesZeroComplex K
  let t := GradedObject.tensorNatSuccIso (H.obj O) (H.obj L)
    (outgoingImageZeroComplex_homology_zero K) n
  letI : IsIso (GradedHomology.tensorator O L (n + 1)) :=
    tensorator_component_isIso_of_zeroDifferential_flat O L (fun _ _ => rfl)
      (outgoingImageZeroComplex_terms_flat K hK hHK) (n + 1)
  letI : IsIso (GradedHomology.tensorator Z L n) :=
    tensorator_component_isIso_of_zeroDifferential_flat Z L (fun _ _ => rfl)
      (cyclesZeroComplex_terms_flat K hK hHK) n
  letI : Mono (((cyclesBoundaryGradedSequence K).f ⊗ₘ 𝟙 (H.obj L)) n) := by
    rw [tensorHom_id]
    exact (tensorBoundarySource_shortExact K L hHL n).mono_f
  have hd : (cyclesTensorSequence_shortExact K L hL).δ (n + 1) n rfl =
      inv (GradedHomology.tensorator O L (n + 1)) ≫ t.inv ≫
        ((cyclesBoundaryGradedSequence K).f ⊗ₘ 𝟙 (H.obj L)) n ≫
          GradedHomology.tensorator Z L n := by
    apply (cancel_epi (t.hom ≫ GradedHomology.tensorator O L (n + 1))).mp
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
    exact tensorator_cyclesTensor_δ K L hL n
  rw [hd]
  infer_instance

private theorem cyclesTensorProjection_homology_zero (n : ℕ) :
    HomologicalComplex.homologyMap (cyclesTensorSequence K L).g n = 0 := by
  cases n with
  | zero =>
      let O := outgoingImageZeroComplex K
      letI : IsIso (GradedHomology.tensorator O L 0) :=
        tensorator_component_isIso_of_zeroDifferential_flat O L (fun _ _ => rfl)
          (outgoingImageZeroComplex_terms_flat K hK hHK) 0
      have hSource : IsZero ((H.obj O ⊗ H.obj L) 0) := by
        apply (IsZero.iff_id_eq_zero _).mpr
        apply GradedObject.Monoidal.tensorObj_ext
        intro p q h
        have hp : p = 0 := by omega
        have hq : q = 0 := by omega
        subst p q
        exact ((tensorRight ((H.obj L) 0)).map_isZero
          (outgoingImageZeroComplex_homology_zero K)).eq_of_src _ _
      have hTarget := IsZero.of_epi (GradedHomology.tensorator O L 0) hSource
      exact hTarget.eq_of_tgt _ _
  | succ n =>
      letI : Mono ((cyclesTensorSequence_shortExact K L hL).δ (n + 1) n rfl) :=
        cyclesTensorSequence_δ_mono K L hK hHK hL hHL n
      exact zero_of_comp_mono _ ((cyclesTensorSequence_shortExact K L hL).comp_δ (n + 1) n rfl)

/-- The actual native tensor-cycle quotient is epic in every degree. -/
theorem cyclesTensorInclusion_homology_epi (n : ℕ) :
    Epi (HomologicalComplex.homologyMap (cyclesTensorSequence K L).f n) := by
  let S := (cyclesTensorSequence K L).map
    (HomologicalComplex.homologyFunctor MC (ComplexShape.down ℕ) n)
  have hS : S.Exact := (cyclesTensorSequence_shortExact K L hL).homology_exact₂ n
  have hg : S.g = 0 := cyclesTensorProjection_homology_zero K L hK hHK hL hHL n
  exact (S.exact_iff_epi hg).mp hS

/-- The actual tensor boundary and quotient maps form a short exact sequence of native homology. -/
def tensorBoundaryTarget (n : ℕ) : ShortComplex MC :=
  ShortComplex.mk ((cyclesTensorSequence_shortExact K L hL).δ (n + 1) n rfl)
    (HomologicalComplex.homologyMap (cyclesTensorSequence K L).f n)
    ((cyclesTensorSequence_shortExact K L hL).δ_comp (n + 1) n rfl)

/-- The target short exactness is earned from the native tensor long exact sequence. -/
theorem tensorBoundaryTarget_shortExact (n : ℕ) : (tensorBoundaryTarget K L hL n).ShortExact where
  exact := (cyclesTensorSequence_shortExact K L hL).homology_exact₁ (n + 1) n rfl
  mono_f := cyclesTensorSequence_δ_mono K L hK hHK hL hHL n
  epi_g := cyclesTensorInclusion_homology_epi K L hK hHK hL hHL n

/-- Both actual cokernel sequences compare through the existing canonical tensorator. -/
def tensorBoundaryComparison (n : ℕ) : tensorBoundarySource K L n ⟶ tensorBoundaryTarget K L hL n where
  τ₁ := GradedObject.tensorNatSucc (H.obj (outgoingImageZeroComplex K)) (H.obj L) n ≫
    GradedHomology.tensorator (outgoingImageZeroComplex K) L (n + 1)
  τ₂ := GradedHomology.tensorator (cyclesZeroComplex K) L n
  τ₃ := GradedHomology.tensorator K L n
  comm₁₂ := by
    change (((cyclesBoundaryGradedSequence K).f ▷ H.obj L) n) ≫
      GradedHomology.tensorator (cyclesZeroComplex K) L n = _
    rw [← tensorHom_id]
    simpa only [Category.assoc] using (tensorator_cyclesTensor_δ K L hL n).symm
  comm₂₃ := by
    change (((H.map (cyclesComplexSequence K).f) ▷ H.obj L) n) ≫
      GradedHomology.tensorator K L n = _
    rw [← tensorHom_id]
    have h := congrFun (GradedHomology.tensorator_naturality
      (cyclesComplexSequence K).f (𝟙 L)) n
    simpa only [Functor.map_id] using h

/-- Flat terms and flat native homology earn invertibility of every canonical tensorator component. -/
theorem tensorator_component_isIso_of_flat (n : ℕ) : IsIso (GradedHomology.tensorator K L n) := by
  let φ := tensorBoundaryComparison K L hL n
  letI : IsIso (GradedHomology.tensorator (outgoingImageZeroComplex K) L (n + 1)) :=
    tensorator_component_isIso_of_zeroDifferential_flat (outgoingImageZeroComplex K) L
      (fun _ _ => rfl) (outgoingImageZeroComplex_terms_flat K hK hHK) (n + 1)
  letI : IsIso (GradedHomology.tensorator (cyclesZeroComplex K) L n) :=
    tensorator_component_isIso_of_zeroDifferential_flat (cyclesZeroComplex K) L
      (fun _ _ => rfl) (cyclesZeroComplex_terms_flat K hK hHK) n
  letI : IsIso φ.τ₁ := by
    change IsIso (GradedObject.tensorNatSucc (H.obj (outgoingImageZeroComplex K)) (H.obj L) n ≫
      GradedHomology.tensorator (outgoingImageZeroComplex K) L (n + 1))
    let e := GradedObject.tensorNatSuccIso (H.obj (outgoingImageZeroComplex K)) (H.obj L)
      (outgoingImageZeroComplex_homology_zero K) n
    change IsIso (e.hom ≫ GradedHomology.tensorator (outgoingImageZeroComplex K) L (n + 1))
    infer_instance
  letI : IsIso φ.τ₂ := inferInstanceAs (IsIso (GradedHomology.tensorator (cyclesZeroComplex K) L n))
  exact ShortComplex.isIso₃_of_shortExact_of_isIso₁₂ φ
    (tensorBoundarySource_shortExact K L hHL n) (tensorBoundaryTarget_shortExact K L hK hHK hL hHL n)

/-- The actual graded tensorator is a Künneth isomorphism under the explicit flat hypotheses. -/
theorem tensorator_isIso_of_flat : IsIso (GradedHomology.tensorator K L) := by
  letI : ∀ n : ℕ, IsIso (GradedHomology.tensorator K L n) :=
    tensorator_component_isIso_of_flat K L hK hHK hL hHL
  let e : H.obj K ⊗ H.obj L ≅ H.obj (K ⊗ L) :=
    GradedObject.isoMk _ _ (fun n => asIso (GradedHomology.tensorator K L n))
  change IsIso e.hom
  infer_instance

/-- Projective actual terms and flat homology earn the same native comparison, with all worlds retained. -/
theorem tensorator_isIso_of_projective_terms_flat_homology
    (hP : ∀ n : ℕ, Projective (K.X n))
    (hQ : ∀ n : ℕ, Projective (L.X n)) : IsIso (GradedHomology.tensorator K L) :=
  tensorator_isIso_of_flat K L (terms_flat_of_projective K hP) hHK
    (terms_flat_of_projective L hQ) hHL

end HomologicalComplex.GradedHomology.FlatKunneth
