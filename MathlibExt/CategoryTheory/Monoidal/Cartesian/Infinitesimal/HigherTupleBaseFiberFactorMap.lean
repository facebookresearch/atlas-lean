/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleBaseFiber

/-!
# Maps of wide-pullback base fibers of higher tuples

A family of morphisms between factor rings over a fixed base induces the native carrier
lift into the target wide pullback. The higher-tuple base-fiber equivalences intertwine
this lift and the factor tuple maps, leaving the generalized base tuple unchanged.
-/

public noncomputable section

namespace CategoryTheory.higherInfinitesimalsTuple

open Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj MonObj AddMonObj

universe u v w

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {P Q A : CommRingObjCat C} {R S : I → CommRingObjCat C}
  {f : ∀ i, R i ⟶ A} {g : ∀ i, S i ⟶ A}
  {b : P ⟶ A} {p : ∀ i, P ⟶ R i} {b' : Q ⟶ A} {p' : ∀ i, Q ⟶ S i}
  (hw : ∀ i, (p i).hom ≫ (f i).hom = b.hom)
  {hw' : ∀ i, (p' i).hom ≫ (g i).hom = b'.hom}
  (h' : IsLimit (WidePullbackCone.mk b'.hom (fun i ↦ (p' i).hom) hw'))
  (q : ∀ i, R i ⟶ S i) (over : ∀ i, q i ≫ g i = f i)

include hw over in
private theorem compatible (i : I) : ((p i).hom ≫ (q i).hom) ≫ (g i).hom = b.hom := by
  rw [Category.assoc]
  exact (congrArg (fun r : R i ⟶ A ↦ (p i).hom ≫ r.hom) (over i)).trans (hw i)

private abbrev carrierLift : P.X ⟶ Q.X :=
  WidePullbackCone.IsLimit.lift h' b.hom (fun i ↦ (p i).hom ≫ (q i).hom)
    (compatible hw q over)

private theorem carrierLift_base : carrierLift hw h' q over ≫ b'.hom = b.hom :=
  WidePullbackCone.IsLimit.lift_base h' _ _ _

private theorem carrierLift_π (i : I) :
    carrierLift hw h' q over ≫ (p' i).hom = (p i).hom ≫ (q i).hom :=
  WidePullbackCone.IsLimit.lift_π h' _ _ _ i

private theorem carrierLift_isRingHom : IsRingHom (carrierLift hw h' q over) := by
  refine { zero_hom := ?_, add_hom := ?_, one_hom := ?_, mul_hom := ?_ }
  · apply WidePullbackCone.IsLimit.hom_ext h'
    · change (_ ≫ b'.hom) = (_ ≫ b'.hom)
      simp only [Category.assoc, carrierLift_base, IsAddMonHom.zero_hom]
    · intro i
      change (_ ≫ (p' i).hom) = (_ ≫ (p' i).hom)
      simp only [Category.assoc, carrierLift_π, IsAddMonHom.zero_hom]
  · apply WidePullbackCone.IsLimit.hom_ext h'
    · change (_ ≫ b'.hom) = (_ ≫ b'.hom)
      simp only [Category.assoc, carrierLift_base, IsAddMonHom.add_hom,
        tensorHom_comp_tensorHom_assoc]
    · intro i
      change (_ ≫ (p' i).hom) = (_ ≫ (p' i).hom)
      simp only [Category.assoc, carrierLift_π, IsAddMonHom.add_hom,
        tensorHom_comp_tensorHom_assoc]
  · apply WidePullbackCone.IsLimit.hom_ext h'
    · change (_ ≫ b'.hom) = (_ ≫ b'.hom)
      simp only [Category.assoc, carrierLift_base, IsMonHom.one_hom]
    · intro i
      change (_ ≫ (p' i).hom) = (_ ≫ (p' i).hom)
      simp only [Category.assoc, carrierLift_π, IsMonHom.one_hom]
  · apply WidePullbackCone.IsLimit.hom_ext h'
    · change (_ ≫ b'.hom) = (_ ≫ b'.hom)
      simp only [Category.assoc, carrierLift_base, IsMonHom.mul_hom,
        tensorHom_comp_tensorHom_assoc]
    · intro i
      change (_ ≫ (p' i).hom) = (_ ≫ (p' i).hom)
      simp only [Category.assoc, carrierLift_π, IsMonHom.mul_hom,
        tensorHom_comp_tensorHom_assoc]

private abbrev ringLift : P ⟶ Q where
  hom := carrierLift hw h' q over
  isRingHom := carrierLift_isRingHom hw h' q over

variable (k n : ℕ)
  [HasProduct (fun _ : Fin n ↦ A.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ A.X)]
  [HasTupleEqualizer[A.X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (R i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R i).X)]
  [∀ i, HasTupleEqualizer[(R i).X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (S i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (S i).X)]
  [∀ i, HasTupleEqualizer[(S i).X,k,n]]
  [HasProduct (fun _ : Fin n ↦ P.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P.X)]
  [HasTupleEqualizer[P.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ Q.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ Q.X)]
  [HasTupleEqualizer[Q.X,k,n]]

local notation "L[" X "]" => higherInfinitesimalsTuple X k n

omit [∀ i, HasProduct (fun _ : Fin n ↦ (R i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R i).X)] [∀ i, HasTupleEqualizer[(R i).X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (S i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (S i).X)] [∀ i, HasTupleEqualizer[(S i).X,k,n]] in
private theorem tupleLift_base : map k n (ringLift hw h' q over) ≫ map k n b' = map k n b :=
  (map_comp k n _ _).symm.trans
    (congrArg (map k n) (CommRingObjCat.hom_ext (carrierLift_base hw h' q over)))

omit [HasProduct (fun _ : Fin n ↦ A.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ A.X)]
  [HasTupleEqualizer[A.X,k,n]] in
private theorem tupleLift_π (i : I) :
    map k n (ringLift hw h' q over) ≫ map k n (p' i) = map k n (p i) ≫ map k n (q i) :=
  (map_comp k n _ _).symm.trans
    ((congrArg (map k n) (CommRingObjCat.hom_ext (carrierLift_π hw h' q over i))).trans
      (map_comp k n _ _))

include over in
private theorem tupleOver (i : I) : map k n (q i) ≫ map k n (g i) = map k n (f i) :=
  (map_comp k n _ _).symm.trans (congrArg (map k n) (over i))

variable (h : IsLimit (WidePullbackCone.mk b.hom (fun i ↦ (p i).hom) hw))
  {s : WidePullbackCone (fun i ↦ map k n (f i))} (hs : IsLimit s)
  {s' : WidePullbackCone (fun i ↦ map k n (g i))} (hs' : IsLimit s') {T : C}

local notation "fiber[" h "," hs "]" =>
  widePullbackRingBaseFiberEquiv k n _ _ _ _ h _ hs

include over in
/-- The native carrier lift along a family of ring maps over the fixed base acts on
factor fibers by the corresponding tuple maps. Taking the native inverse of the
transported family agrees with transporting the original inverse. -/
theorem widePullbackRingBaseFiberEquiv_factorMap (a : T ⟶ L[A.X]) :
    ∃ (φ : P ⟶ Q) (hc : ∀ i, ((p i).hom ≫ (q i).hom) ≫ (g i).hom = b.hom)
      (hb : map k n φ ≫ map k n b' = map k n b)
      (hf : ∀ i, map k n (q i) ≫ map k n (g i) = map k n (f i)),
      φ.hom = WidePullbackCone.IsLimit.lift h' b.hom (fun i ↦ (p i).hom ≫ (q i).hom) hc ∧
      (∀ z : {z : T ⟶ L[P.X] // z ≫ map k n b = a},
        fiber[h',hs'] a ⟨z.val ≫ map k n φ, by rw [Category.assoc, hb, z.property]⟩ =
          fun i ↦ ⟨(fiber[h,hs] a z i).val ≫ map k n (q i),
            by rw [Category.assoc, hf i, (fiber[h,hs] a z i).property]⟩) ∧
      (∀ x : ∀ i, {x : T ⟶ L[(R i).X] // x ≫ map k n (f i) = a},
        ((fiber[h',hs'] a).symm (fun i ↦ ⟨(x i).val ≫ map k n (q i),
          by rw [Category.assoc, hf i, (x i).property]⟩)).val =
        ((fiber[h,hs] a).symm x).val ≫ map k n φ) := by
  refine ⟨ringLift hw h' q over, compatible hw q over, tupleLift_base hw h' q over k n,
    tupleOver q over k n, rfl, ?_, ?_⟩
  · intro z
    funext i
    apply Subtype.ext
    simp only [widePullbackRingBaseFiberEquiv_apply, Category.assoc, tupleLift_π]
  · intro x
    let e := widePullbackRingIso k n f b p hw h s hs
    let e' := widePullbackRingIso k n g b' p' hw' h' s' hs'
    let φ := map k n (ringLift hw h' q over)
    let t := WidePullbackCone.IsLimit.lift hs' s.base (fun i ↦ s.π i ≫ map k n (q i))
      (fun i ↦ by rw [Category.assoc, tupleOver q over k n i, s.condition i])
    have tb : t ≫ s'.base = s.base := WidePullbackCone.IsLimit.lift_base hs' _ _ _
    have tp (i : I) : t ≫ s'.π i = s.π i ≫ map k n (q i) :=
      WidePullbackCone.IsLimit.lift_π hs' _ _ _ i
    have eb : e.hom ≫ s.base = map k n b := widePullbackRingIso_hom_base k n f b p hw h s hs
    have eb' : e'.hom ≫ s'.base = map k n b' :=
      widePullbackRingIso_hom_base k n g b' p' hw' h' s' hs'
    have ep (i : I) : e.hom ≫ s.π i = map k n (p i) :=
      widePullbackRingIso_hom_π k n f b p hw h s hs i
    have ep' (i : I) : e'.hom ≫ s'.π i = map k n (p' i) :=
      widePullbackRingIso_hom_π k n g b' p' hw' h' s' hs' i
    have square : e.hom ≫ t = φ ≫ e'.hom := by
      apply WidePullbackCone.IsLimit.hom_ext hs'
      · rw [Category.assoc, Category.assoc, tb, eb, eb']
        exact (tupleLift_base hw h' q over k n).symm
      · intro i
        rw [Category.assoc, Category.assoc, tp, ep', ← Category.assoc e.hom, ep]
        exact (tupleLift_π hw h' q over k n i).symm
    let z := WidePullbackCone.IsLimit.lift hs a (fun i ↦ (x i).val) (fun i ↦ (x i).property)
    let z' := WidePullbackCone.IsLimit.lift hs' a (fun i ↦ (x i).val ≫ map k n (q i))
      (fun i ↦ by rw [Category.assoc, tupleOver q over k n i, (x i).property])
    simp only [widePullbackRingBaseFiberEquiv_symm_val]
    change z' ≫ e'.inv = (z ≫ e.inv) ≫ φ
    apply (cancel_mono e'.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← square, Iso.inv_hom_id_assoc]
    apply WidePullbackCone.IsLimit.hom_ext hs'
    · rw [WidePullbackCone.IsLimit.lift_base, Category.assoc, tb]
      exact (WidePullbackCone.IsLimit.lift_base hs _ _ _).symm
    · intro i
      rw [WidePullbackCone.IsLimit.lift_π, Category.assoc, tp, ← Category.assoc z,
        WidePullbackCone.IsLimit.lift_π]

end CategoryTheory.higherInfinitesimalsTuple
