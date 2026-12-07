/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleBaseFiberFactorMap

/-!
# Injectivity and surjectivity on wide-pullback base fibers

At an attained source base, injectivity is detected by the factor fibers; at
an attained target base, surjectivity is detected there. The corresponding
condition is vacuous if the indicated wide-pullback fiber is empty.
-/

public noncomputable section

namespace CategoryTheory.higherInfinitesimalsTuple

open Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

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

variable (h : IsLimit (WidePullbackCone.mk b.hom (fun i ↦ (p i).hom) hw))
  {s : WidePullbackCone (fun i ↦ map k n (f i))} (hs : IsLimit s)
  {s' : WidePullbackCone (fun i ↦ map k n (g i))} (hs' : IsLimit s') {T : C}

local notation "fiber[" h "," hs "]" =>
  widePullbackRingBaseFiberEquiv k n _ _ _ _ h _ hs

local notation "Src[" a "]" => {z : T ⟶ L[P.X] // z ≫ map k n b = a}
local notation "Tgt[" a "]" => {z : T ⟶ L[Q.X] // z ≫ map k n b' = a}
local notation "SrcAt[" a "," i "]" => {z : T ⟶ L[CommRingObjCat.X (R i)] // z ≫ map k n (f i) = a}
local notation "TgtAt[" a "," i "]" => {z : T ⟶ L[CommRingObjCat.X (S i)] // z ≫ map k n (g i) = a}

include h hs hs' over in
/-- For the native fixed-base carrier lift and its factor maps, injectivity is
factorwise when the source fiber is inhabited, and surjectivity is factorwise
when the target fiber is inhabited. These conditions are exact, including empty fibers. -/
theorem widePullbackRingBaseFiber_factorMap_injective_surjective (a : T ⟶ L[A.X]) :
    ∃ (φ : P ⟶ Q) (hc : ∀ i, ((p i).hom ≫ (q i).hom) ≫ (g i).hom = b.hom)
      (hb : map k n φ ≫ map k n b' = map k n b)
      (hf : ∀ i, map k n (q i) ≫ map k n (g i) = map k n (f i)),
      φ.hom = WidePullbackCone.IsLimit.lift h' b.hom (fun i ↦ (p i).hom ≫ (q i).hom) hc ∧
      let induced (z : Src[a]) : Tgt[a] :=
        ⟨z.val ≫ map k n φ, by rw [Category.assoc, hb, z.property]⟩
      let factor (i : I) (z : SrcAt[a,i]) : TgtAt[a,i] :=
        ⟨z.val ≫ map k n (q i), by rw [Category.assoc, hf i, z.property]⟩
      (Function.Injective induced ↔ Nonempty Src[a] → ∀ i, Function.Injective (factor i)) ∧
        (Function.Surjective induced ↔ Nonempty Tgt[a] → ∀ i, Function.Surjective (factor i)) := by
  obtain ⟨φ, hc, hb, hf, hφ, natural, _⟩ :=
    widePullbackRingBaseFiberEquiv_factorMap hw h' q over k n h hs hs' a
  refine ⟨φ, hc, hb, hf, hφ, ?_⟩
  dsimp only
  let e := fiber[h,hs] a
  let d := fiber[h',hs'] a
  let induced (z : Src[a]) : Tgt[a] := ⟨z.val ≫ map k n φ, by rw [Category.assoc, hb, z.property]⟩
  let factor (i : I) (z : SrcAt[a,i]) : TgtAt[a,i] :=
    ⟨z.val ≫ map k n (q i), by rw [Category.assoc, hf i, z.property]⟩
  have square (z : Src[a]) : d (induced z) = Pi.map factor (e z) := natural z
  change (Function.Injective induced ↔ Nonempty Src[a] → ∀ i, Function.Injective (factor i)) ∧
    (Function.Surjective induced ↔ Nonempty Tgt[a] → ∀ i, Function.Surjective (factor i))
  constructor
  · constructor
    · rintro hinj ⟨sample⟩
      have (i : I) : Nonempty SrcAt[a,i] := ⟨e sample i⟩
      apply Pi.map_injective.mp
      intro x y hxy
      have eq : induced (e.symm x) = induced (e.symm y) := by
        apply d.injective
        simpa only [square, e.apply_symm_apply] using hxy
      simpa only [e.apply_symm_apply] using congrArg e (hinj eq)
    · intro factors x y hxy
      apply e.injective
      apply Function.Injective.piMap (factors ⟨x⟩)
      rw [← square, ← square, hxy]
  · constructor
    · rintro hsurj ⟨sample⟩ i y
      classical
      let family := Function.update (d sample) i y
      obtain ⟨x, hx⟩ := hsurj (d.symm family)
      refine ⟨e x i, ?_⟩
      have eq : Pi.map factor (e x) = family := by
        rw [← square, hx, d.apply_symm_apply]
      exact (congrFun eq i).trans (Function.update_self i y (d sample))
    · intro factors y
      obtain ⟨x, hx⟩ := Function.Surjective.piMap (factors ⟨y⟩) (d y)
      refine ⟨e.symm x, d.injective ?_⟩
      simpa only [square, e.apply_symm_apply] using hx

end CategoryTheory.higherInfinitesimalsTuple
