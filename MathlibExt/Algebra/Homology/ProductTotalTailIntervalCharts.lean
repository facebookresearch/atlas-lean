/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalTailSpectralObject
public import Mathlib.Tactic

/-!
# Original product-tail interval chart naturality

The existing quotient chart intertwines every native morphism of
integer intervals with the original computed band map. All four
natural cutoff inequalities come from the interval arrows themselves.
The proof uses the original native tail maps and cokernel maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject HomologicalComplex Opposite

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))

local notation "K" => (M.total (.down ℤ)).unop
local notation "X" => productTotalNatFamily M
local notation "χ" => productTotalNatTermIso M hneg
local notation "b" => productTotalNatDiagonal M
local notation "a" => productTotalNatEarlier M
local notation "hr" => productTotalNatDifferential_rows M hneg
local notation "F" => productTotalNativeTailFunctor M hneg
local notation "lo" S => (S.obj' 1 : ℤ).toNat
local notation "hi" S => (S.obj' 0 : ℤ).toNat

/-- Every native interval square retains the original computed product-band map. -/
theorem productTotalTailIntervalQuotientIso_naturality
    (S T : ComposableArrows (OrderDual ℤ) 1) (φ : S ⟶ T) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    let hS : lo S ≤ hi S := by
      have h : (S.obj' 1 : ℤ) ≤ (S.obj' 0 : ℤ) := leOfHom S.hom
      omega
    let hT : lo T ≤ hi T := by
      have h : (T.obj' 1 : ℤ) ≤ (T.obj' 0 : ℤ) := leOfHom T.hom
      omega
    let h₀ : hi T ≤ hi S := by
      have h : (T.obj' 0 : ℤ) ≤ (S.obj' 0 : ℤ) := leOfHom (app' φ 0)
      omega
    let h₁ : lo T ≤ lo S := by
      have h : (T.obj' 1 : ℤ) ≤ (S.obj' 1 : ℤ) := leOfHom (app' φ 1)
      omega
    (productTotalTailIntervalQuotientIso M hneg S).hom ≫
        countableProductBandIntervalMap K X χ b a hr
          (lo S) (hi S) hS (lo T) (hi T) hT h₁ h₀ =
      (intervalQuotientFunctor F).map φ ≫
        (productTotalTailIntervalQuotientIso M hneg T).hom := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  let hS : lo S ≤ hi S := by
    have h : (S.obj' 1 : ℤ) ≤ (S.obj' 0 : ℤ) := leOfHom S.hom
    omega
  let hT : lo T ≤ hi T := by
    have h : (T.obj' 1 : ℤ) ≤ (T.obj' 0 : ℤ) := leOfHom T.hom
    omega
  let h₀ : hi T ≤ hi S := by
    have h : (T.obj' 0 : ℤ) ≤ (S.obj' 0 : ℤ) := leOfHom (app' φ 0)
    omega
  let h₁ : lo T ≤ lo S := by
    have h : (T.obj' 1 : ℤ) ≤ (S.obj' 1 : ℤ) := leOfHom (app' φ 1)
    omega
  let t (l u : ℕ) (h : l ≤ u) := countableProductTailMap K X χ b a hr l u h
  let q (l u : ℕ) (h : l ≤ u) := countableProductTailQuotientIso K X χ b a hr l u h
  let w := countableProductTailMap_interval_square K X χ b a hr
    (lo S) (hi S) hS (lo T) (hi T) hT h₁ h₀
  change (q (lo S) (hi S) hS).hom ≫
      ((q (lo S) (hi S) hS).inv ≫
        (cokernel.map (t (lo S) (hi S) hS) (t (lo T) (hi T) hT)
          (t (hi T) (hi S) h₀) (t (lo T) (lo S) h₁) w ≫
            (q (lo T) (hi T) hT).hom)) =
    cokernel.map (t (lo S) (hi S) hS) (t (lo T) (hi T) hT)
      (t (hi T) (hi S) h₀) (t (lo T) (lo S) h₁) w ≫ (q (lo T) (hi T) hT).hom
  rw [Iso.hom_inv_id_assoc]

/-- Native spectral-object interval maps are homology of the original computed band maps. -/
theorem productTotalTailIntervalHomologyIso_naturality
    (n : ℤ) (S T : ComposableArrows (OrderDual ℤ) 1) (φ : S ⟶ T) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    let hS : lo S ≤ hi S := by
      have h : (S.obj' 1 : ℤ) ≤ (S.obj' 0 : ℤ) := leOfHom S.hom
      omega
    let hT : lo T ≤ hi T := by
      have h : (T.obj' 1 : ℤ) ≤ (T.obj' 0 : ℤ) := leOfHom T.hom
      omega
    let h₀ : hi T ≤ hi S := by
      have h : (T.obj' 0 : ℤ) ≤ (S.obj' 0 : ℤ) := leOfHom (app' φ 0)
      omega
    let h₁ : lo T ≤ lo S := by
      have h : (T.obj' 1 : ℤ) ≤ (S.obj' 1 : ℤ) := leOfHom (app' φ 1)
      omega
    (productTotalTailIntervalHomologyIso M hneg n S).hom ≫
        homologyMap (countableProductBandIntervalMap K X χ b a hr
          (lo S) (hi S) hS (lo T) (hi T) hT h₁ h₀) n =
      ((productTotalNativeSpectralObject M hneg).H n).map φ ≫
        (productTotalTailIntervalHomologyIso M hneg n T).hom := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  have h := congrArg (fun f => homologyMap f n)
    (productTotalTailIntervalQuotientIso_naturality M hneg S T φ)
  simpa only [homologyMap_comp] using h

end HomologicalComplex₂
