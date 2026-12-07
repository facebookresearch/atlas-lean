/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import Mathlib.CategoryTheory.Bicategory.EqToHom
import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified
import MathlibExt.CategoryTheory.Bicategory.EqToHom

/-!
# Read the two structural bookends of the original reflection

Each path retains the original equality-induced transformations,
their transports, and the complete comparison. Removing the equality
boundary leaves the corresponding ordinary unitor.
-/

noncomputable section
universe u v w

open CategoryTheory Bicategory
open scoped Bicategory

namespace CategoryTheory.Bicategory.ReflectionBookendStructural

variable {M : Type u} [Bicategory.{w, v} M]

/-- The complete original right corridor with both equality paths. -/
def rightCorridor {x x' y y' : M} (e : x = x') (p : y = y')
    (a : x ⟶ x') (ha : a = eqToHom e)
    (d : x' ⟶ y') (b : x ⟶ y) (hb : HEq b d)
    (r : y' ⟶ x) (c : y ⟶ x) (hc : HEq r c)
    (l : x ⟶ y') (hl : l = a ≫ d) (k : x ⟶ x) (hk : b ≫ c = k) : l ≫ r ≅ k :=
  let q := eqToHom p
  let q' := eqToHom p.symm
  let transport := transportIsoOfHEq e p ha rfl (Iso.refl b) hb
  let first := eqToIso hl ≪≫ transport.symm
  let back := (ρ_ r).symm ≪≫
    transportIsoOfHEq p.symm rfl (x := q') (y := 𝟙 x) rfl rfl (Iso.refl r) hc
  let cancelPair : q ≫ q' ≅ 𝟙 y := (eqToHomTransIso p p.symm).symm
  let tail := (α_ q q' c).symm ≪≫ whiskerRightIso cancelPair c ≪≫ λ_ c
  (whiskerRightIso first r ≪≫ whiskerLeftIso (b ≫ q) back ≪≫
    α_ b q (q' ≫ c) ≪≫ whiskerLeftIso b tail) ≪≫ eqToIso hk

private theorem right_refl {x y : M} (b : x ⟶ y) (c : y ⟶ x) :
    rightCorridor rfl rfl (𝟙 x) rfl b b HEq.rfl c c HEq.rfl (𝟙 x ≫ b) rfl (b ≫ c) rfl =
      whiskerRightIso (λ_ b) c := by
  let j : y ⟶ y := 𝟙 y
  let i : x ⟶ x := 𝟙 x
  let bridge : b ≫ j ≅ i ≫ b :=
    whiskerLeftIso b (Iso.refl j) ≪≫ whiskerRightIso (Iso.refl b) j ≪≫
      (ρ_ b ≪≫ (λ_ b).symm) ≪≫ whiskerRightIso (Iso.refl i).symm b
  let back : c ≅ j ≫ c :=
    (ρ_ c).symm ≪≫ (whiskerLeftIso c (Iso.refl i) ≪≫ whiskerRightIso (Iso.refl c) i ≪≫
      (ρ_ c ≪≫ (λ_ c).symm) ≪≫ whiskerRightIso (Iso.refl j).symm c)
  change (whiskerRightIso (Iso.refl (i ≫ b) ≪≫ bridge.symm) c ≪≫
    whiskerLeftIso (b ≫ j) back ≪≫ α_ b j (j ≫ c) ≪≫
    whiskerLeftIso b ((α_ j j c).symm ≪≫ whiskerRightIso (λ_ j) c ≪≫ λ_ c)) ≪≫
    Iso.refl (b ≫ c) = whiskerRightIso (λ_ b) c
  apply Iso.ext
  dsimp only [i, j, bridge, back, Iso.trans, Iso.refl, Iso.symm, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The original right corridor has its entire left-unitor readback. -/
theorem right_readback {x x' y y' : M} (e : x = x') (p : y = y')
    (a : x ⟶ x') (ha : a = eqToHom e)
    (d : x' ⟶ y') (b : x ⟶ y) (hb : HEq b d)
    (r : y' ⟶ x) (c : y ⟶ x) (hc : HEq r c)
    (l : x ⟶ y') (hl : l = a ≫ d) (k : x ⟶ x) (hk : b ≫ c = k) :
    HEq (rightCorridor e p a ha d b hb r c hc l hl k hk) (whiskerRightIso (λ_ b) c) := by
  cases e
  cases p
  cases ha
  cases eq_of_heq hb
  cases eq_of_heq hc
  cases hl
  cases hk
  exact heq_of_eq (right_refl _ _)

/-- The complete original left corridor across the two consecutive equality paths. -/
def leftCorridor {x x' y y' y'' : M} (e : x' = x) (p : y = y') (q : y' = y'')
    (a : x' ⟶ x) (ha : a = eqToHom e)
    (l : y' ⟶ x') (b : y'' ⟶ x) (hb : HEq l b)
    (l' : y ⟶ x) (hl' : HEq l' (l ≫ a))
    (b' : y ⟶ x) (hb' : HEq b' b)
    (r : x ⟶ y) (c : x ⟶ y'') (hc : HEq r c)
    (k : x ⟶ x) (hk : c ≫ b = k) : r ≫ l' ≅ k :=
  let p₀ := eqToHom p
  let q₀ := eqToHom q
  let pq := eqToHom (p.trans q)
  let raw := eqToIso (congrArg (fun w => l ≫ w) ha) ≪≫ isoCompEqToHomOfHEq q e hb
  let boundary := (ρ_ l').symm ≪≫ isoCompEqToHomOfHEq p rfl hl'
  let tail := (isoCompEqToHomOfHEq (p.trans q) rfl hb').symm ≪≫ ρ_ b'
  let cap := boundary ≪≫ whiskerLeftIso p₀ raw ≪≫ (α_ p₀ q₀ b).symm ≪≫
    whiskerRightIso (eqToHomTransIso p q).symm b ≪≫ tail
  let head := isoCompEqToHomOfHEq rfl (p.trans q) hc ≪≫ λ_ c
  whiskerLeftIso r cap ≪≫ whiskerLeftIso r tail.symm ≪≫
    (α_ r pq b).symm ≪≫ whiskerRightIso head b ≪≫ eqToIso hk

private theorem left_refl {x y : M} (b : y ⟶ x) (c : x ⟶ y) :
    leftCorridor rfl rfl rfl (𝟙 x) rfl b b HEq.rfl (b ≫ 𝟙 x) HEq.rfl
      b HEq.rfl c c HEq.rfl (c ≫ b) rfl = whiskerLeftIso c (ρ_ b) := by
  let i : x ⟶ x := 𝟙 x
  let j : y ⟶ y := 𝟙 y
  let raw : b ≫ i ≅ j ≫ b := Iso.refl (b ≫ i) ≪≫ (ρ_ b ≪≫ (λ_ b).symm)
  let boundary : b ≫ i ≅ j ≫ (b ≫ i) :=
    (ρ_ (b ≫ i)).symm ≪≫ (ρ_ (b ≫ i) ≪≫ (λ_ (b ≫ i)).symm)
  let tail : j ≫ b ≅ b := (ρ_ b ≪≫ (λ_ b).symm).symm ≪≫ ρ_ b
  let cap : b ≫ i ≅ b := boundary ≪≫ whiskerLeftIso j raw ≪≫ (α_ j j b).symm ≪≫
    whiskerRightIso (λ_ j) b ≪≫ tail
  let head : c ≫ j ≅ c := (ρ_ c ≪≫ (λ_ c).symm) ≪≫ λ_ c
  change whiskerLeftIso c cap ≪≫ whiskerLeftIso c tail.symm ≪≫
    (α_ c j b).symm ≪≫ whiskerRightIso head b ≪≫ Iso.refl (c ≫ b) = whiskerLeftIso c (ρ_ b)
  apply Iso.ext
  dsimp only [i, j, raw, boundary, tail, cap, head, Iso.trans, Iso.refl, Iso.symm, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The same actual left corridor has its complete right-unitor readback. -/
theorem left_readback {x x' y y' y'' : M} (e : x' = x) (p : y = y') (q : y' = y'')
    (a : x' ⟶ x) (ha : a = eqToHom e)
    (l : y' ⟶ x') (b : y'' ⟶ x) (hb : HEq l b)
    (l' : y ⟶ x) (hl' : HEq l' (l ≫ a))
    (b' : y ⟶ x) (hb' : HEq b' b)
    (r : x ⟶ y) (c : x ⟶ y'') (hc : HEq r c)
    (k : x ⟶ x) (hk : c ≫ b = k) :
    HEq (leftCorridor e p q a ha l b hb l' hl' b' hb' r c hc k hk) (whiskerLeftIso c (ρ_ b)) := by
  cases e
  cases p
  cases q
  cases ha
  cases eq_of_heq hb
  cases eq_of_heq hl'
  cases eq_of_heq hb'
  cases eq_of_heq hc
  cases hk
  exact heq_of_eq (left_refl _ _)

end CategoryTheory.Bicategory.ReflectionBookendStructural
