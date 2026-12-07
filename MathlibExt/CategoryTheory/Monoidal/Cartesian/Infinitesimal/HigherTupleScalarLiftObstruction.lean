/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleRingMap
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Scalar lifts need not be joint lifts

Killing the mixed term in the iterated dual numbers over `ZMod 2` preserves surjectivity
on one-coordinate first-order points. In the target the two axes have zero mixed product.
In any pair of their lifts, the coefficient of the mixed term in the product is one.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped MonObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple.MixedTerm

local notation "K" => ZMod 2
local notation "E" => TrivSqZeroExt K K

local notation "Source" => TrivSqZeroExt E E
local notation "Target" => TrivSqZeroExt K (K × K)

/-- Forget the coefficient of the mixed term, keeping the constant and both linear terms. -/
def drop : Source →+* Target where
  toFun x := ⟨x.fst.fst, (x.fst.snd, x.snd.fst)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

local notation "firstAxis" => (TrivSqZeroExt.inr (1, 0) : Target)
local notation "secondAxis" => (TrivSqZeroExt.inr (0, 1) : Target)

private theorem scalar_square (a : Target) (ha : a * a = 0) :
    ∃ s : Source, drop s = a ∧ s * s = 0 := by
  have h : a.fst * a.fst = 0 := congrArg TrivSqZeroExt.fst ha
  have h0 := (by decide : ∀ a : K, a * a = 0 → a = 0) _ h
  let s : Source := ⟨⟨0, a.snd.1⟩, ⟨a.snd.2, 0⟩⟩
  refine ⟨s, ?_, ?_⟩
  · apply TrivSqZeroExt.ext
    · exact h0.symm
    · rfl
  · have cancel : ∀ b c : K, b * c + c * b = 0 := by decide
    have hsa : s.fst.fst = 0 := rfl
    have hsb : s.fst.snd = a.snd.1 := rfl
    have hsc : s.snd.fst = a.snd.2 := rfl
    apply TrivSqZeroExt.ext
    · apply TrivSqZeroExt.ext
      · simp [hsa]
      · simp [TrivSqZeroExt.snd_mul, smul_eq_mul, hsa]
    · apply TrivSqZeroExt.ext
      · simp [TrivSqZeroExt.snd_mul, smul_eq_mul, hsa]
      · simp [TrivSqZeroExt.snd_mul, smul_eq_mul, hsa, hsb, hsc, cancel]

private theorem mixed_nonzero {s t : Source} (hs : drop s = firstAxis)
    (ht : drop t = secondAxis) : s * t ≠ 0 := by
  have hsa : s.fst.fst = 0 := congrArg TrivSqZeroExt.fst hs
  have hsb : s.fst.snd = 1 := congrArg (fun a : Target ↦ a.snd.1) hs
  have hsc : s.snd.fst = 0 := congrArg (fun a : Target ↦ a.snd.2) hs
  have hta : t.fst.fst = 0 := congrArg TrivSqZeroExt.fst ht
  have htb : t.fst.snd = 0 := congrArg (fun a : Target ↦ a.snd.1) ht
  have htc : t.snd.fst = 1 := congrArg (fun a : Target ↦ a.snd.2) ht
  have h : (s * t).snd.snd = 1 := by
    simp [TrivSqZeroExt.snd_mul, smul_eq_mul, hsa, hsb, hsc, hta, htb, htc]
  intro hz
  simp [hz] at h

private theorem word_read {R : Type} [CommRing R] [CommRingObj (C := Type) R]
    (hm : ∀ x y : R, μ[R] (x, y) = x * y) (hz : ∀ x : R, (0 : R ⟶ R) x = 0)
    {r : ℕ} (x : higherInfinitesimalsTuple R 1 r) (i j : Fin r) :
    coord R 1 r i x * coord R 1 r j x = 0 := by
  let w : Fin 2 → Fin r := ![i, j]
  have h := prod_coord R 1 r (𝟙 (higherInfinitesimalsTuple R 1 r)) w
  simp only [Category.id_comp] at h
  have h' : (∏ l : Fin 2, coord R 1 r (w l)) = 0 := h
  rw [Fin.prod_univ_two] at h'
  have he := ConcreteCategory.congr_hom h' x
  change μ[R] (coord R 1 r i x, coord R 1 r j x) = _ at he
  have hz' : (0 : higherInfinitesimalsTuple R 1 r ⟶ R) x = 0 := by
    let f : higherInfinitesimalsTuple R 1 r ⟶ R := ↾fun _ ↦ 0
    exact (ConcreteCategory.congr_hom (AddMonObj.comp_zero f) x).symm.trans (hz (f x))
  exact (hm _ _).symm.trans (he.trans hz')

private def point {R : Type} [CommRing R] [CommRingObj (C := Type) R]
    (hm : ∀ x y : R, μ[R] (x, y) = x * y) (hz : ∀ x : R, (0 : R ⟶ R) x = 0)
    {r : ℕ} (a : Fin r → R) (ha : ∀ i j, a i * a j = 0) :
    PUnit ⟶ higherInfinitesimalsTuple R 1 r :=
  lift R 1 r (fun i ↦ ↾fun _ ↦ a i) (fun w ↦ by
    rw [Fin.prod_univ_two]
    apply ConcreteCategory.hom_ext
    intro t
    change μ[R] (a (w 0), a (w 1)) = _
    have hz' : (0 : PUnit ⟶ R) t = 0 := by
      let f : PUnit ⟶ R := ↾fun _ ↦ 0
      exact (ConcreteCategory.congr_hom (AddMonObj.comp_zero f) t).symm.trans (hz (f t))
    exact (hm _ _).trans ((ha _ _).trans hz'.symm))

private theorem point_coord {R : Type} [CommRing R] [CommRingObj (C := Type) R]
    (hm : ∀ x y : R, μ[R] (x, y) = x * y) (hz : ∀ x : R, (0 : R ⟶ R) x = 0)
    {r : ℕ} (a : Fin r → R) (ha : ∀ i j, a i * a j = 0) (i : Fin r) :
    coord R 1 r i (point hm hz a ha PUnit.unit) = a i := by
  unfold point
  exact ConcreteCategory.congr_hom (lift_coord R 1 r _ _ i) PUnit.unit

private theorem point_ext {R : Type} [CommRingObj (C := Type) R] {r : ℕ}
    {x y : higherInfinitesimalsTuple R 1 r}
    (h : ∀ i, coord R 1 r i x = coord R 1 r i y) : x = y := by
  let f : PUnit ⟶ higherInfinitesimalsTuple R 1 r := ↾fun _ ↦ x
  let g : PUnit ⟶ higherInfinitesimalsTuple R 1 r := ↾fun _ ↦ y
  have he : f = g := hom_ext R 1 r (fun i ↦ ConcreteCategory.ext_apply fun _ ↦ h i)
  exact ConcreteCategory.congr_hom he PUnit.unit

/-- For the ordinary ring operations on these two carriers, the mixed-term projection is
surjective both on carriers and on the native one-coordinate first-order locus, but not on
the native two-coordinate first-order locus. -/
theorem surjective_scalar_not_joint (src : CommRingObj (C := Type) Source)
    (tgt : CommRingObj (C := Type) Target) :
    letI := src
    letI := tgt
    ∀ (f : CommRingObjCat.mk Source ⟶ CommRingObjCat.mk Target)
      (_ : ∀ x, f.hom x = drop x)
      (_ : ∀ x y : Source, μ[Source] (x, y) = x * y)
      (_ : ∀ x : Source, (0 : Source ⟶ Source) x = 0)
      (_ : ∀ x y : Target, μ[Target] (x, y) = x * y)
      (_ : ∀ x : Target, (0 : Target ⟶ Target) x = 0),
      Function.Surjective f.hom ∧ Function.Surjective (map 1 1 f) ∧
        ¬ Function.Surjective (map 1 2 f) := by
  let := src
  let := tgt
  intro f hf hmS hzS hmT hzT
  refine ⟨?_, ?_, ?_⟩
  · intro a
    exact ⟨⟨⟨a.fst, a.snd.1⟩, ⟨a.snd.2, 0⟩⟩, (hf _).trans (by ext <;> rfl)⟩
  · intro x
    let a := coord Target 1 1 0 x
    obtain ⟨s, hs, hsq⟩ := scalar_square a (word_read hmT hzT x 0 0)
    let y := point hmS hzS (fun _ : Fin 1 ↦ s) (fun _ _ ↦ hsq)
    refine ⟨y PUnit.unit, point_ext fun i ↦ ?_⟩
    have h := ConcreteCategory.congr_hom (map_coord 1 1 f i) (y PUnit.unit)
    change coord Target 1 1 i (map 1 1 f (y PUnit.unit)) =
      f.hom (coord Source 1 1 i (y PUnit.unit)) at h
    have hc : coord Source 1 1 i (y PUnit.unit) = s := point_coord hmS hzS _ _ i
    rw [h, hc, hf, hs]
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
  · intro h
    let a : Fin 2 → Target := ![firstAxis, secondAxis]
    have ha (i j : Fin 2) : a i * a j = 0 := by
      have hvec (i : Fin 2) : a i = TrivSqZeroExt.inr (![(1, 0), (0, 1)] i) := by
        fin_cases i <;> rfl
      rw [hvec, hvec, TrivSqZeroExt.inr_mul_inr]
    let x := point hmT hzT a ha
    obtain ⟨y, hy⟩ := h (x PUnit.unit)
    have lifted (i : Fin 2) : drop (coord Source 1 2 i y) = a i := by
      have hmap := ConcreteCategory.congr_hom (map_coord 1 2 f i) y
      change coord Target 1 2 i (map 1 2 f y) = f.hom (coord Source 1 2 i y) at hmap
      rw [← hf, ← hmap, hy]
      exact point_coord hmT hzT a ha i
    exact mixed_nonzero (lifted 0) (lifted 1) (word_read hmS hzS y 0 1)

end CategoryTheory.higherInfinitesimalsTuple.MixedTerm
