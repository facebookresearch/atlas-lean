/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackFiberSelection
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackFiberSelection
import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring

/-!
# Monicity of fixed-base maps of wide square-zero disks

For an index-preserving map of wide pullback rings over a fixed base, the map of disks
is monic exactly when all the factor disk maps are monic. In a possibly noncommutative
ring of generalized points, a collision of square-zero coordinates yields a nonzero
square-zero element in the joint kernel of the factor and base maps. This provides a
collision over zero, so the other factors can be filled by their zero points.
-/

public noncomputable section

open CategoryTheory Limits Opposite CartesianMonoidalCategory
open scoped RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

local notation "HasDisk[" A "]" => HasEqualizer (𝟙 A * 𝟙 A) (0 : A ⟶ A)
local notation "D[" A "]" => firstOrderInfinitesimals A
local notation "disk[" m "]" => map (RingObjCat.Hom.hom m)

private theorem nonzero_squareZero_in_joint_kernel {A U V : Type*} [Ring A]
    [Ring U] [Ring V] (f : A →+* U) (g : A →+* V) {x y : A}
    (hx : x * x = 0) (hy : y * y = 0) (hne : x ≠ y) (hf : f x = f y) (hg : g x = g y) :
    ∃ z : A, z ≠ 0 ∧ z * z = 0 ∧ f z = 0 ∧ g z = 0 := by
  let z := x - y
  have hf₀ : f z = 0 := by simp only [z, map_sub, hf, sub_self]
  have hg₀ : g z = 0 := by simp only [z, map_sub, hg, sub_self]
  have find (a : A) (ha : a * a = 0) :
      z * a = 0 ∨ ∃ w : A, w ≠ 0 ∧ w * w = 0 ∧ f w = 0 ∧ g w = 0 := by
    by_cases h : a * z * a = 0
    · by_cases hz : z * a = 0
      · exact Or.inl hz
      · refine Or.inr ⟨z * a, hz, ?_, by simp [map_mul, hf₀], by simp [map_mul, hg₀]⟩
        calc
          (z * a) * (z * a) = z * (a * z * a) := by simp only [mul_assoc]
          _ = 0 := by rw [h, mul_zero]
    · refine Or.inr ⟨a * z * a, h, ?_, by simp [map_mul, hf₀], by simp [map_mul, hg₀]⟩
      calc
        (a * z * a) * (a * z * a) = (a * z) * ((a * a) * (z * a)) := by simp only [mul_assoc]
        _ = 0 := by rw [ha, zero_mul, mul_zero]
  rcases find x hx with hx' | hw
  · rcases find y hy with hy' | hw
    · refine ⟨z, sub_ne_zero.mpr hne, ?_, hf₀, hg₀⟩
      change z * (x - y) = 0
      rw [mul_sub, hx', hy', sub_zero]
    · exact hw
  · exact hw

variable {I : Type w} {B P Q : RingObjCat C} {R S : I → RingObjCat C}
  [HasDisk[B.X]] [HasDisk[P.X]] [HasDisk[Q.X]]
  [∀ i, HasDisk[(R i).X]] [∀ i, HasDisk[(S i).X]]
  {f : ∀ i, R i ⟶ B} {g : ∀ i, S i ⟶ B}
  [HasWidePullback D[B.X] (fun i : I ↦ D[(R i).X]) (fun i ↦ disk[f i])]
  [HasWidePullback D[B.X] (fun i : I ↦ D[(S i).X]) (fun i ↦ disk[g i])]
  {b : P ⟶ B} {c : Q ⟶ B} {p : ∀ i, P ⟶ R i} {q : ∀ i, Q ⟶ S i}
  (hp : ∀ i, (p i).hom ≫ (f i).hom = b.hom)
  (hq : ∀ i, (q i).hom ≫ (g i).hom = c.hom)
  (limP : IsLimit (WidePullbackCone.mk b.hom (fun i ↦ (p i).hom) hp))
  (limQ : IsLimit (WidePullbackCone.mk c.hom (fun i ↦ (q i).hom) hq))
  (k : ∀ i, R i ⟶ S i) (comm : ∀ i, k i ≫ g i = f i)
  (m : P ⟶ Q) (hm : m ≫ c = b) (legs : ∀ i, m ≫ q i = p i ≫ k i)

include hp hq limP limQ comm hm legs in
/-- A fixed-base, index-preserving map of wide pullback disks is monic if and only if all
factor disk maps are monic. The rings need not be commutative, and no padding hypothesis
is needed: a factor collision can always be witnessed over zero. -/
theorem mono_diskWidePullbackMap_iff :
    Mono disk[m] ↔ ∀ i, Mono disk[k i] := by
  classical
  constructor
  · intro hmono i
    refine ⟨fun {T} x y hxy ↦ ?_⟩
    by_contra hne
    let kT := ((yonedaRing.map (k i)).app (op T)).hom
    let fT := ((yonedaRing.map (f i)).app (op T)).hom
    have hk : (x ≫ ι (R i).X) ≫ (k i).hom = (y ≫ ι (R i).X) ≫ (k i).hom := by
      simpa only [Category.assoc, map_ι] using congrArg (· ≫ ι (S i).X) hxy
    have hf : (x ≫ ι (R i).X) ≫ (f i).hom = (y ≫ ι (R i).X) ≫ (f i).hom := by
      have h : (k i).hom ≫ (g i).hom = (f i).hom := congrArg RingObjCat.Hom.hom (comm i)
      simp only [← h, ← Category.assoc, hk]
    obtain ⟨d, hd, hd₂, hf₀, hk₀⟩ := nonzero_squareZero_in_joint_kernel fT kT
      (comp_ι_mul_comp_ι _ x) (comp_ι_mul_comp_ι _ y) (hne ∘ hom_ext) hf hk
    let z (A : RingObjCat C) [HasDisk[A.X]] : T ⟶ D[A.X] := toUnit T ≫ zero A.X
    have hz {A A' : RingObjCat C} [HasDisk[A.X]] [HasDisk[A'.X]] (l : A ⟶ A') :
        z A ≫ disk[l] = z A' := by simp only [z, Category.assoc, zero_map]
    have hfd : lift d hd₂ ≫ disk[f i] = z B := by
      apply hom_ext
      rw [Category.assoc, map_ι, ← Category.assoc]
      exact (congrArg (· ≫ (f i).hom) (lift_ι d hd₂)).trans
        (hf₀.trans (toUnit_zero_ι B.X T).symm)
    have hkd : lift d hd₂ ≫ disk[k i] = z (S i) := by
      apply hom_ext
      rw [Category.assoc, map_ι, ← Category.assoc]
      exact (congrArg (· ≫ (k i).hom) (lift_ι d hd₂)).trans
        (hk₀.trans (toUnit_zero_ι (S i).X T).symm)
    let F (j : I) := {a : T ⟶ D[(R j).X] // a ≫ disk[f j] = z B}
    let zeros (j : I) : F j := ⟨z (R j), hz (f j)⟩
    let points := Function.update zeros i (⟨lift d hd₂, hfd⟩ : F i)
    let source := diskWidePullbackFiberEquiv hp limP (z B)
    have hmaps :
        (fun j ↦ diskFiberMap (k j) (comm j) (points j)) =
          (fun j ↦ diskFiberMap (k j) (comm j) (zeros j)) := by
      funext j
      by_cases e : j = i
      · subst j
        apply Subtype.ext
        have hi : points i = (⟨lift d hd₂, hfd⟩ : F i) := Function.update_self _ _ _
        rw [hi]
        exact hkd.trans (hz (k i)).symm
      · rw [show points j = zeros j from Function.update_of_ne e _ _]
    have hpoints : (source.symm points).val ≫ disk[m] =
        (source.symm zeros).val ≫ disk[m] := by
      have h₁ := diskWidePullbackFiberEquiv_symm_selectedMap hp hq limP limQ
        (id : I → I) k comm m hm legs (z B) points
      have h₂ := diskWidePullbackFiberEquiv_symm_selectedMap hp hq limP limQ
        (id : I → I) k comm m hm legs (z B) zeros
      change (diskWidePullbackFiberEquiv hq limQ (z B)).symm
        (fun j ↦ diskFiberMap (k j) (comm j) (points j)) =
          diskFiberMap m hm (source.symm points) at h₁
      rw [hmaps] at h₁
      exact congrArg Subtype.val (h₁.symm.trans h₂)
    have he : source.symm points = source.symm zeros :=
      Subtype.ext ((cancel_mono disk[m]).mp hpoints)
    have hi := congrArg (fun a : ∀ j, F j ↦ (a i).val ≫ ι (R i).X) (source.symm.injective he)
    change (points i).val ≫ ι (R i).X = z (R i) ≫ ι (R i).X at hi
    rw [show points i = (⟨lift d hd₂, hfd⟩ : F i) from Function.update_self _ _ _] at hi
    exact hd ((lift_ι d hd₂).symm.trans (hi.trans (toUnit_zero_ι (R i).X T)))
  · intro hmono
    refine ⟨fun {T} x y hxy ↦ hom_ext ?_⟩
    have hcarrier : (x ≫ ι P.X) ≫ m.hom = (y ≫ ι P.X) ≫ m.hom := by
      simpa only [Category.assoc, map_ι] using congrArg (· ≫ ι Q.X) hxy
    apply WidePullbackCone.IsLimit.hom_ext limP
    · change (x ≫ ι P.X) ≫ b.hom = (y ≫ ι P.X) ≫ b.hom
      have h : m.hom ≫ c.hom = b.hom := congrArg RingObjCat.Hom.hom hm
      simp only [← h, ← Category.assoc, hcarrier]
    · intro i
      change (x ≫ ι P.X) ≫ (p i).hom = (y ≫ ι P.X) ≫ (p i).hom
      have h : m.hom ≫ (q i).hom = (p i).hom ≫ (k i).hom :=
        congrArg RingObjCat.Hom.hom (legs i)
      have hxy' : (x ≫ disk[p i]) ≫ disk[k i] = (y ≫ disk[p i]) ≫ disk[k i] := by
        apply hom_ext
        simpa only [Category.assoc, map_ι, map_ι_assoc, h] using
          congrArg (· ≫ (q i).hom) hcarrier
      let _ := hmono i
      simpa only [Category.assoc, map_ι] using
        congrArg (· ≫ ι (R i).X) ((cancel_mono disk[k i]).mp hxy')

end CategoryTheory.firstOrderInfinitesimals
