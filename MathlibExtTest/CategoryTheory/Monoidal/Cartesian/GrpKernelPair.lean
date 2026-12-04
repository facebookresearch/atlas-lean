/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.GrpKernelPair
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Translations
public import MathlibExt.CategoryTheory.Monoidal.Internal.FunctorCategoryGrp
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.GroupTheory.Perm.Sign

/-!
Consumer tests for translated kernel pairs, split coordinates and pointwise group
objects. The general section uses only the identity-fiber pullback. The `Type` section uses the
sign homomorphism of `S₃`, whose kernel is not central and whose section `{1, (0 1)}`
is not a normal subgroup, so the semidirect coordinates are genuinely noncommutative.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe v u

namespace GrpKernelPairTest

section General

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {G H : Grp C} (f : G ⟶ H) [HasPullback f.hom.hom η[H.X]]

example (s : H.X ⟶ G.X) (hs : s ≫ f.hom.hom = 𝟙 H.X) :
    (Grp.splitExtensionIso f s hs).inv ≫ (Grp.splitExtensionIso f s hs).hom = 𝟙 _ := by
  simp

example (s : H.X ⟶ G.X) (hs : s ≫ f.hom.hom = 𝟙 H.X) {W : C} (h : W ⟶ H.X)
    (k : W ⟶ Grp.homKernel f) :
    lift h k ≫ (Grp.splitExtensionIso f s hs).inv =
      (h ≫ s) * (k ≫ pullback.fst _ _) := by
  change lift h k ≫ Grp.splitExtensionInv f s = _
  simp [Grp.splitExtensionInv, comp_mul]

example (s : H.X ⟶ G.X) (hs : s ≫ f.hom.hom = 𝟙 H.X) {W : C} (q : W ⟶ G.X) :
    q ≫ (Grp.splitExtensionIso f s hs).hom ≫ snd _ _ ≫ pullback.fst _ _ =
      (q ≫ f.hom.hom ≫ s)⁻¹ * q := by
  rw [Grp.splitExtensionIso_hom_snd_assoc, Grp.comp_splitKernelCoordinate_fst]

example {W : C} (a b : W ⟶ G.X) (h : a ≫ f.hom.hom = b ≫ f.hom.hom) :
    Grp.kernelPairLift f (PullbackCone.mk a b h) ≫ Grp.kernelPairFst f = a :=
  Grp.kernelPairLift_fst f _

example [HasPullback f.hom.hom f.hom.hom] :
    (Grp.kernelPairIso f).inv ≫ (Grp.kernelPairIso f).hom = 𝟙 _ := by
  simp

example [HasPullback f.hom.hom f.hom.hom] :
    (Grp.kernelPairOverIso f).hom.left = (Grp.kernelPairIso f).hom := rfl

example (G : Grp C) : (Grp.shearIso G).hom ≫ (Grp.shearIso G).inv = 𝟙 _ := by
  simp

example {W : C} (a b : W ⟶ G.X) (h : a ≫ f.hom.hom = b ≫ f.hom.hom) :
    (b⁻¹ * a) ≫ f.hom.hom = (1 : W ⟶ H.X) := Grp.inv_mul_mem_kernel f a b h

example : Grp.kernelPairFst f ≫ f.hom.hom = Grp.kernelPairSnd f ≫ f.hom.hom :=
  Grp.kernelPair_condition f

example : IsPullback (Grp.kernelPairFst f) (Grp.kernelPairSnd f) f.hom.hom f.hom.hom :=
  Grp.kernelPairIsPullback f

example (c : PullbackCone f.hom.hom f.hom.hom) :
    Grp.kernelPairLift f c ≫ Grp.kernelPairSnd f = c.snd := Grp.kernelPairLift_snd f c

example [HasPullback f.hom.hom f.hom.hom] :
    (Grp.kernelPairIso f).hom ≫ pullback.fst _ _ = Grp.kernelPairFst f :=
  Grp.kernelPairIso_hom_fst f

example [HasPullback f.hom.hom f.hom.hom] :
    (Grp.kernelPairIso f).hom ≫ pullback.snd _ _ = Grp.kernelPairSnd f :=
  Grp.kernelPairIso_hom_snd f

example [HasPullback f.hom.hom f.hom.hom] :
    (Grp.kernelPairIso f).inv ≫ fst G.X (Grp.homKernel f) = pullback.snd _ _ :=
  Grp.kernelPairIso_inv_fst f

example [HasPullback f.hom.hom f.hom.hom] :
    (Grp.kernelPairIso f).inv ≫ snd G.X (Grp.homKernel f) ≫ pullback.fst _ _ =
      (pullback.snd f.hom.hom f.hom.hom)⁻¹ * pullback.fst _ _ := Grp.kernelPairIso_inv_snd f

example (s : H.X ⟶ G.X) (hs : s ≫ f.hom.hom = 𝟙 H.X) :
    Grp.splitKernelCoordinate f s hs ≫ pullback.snd _ _ = toUnit G.X :=
  Grp.splitKernelCoordinate_snd f s hs

example (s : H.X ⟶ G.X) (hs : s ≫ f.hom.hom = 𝟙 H.X) :
    Grp.splitExtensionInv f s ≫ f.hom.hom = fst H.X (Grp.homKernel f) :=
  Grp.splitExtensionInv_comp f s hs

example (s : H.X ⟶ G.X) (hs : s ≫ f.hom.hom = 𝟙 H.X) :
    Grp.splitExtensionInv f s ≫ Grp.splitKernelCoordinate f s hs = snd H.X (Grp.homKernel f) :=
  Grp.splitExtensionInv_kernelCoordinate f s hs

example (s : H.X ⟶ G.X) (hs : s ≫ f.hom.hom = 𝟙 H.X) :
    (Grp.splitExtensionIso f s hs).hom ≫ fst H.X (Grp.homKernel f) = f.hom.hom :=
  Grp.splitExtensionIso_hom_fst f s hs

example (s : H.X ⟶ G.X) (hs : s ≫ f.hom.hom = 𝟙 H.X) :
    (Grp.splitExtensionIso f s hs).hom ≫ snd H.X (Grp.homKernel f) =
      Grp.splitKernelCoordinate f s hs := Grp.splitExtensionIso_hom_snd f s hs

example (s : H.X ⟶ G.X) (hs : s ≫ f.hom.hom = 𝟙 H.X) {W : C} (a b : W ⟶ G.X)
    (hbase : a ≫ f.hom.hom = b ≫ f.hom.hom)
    (hk : a ≫ Grp.splitKernelCoordinate f s hs = b ≫ Grp.splitKernelCoordinate f s hs) :
    a = b := Grp.hom_ext_of_splitCoordinates f s hs hbase hk

example (s : H.X ⟶ G.X) (hs : s ≫ f.hom.hom = 𝟙 H.X) [IsMonHom s]
    {W : C} (a : W ⟶ H.X) (q : W ⟶ G.X) :
    ((a ≫ s) * q) ≫ Grp.splitKernelCoordinate f s hs = q ≫ Grp.splitKernelCoordinate f s hs :=
  Grp.mul_section_comp_splitKernelCoordinate f s hs a q

example (s : H.X ⟶ G.X) (hs : s ≫ f.hom.hom = 𝟙 H.X)
    (hone : η[H.X] ≫ s = η[G.X]) {W : C} (q : W ⟶ Grp.homKernel f) :
    lift (1 : W ⟶ H.X) q ≫ (Grp.splitExtensionIso f s hs).inv = q ≫ pullback.fst _ _ :=
  Grp.lift_one_comp_splitExtensionIso_inv f s hs hone q

example (M : C) [MonObj M] (a : 𝟙_ C ⟶ M) {W : C} (q : W ⟶ M) :
    q ≫ MonObj.leftTranslationByPoint M a = (toUnit W ≫ a) * q :=
  MonObj.comp_leftTranslationByPoint M a q

end General

section Naturality

variable {C D : Type*} [Category C] [Category D] [CartesianMonoidalCategory C]
  [CartesianMonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

open scoped CategoryTheory.Obj

example (M : C) [MonObj M] (a : 𝟙_ C ⟶ M) :
    F.map (MonObj.leftTranslationByPoint M a) =
      MonObj.leftTranslationByPoint (F.obj M) (Functor.LaxMonoidal.ε F ≫ F.map a) :=
  MonObj.map_leftTranslationByPoint F M a

example (G : Grp C) :
    F.map (toUnit G.X ≫ η[G.X]) = toUnit (F.obj G.X) ≫ η[(F.mapGrp.obj G).X] :=
  F.map_one

example (G : Grp C) (a : 𝟙_ C ⟶ G.X) :
    (Functor.LaxMonoidal.ε F ≫ F.map a) ≫ ι[(F.mapGrp.obj G).X] =
      Functor.LaxMonoidal.ε F ≫ F.map (a ≫ ι[G.X]) := by
  change (Functor.LaxMonoidal.ε F ≫ F.map a) ≫ F.map ι[G.X] = _
  rw [Category.assoc, ← F.map_comp]

end Naturality

section SplitNaturality

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {G₁ H₁ G₂ H₂ : Grp C} (f₁ : G₁ ⟶ H₁) (f₂ : G₂ ⟶ H₂)
  [HasPullback f₁.hom.hom η[H₁.X]] [HasPullback f₂.hom.hom η[H₂.X]]

example (s₁ : H₁.X ⟶ G₁.X) (hs₁ : s₁ ≫ f₁.hom.hom = 𝟙 H₁.X)
    (s₂ : H₂.X ⟶ G₂.X) (hs₂ : s₂ ≫ f₂.hom.hom = 𝟙 H₂.X)
    (p : G₁ ⟶ G₂) (q : H₁.X ⟶ H₂.X)
    (hp : p.hom.hom ≫ f₂.hom.hom = f₁.hom.hom ≫ q)
    (hs : q ≫ s₂ = s₁ ≫ p.hom.hom) (k : Grp.homKernel f₁ ⟶ Grp.homKernel f₂)
    (hk : pullback.fst f₁.hom.hom η[H₁.X] ≫ p.hom.hom = k ≫ pullback.fst _ _) :
    p.hom.hom ≫ Grp.splitKernelCoordinate f₂ s₂ hs₂ =
      Grp.splitKernelCoordinate f₁ s₁ hs₁ ≫ k :=
  Grp.splitKernelCoordinate_natural f₁ f₂ s₁ hs₁ s₂ hs₂ p q hp hs k hk

end SplitNaturality

section FunctorCategory

variable {J : Type u} [Category.{v} J] {D : Type*} [Category D] [CartesianMonoidalCategory D]

example (A : Grp (J ⥤ D)) (j : J) :
    ι[((Monoidal.grpFunctorCategoryEquivalence.functor.obj A).obj j).X] = ι[A.X].app j := rfl

example (F : J ⥤ Grp D) (j : J) :
    ι[(Monoidal.grpFunctorCategoryEquivalence.inverse.obj F).X].app j = ι[(F.obj j).X] := rfl

example (A : Grp (J ⥤ D)) (j : J) :
    (Monoidal.grpFunctorCategoryEquivalence.unitIso.hom.app A).hom.hom.app j = 𝟙 _ := rfl

example (F : J ⥤ Grp D) (j : J) :
    ((Monoidal.grpFunctorCategoryEquivalence.counitIso.inv.app F).app j).hom.hom = 𝟙 _ := rfl

end FunctorCategory

noncomputable section Types

/-- The symmetric group on three letters as an internal group in `Type`. -/
private abbrev S₃ : Grp (Type) := GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of (Equiv.Perm (Fin 3)))

/-- The group of signs as an internal group in `Type`. -/
private abbrev Sgn : Grp (Type) := GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of ℤˣ)

/-- The sign homomorphism `S₃ ⟶ {±1}` as a morphism of internal groups. -/
private abbrev sgn : S₃ ⟶ Sgn :=
  GrpTypeEquivalenceGrp.inverse.map (GrpCat.ofHom Equiv.Perm.sign)

/-- The set-theoretic section `1 ↦ 1`, `-1 ↦ (0 1)` of the sign map; it is a
group homomorphism, but its image is not normal. -/
private def sec : Sgn.X ⟶ S₃.X :=
  ↾fun u : ℤˣ ↦ if (u : ℤ) = 1 then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 0 1

private theorem sec_sgn : sec ≫ sgn.hom.hom = 𝟙 Sgn.X := by
  ext u
  change ℤˣ at u
  change Equiv.Perm.sign
    (if (u : ℤ) = 1 then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 0 1) = u
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp

private instance sec_isMonHom : IsMonHom sec where
  one_hom := by
    ext x
    change sec (1 : ℤˣ) = (1 : Equiv.Perm (Fin 3))
    rfl
  mul_hom := by
    ext p
    change ℤˣ × ℤˣ at p
    change sec (p.1 * p.2) = sec p.1 * sec p.2
    rcases Int.units_eq_one_or p.1 with h₁ | h₁ <;>
      rcases Int.units_eq_one_or p.2 with h₂ | h₂ <;>
      simp [sec, h₁, h₂]
    all_goals first
    | rfl
    | change (1 : Equiv.Perm (Fin 3)) = Equiv.swap 0 1 * Equiv.swap 0 1
      decide

private def sectionPoint : PUnit ⟶ Sgn.X := ↾fun _ ↦ (-1 : ℤˣ)
private def groupPoint : PUnit ⟶ S₃.X := ↾fun _ ↦ Equiv.swap (1 : Fin 3) 2

example : ((sectionPoint ≫ sec) * groupPoint) ≫ Grp.splitKernelCoordinate sgn sec sec_sgn =
    groupPoint ≫ Grp.splitKernelCoordinate sgn sec sec_sgn :=
  Grp.mul_section_comp_splitKernelCoordinate sgn sec sec_sgn sectionPoint groupPoint

private def transposition : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private def kernelSample : Grp.homKernel sgn :=
  Grp.splitKernelCoordinate sgn sec sec_sgn transposition

private theorem kernelSample_value :
    pullback.fst sgn.hom.hom η[Sgn.X] kernelSample = Equiv.swap 0 1 * Equiv.swap 1 2 := by
  have h := congrArg (fun k : S₃.X ⟶ S₃.X ↦ k transposition)
    (Grp.splitKernelCoordinate_fst sgn sec sec_sgn)
  change pullback.fst sgn.hom.hom η[Sgn.X] kernelSample =
    (if ((Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) : ℤˣ) : ℤ) = 1 then 1
      else Equiv.swap (0 : Fin 3) 1)⁻¹ * Equiv.swap (1 : Fin 3) 2 at h
  rw [Equiv.Perm.sign_swap (by decide)] at h
  simp at h
  exact h

/-- A real, constructed kernel point, not a conditional witness: reassembling
`(-1, kernelSample)` returns the transposition `(1 2)`. -/
example : (Grp.splitExtensionIso sgn sec sec_sgn).inv ((-1 : ℤˣ), kernelSample) =
    Equiv.swap 1 2 := by
  change sec (-1 : ℤˣ) * pullback.fst sgn.hom.hom η[Sgn.X] kernelSample = _
  rw [kernelSample_value]
  change (if (((-1 : ℤˣ) : ℤ)) = 1 then 1 else Equiv.swap (0 : Fin 3) 1) * _ = _
  split_ifs with h
  · exact absurd h (by decide)
  · exact Equiv.swap_mul_self_mul (0 : Fin 3) 1 (Equiv.swap 1 2)

/-- The translated kernel coordinate of a permutation `g` is `s(sign g)⁻¹ * g`;
for the three-cycle it is the three-cycle itself, for the transposition
`(1 2)` it is the even permutation `(0 1)(1 2)`. -/
example : ((Grp.splitExtensionIso sgn sec sec_sgn).hom ≫ snd _ _ ≫ pullback.fst _ _)
    (Equiv.swap 1 2) = Equiv.swap 0 1 * Equiv.swap 1 2 := by
  rw [Grp.splitExtensionIso_hom_snd_assoc, Grp.splitKernelCoordinate_fst]
  change (if ((Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) : ℤˣ) : ℤ) = 1 then 1
    else Equiv.swap (0 : Fin 3) 1)⁻¹ * Equiv.swap (1 : Fin 3) 2 = _
  rw [Equiv.Perm.sign_swap (by decide)]
  simp
  rfl

/-- The inverse coordinates reassemble `(h, k)` as `s(h) * k`, not `k * s(h)`:
at `h = -1` and the even permutation `k = (0 1)(1 2)` the result is `(1 2)`. -/
example (k : Grp.homKernel sgn)
    (hk : pullback.fst sgn.hom.hom η[Sgn.X] k = Equiv.swap 0 1 * Equiv.swap 1 2) :
    (Grp.splitExtensionIso sgn sec sec_sgn).inv ((-1 : ℤˣ), k) = Equiv.swap 1 2 := by
  change sec (-1 : ℤˣ) * pullback.fst sgn.hom.hom η[Sgn.X] k = _
  rw [hk]
  change (if (((-1 : ℤˣ) : ℤ)) = 1 then 1 else Equiv.swap (0 : Fin 3) 1) * _ = _
  split_ifs with h
  · exact absurd h (by decide)
  · exact Equiv.swap_mul_self_mul (0 : Fin 3) 1 (Equiv.swap 1 2)

/-- The kernel pair is not trivialized by the naive product order: `k * g` and
`g * k` differ for the transposition `(0 1)` and the kernel element `(0 1 2)`. -/
example : Equiv.swap (0 : Fin 3) 1 * (Equiv.swap 0 1 * Equiv.swap 1 2) ≠
    (Equiv.swap 0 1 * Equiv.swap 1 2) * Equiv.swap 0 1 := by
  decide

end Types

end GrpKernelPairTest
