/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.GrpKernelPair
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

end General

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
