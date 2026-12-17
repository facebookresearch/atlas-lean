/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.RegularHomCoinductionIso
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteIndexCorestriction

/-!
# **Every original regular-Hom group-cohomology degree is computed by the trivial subgroup**

For an arbitrary group \(G\) and coefficient \(A\), the earned representation comparison
\(\operatorname{Hom}_k(k[G],A)\cong\operatorname{Coind}_{1}^{G}\operatorname{Res}A\)
and existing Shapiro Iso give
\(H^n(G,\operatorname{Hom}_k(k[G],A))\cong H^n(1,\operatorname{Res}A)\).
Every positive degree is therefore zero, without a group-order hypothesis.
All maps are induced by the original coefficient comparison and Shapiro maps,
and their naturality retains arbitrary coefficient morphisms.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Limits

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G]

/-- **The actual regular-Hom cohomology is the original trivial-subgroup cohomology.**
For every \(n\), the earned representation Iso followed by Shapiro gives
\(H^n(G,\operatorname{Hom}_k(k[G],A))\cong H^n(1,\operatorname{Res}A)\).

Source: derived here. -/
def regularHomCohomologyIso (A : Rep.{u} k G) (n : ℕ) :
    groupCohomology ((Rep.ihom (Rep.leftRegular k G)).obj A) n ≅
      groupCohomology (Rep.res (⊥ : Subgroup G).subtype A) n :=
  (functor k G n).mapIso (regularHomCoindIso A) ≪≫
    coindIso (Rep.res (⊥ : Subgroup G).subtype A) n

/-- **Positive regular-Hom group cohomology vanishes for every group.**
For each \(n\ge0\), the original \(H^{n+1}(G,\operatorname{Hom}_k(k[G],A))\) is zero,
because the actual trivial-subgroup cohomology is zero in positive degree.

Source: derived here. -/
theorem regularHomCohomology_isZero_succ (A : Rep.{u} k G) (n : ℕ) :
    IsZero (groupCohomology ((Rep.ihom (Rep.leftRegular k G)).obj A) (n + 1)) :=
  (isZero_groupCohomology_succ_of_subsingleton
    (Rep.res (⊥ : Subgroup G).subtype A) n).of_iso (regularHomCohomologyIso A (n + 1))

/-- **The actual regular-Hom cohomology computation commutes with coefficient maps.**
For \(f:A\to B\), the original \(H^n(\operatorname{Hom}(k[G],f))\) and
\(H^n(\operatorname{Res}f)\) form the natural square with these same computation Isos.

Source: derived here. -/
@[reassoc]
theorem regularHomCohomologyIso_hom_naturality {A B : Rep.{u} k G} (f : A ⟶ B) (n : ℕ) :
    (functor k G n).map ((Rep.ihom (Rep.leftRegular k G)).map f) ≫
        (regularHomCohomologyIso B n).hom = (regularHomCohomologyIso A n).hom ≫
      map (MonoidHom.id (⊥ : Subgroup G))
        ((Rep.resFunctor (⊥ : Subgroup G).subtype).map f) n := by
  have hr := congrArg (functor k G n).map (regularHomCoindIso_naturality f)
  simp only [Functor.map_comp] at hr
  calc
    _ = ((functor k G n).map ((Rep.ihom (Rep.leftRegular k G)).map f) ≫
        (functor k G n).map (regularHomCoindIso B).hom) ≫
        (coindIso (Rep.res (⊥ : Subgroup G).subtype B) n).hom := by
      simp only [regularHomCohomologyIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    _ = ((functor k G n).map (regularHomCoindIso A).hom ≫
        (functor k G n).map (Rep.coindMap (⊥ : Subgroup G).subtype
          ((Rep.resFunctor (⊥ : Subgroup G).subtype).map f))) ≫
        (coindIso (Rep.res (⊥ : Subgroup G).subtype B) n).hom := by rw [hr]
    _ = _ := by
      rw [Category.assoc, coindIso_hom_naturality]
      simp only [regularHomCohomologyIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]

/-- **Positive-degree original regular-Hom coefficient maps are zero.**
For arbitrary \(f:A\to B\), the actual map \(H^{n+1}(\operatorname{Hom}(k[G],f))\) is zero.

Source: derived here. -/
theorem regularHomCohomology_map_succ_eq_zero {A B : Rep.{u} k G} (f : A ⟶ B) (n : ℕ) :
    map (MonoidHom.id G) ((Rep.ihom (Rep.leftRegular k G)).map f) (n + 1) = 0 :=
  (regularHomCohomology_isZero_succ A n).eq_zero_of_src _

/-- **Positive-degree original regular-Hom coefficient maps are invertible.**
Every actual positive-degree comparison is the unique map between the earned zero objects.

Source: derived here. -/
theorem regularHomCohomology_map_succ_isIso {A B : Rep.{u} k G} (f : A ⟶ B) (n : ℕ) :
    IsIso (map (MonoidHom.id G) ((Rep.ihom (Rep.leftRegular k G)).map f) (n + 1)) :=
  (regularHomCohomology_isZero_succ A n).isIso (regularHomCohomology_isZero_succ B n) _

end groupCohomology
