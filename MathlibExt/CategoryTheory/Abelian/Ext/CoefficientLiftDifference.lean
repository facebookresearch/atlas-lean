/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Actual coefficient-lift differences and their native cokernel primitive

Two actual target lifts of an original coefficient map need not form a
commutative square across a natural transformation. Their difference is killed
by the mapped original inclusion, so an exact first coefficient gives a unique
primitive on the mapped original quotient. That primitive preserves the original
target-map rectangle. No naturality of chosen lifts is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D] {S : ShortComplex C}
  (F G : C ⥤ D) (τ : F ⟶ G) {Y : C} (f : S.X₁ ⟶ Y)
  (gF : F.obj S.X₂ ⟶ F.obj Y) (gG : G.obj S.X₂ ⟶ G.obj Y)

private lemma coefficient_lift_difference_zero
    (hf : F.map S.f ≫ gF = F.map f) (hg : G.map S.f ≫ gG = G.map f) :
    F.map S.f ≫ (gF ≫ τ.app Y - τ.app S.X₂ ≫ gG) = 0 := by
  calc
    F.map S.f ≫ (gF ≫ τ.app Y - τ.app S.X₂ ≫ gG) =
        F.map S.f ≫ (gF ≫ τ.app Y) - F.map S.f ≫ (τ.app S.X₂ ≫ gG) :=
          comp_sub _ _ _
    _ = (F.map S.f ≫ gF) ≫ τ.app Y - (F.map S.f ≫ τ.app S.X₂) ≫ gG := by
      simp only [Category.assoc]
    _ = F.map f ≫ τ.app Y - (τ.app S.X₁ ≫ G.map S.f) ≫ gG := by
      rw [hf, τ.naturality S.f]
    _ = F.map f ≫ τ.app Y - τ.app S.X₁ ≫ (G.map S.f ≫ gG) := by
      rw [Category.assoc]
    _ = F.map f ≫ τ.app Y - τ.app S.X₁ ≫ G.map f := by rw [hg]
    _ = 0 := by rw [τ.naturality f, sub_self]

/-- **An actual coefficient-lift comparison primitive preserves target postcomposition.**
Fix abelian $C,D$ with four independent category worlds, an original short
complex $S=(X_1\to X_2\to^pX_3)$, arbitrary functors $F,G:C\to D$ and actual
$\tau:F\to G$. For actual $g_F:F(X_2)\to F(Y)$, $g_G:G(X_2)\to G(Y)$ and
$u:F(X_3)\to G(Y)$ with $F(p);u=g_F;\tau_Y-\tau_{X_2};g_G$, an original
$a:Y\to Z$ gives
$F(p);(u;G(a))=(g_F;F(a));\tau_Z-\tau_{X_2};(g_G;G(a))$.
Native naturality of $\tau$ and composition with subtraction prove the exact
target rectangle. No expected square of chosen lifts, fullness or exactness of $G$ is assumed.

Source: derived here. -/
lemma coefficient_lift_primitive_postcomp {Z : C} (a : Y ⟶ Z)
    (u : F.obj S.X₃ ⟶ G.obj Y)
    (hu : F.map S.g ≫ u = gF ≫ τ.app Y - τ.app S.X₂ ≫ gG) :
    F.map S.g ≫ (u ≫ G.map a) =
      (gF ≫ F.map a) ≫ τ.app Z - τ.app S.X₂ ≫ (gG ≫ G.map a) := by
  calc
    F.map S.g ≫ (u ≫ G.map a) = (F.map S.g ≫ u) ≫ G.map a :=
      (Category.assoc _ _ _).symm
    _ = (gF ≫ τ.app Y - τ.app S.X₂ ≫ gG) ≫ G.map a := by rw [hu]
    _ = (gF ≫ τ.app Y) ≫ G.map a - (τ.app S.X₂ ≫ gG) ≫ G.map a :=
      sub_comp _ _ _
    _ = gF ≫ (τ.app Y ≫ G.map a) - τ.app S.X₂ ≫ (gG ≫ G.map a) := by
      simp only [Category.assoc]
    _ = gF ≫ (F.map a ≫ τ.app Z) - τ.app S.X₂ ≫ (gG ≫ G.map a) := by
      rw [← τ.naturality a]
    _ = (gF ≫ F.map a) ≫ τ.app Z - τ.app S.X₂ ≫ (gG ≫ G.map a) := by
      rw [← Category.assoc gF]

/-- **Two actual target lifts have a unique original-quotient comparison primitive across an
arbitrary coefficient transformation.**
Fix abelian $C,D$ with independent category worlds, original short exact
$S=(X_1\to^iX_2\to^pX_3)$ with actual witness $h_S$, exact additive $F:C\to D$,
arbitrary $G:C\to D$, actual $\tau:F\to G$ and original $f:X_1\to Y$.
For actual lifts $g_F:F(X_2)\to F(Y)$, $g_G:G(X_2)\to G(Y)$ satisfying
$F(i);g_F=F(f)$ and $G(i);g_G=G(f)$, there exists a unique
$u:F(X_3)\to G(Y)$ with $F(p);u=g_F;\tau_Y-\tau_{X_2};g_G$.
The actual lift relations and naturality kill the difference on $F(i)$;
native cokernel descent for the earned mapped short exact sequence constructs
$u$, and native epicity gives uniqueness. No projectivity of $F(X_2)$,
coefficient fullness, exactness of $G$ or expected lift-comparison outcome is assumed.

Source: derived here. -/
lemma exists_unique_coefficient_lift_difference (hS : S.ShortExact) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hf : F.map S.f ≫ gF = F.map f) (hg : G.map S.f ≫ gG = G.map f) :
    ∃! u : F.obj S.X₃ ⟶ G.obj Y,
      F.map S.g ≫ u = gF ≫ τ.app Y - τ.app S.X₂ ≫ gG := by
  let hF := hS.map_of_exact F
  letI : Epi (F.map S.g) := hF.epi_g
  have hk := coefficient_lift_difference_zero F G τ f gF gG hf hg
  refine ⟨hF.exact.desc (gF ≫ τ.app Y - τ.app S.X₂ ≫ gG) hk,
    hF.exact.g_desc (gF ≫ τ.app Y - τ.app S.X₂ ≫ gG) hk, ?_⟩
  intro u hu
  apply (cancel_epi (F.map S.g)).1
  exact hu.trans (hF.exact.g_desc (gF ≫ τ.app Y - τ.app S.X₂ ≫ gG) hk).symm

end CategoryTheory.ShortComplex.ShortExact
