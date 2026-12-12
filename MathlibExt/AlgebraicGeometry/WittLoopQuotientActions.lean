/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.WittQuotientActionModels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-!
# Left multiplication on the Witt loop quotient

At each perfect algebra, evaluation preserves the coequalizer defining the quotient. Left
multiplication therefore descends through the quotient map, since it commutes with the defining
right translations. Naturality and the action laws can then be tested on representatives.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.WittQuotientActionModels

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open RelativeWittLoopTests RelativeWittLoopCorrespondences

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k]
  (B : Type) [CommRing B] [Algebra (WittVector p k) B] (pi : B)
  (G : Over (Spec (.of B))) [GrpObj G]

local notation "L" => loopSets p k B pi G
local notation "Gr" => grassmannianPresheaf p k B pi G
local notation "q" => quotient p k B pi G
local notation "act" => rightAction p k B pi G
local notation "pr" => rightProjection p k B pi G
local notation "ev" => evaluation (PerfectAlgebra p k) (Type 1)

private theorem leftInvariant (R : PerfectAlgebra p k) (g : (L).obj R) :
    (act).app R ≫ (↾fun h ↦ (q).app R (g * h)) = (pr).app R ≫ (↾fun h ↦ (q).app R (g * h)) := by
  apply ConcreteCategory.hom_ext
  rintro ⟨h, u⟩
  change (q).app R (g * (h * (inclusion p k B pi G).app R u)) = (q).app R (g * h)
  rw [← mul_assoc, quotient_translate]

private def leftTranslate (R : PerfectAlgebra p k) (g : (L).obj R) : (Gr).obj R ⟶ (Gr).obj R :=
  (PreservesCoequalizer.iso ((ev).obj R) act pr).inv ≫
    coequalizer.desc (↾fun h : (L).obj R ↦ (q).app R (g * h)) (leftInvariant p k B pi G R g)

private theorem leftTranslate_class (R : PerfectAlgebra p k) (g h : (L).obj R) :
    leftTranslate p k B pi G R g ((q).app R h) = (q).app R (g * h) :=
  ConcreteCategory.congr_hom (map_π_preserves_coequalizer_inv_desc ((ev).obj R) act pr
    (↾fun a : (L).obj R ↦ (q).app R (g * a)) (leftInvariant p k B pi G R g)) h

private theorem quotient_surjective (R : PerfectAlgebra p k) : Function.Surjective ((q).app R) :=
  (epi_iff_surjective _).mp (inferInstanceAs (Epi (((ev).obj R).map (coequalizer.π act pr))))

/-- Left multiplication on the presheaf quotient of the loop group by the positive loop group,
characterized on a representative by $(g,[h]) \mapsto [gh]$.

Sources: Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*,
arXiv:1407.8519v3, §1.1.2, defines the Witt Grassmannian for a smooth affine group scheme.
The action on the raw quotient proved here requires neither smoothness nor affineness. -/
public def rawLeftMultiplication : RawLeftAction p k B pi G where
  action :=
    { app R := ↾fun x ↦ leftTranslate p k B pi G R x.1 x.2
      naturality := by
        intro R S f
        apply ConcreteCategory.hom_ext
        rintro ⟨g, x⟩
        obtain ⟨h, rfl⟩ := quotient_surjective p k B pi G R x
        change leftTranslate p k B pi G S ((L).map f g) ((Gr).map f ((q).app R h)) =
          (Gr).map f (leftTranslate p k B pi G R g ((q).app R h))
        have hn (a : (L).obj R) : (q).app S ((L).map f a) = (Gr).map f ((q).app R a) :=
          ConcreteCategory.congr_hom ((q).naturality f) a
        rw [← hn, leftTranslate_class, leftTranslate_class, ← hn]
        apply congrArg ((q).app S)
        apply ULift.ext
        exact (map_mul ((loops p k B pi G).map f).hom _ _).symm }
  on_loops := leftTranslate_class p k B pi G
  unit R x := by
    obtain ⟨h, rfl⟩ := quotient_surjective p k B pi G R x
    change leftTranslate p k B pi G R 1 ((q).app R h) = _
    rw [leftTranslate_class, one_mul]
  associative R g h x := by
    obtain ⟨a, rfl⟩ := quotient_surjective p k B pi G R x
    change leftTranslate p k B pi G R (g * h) ((q).app R a) =
      leftTranslate p k B pi G R g (leftTranslate p k B pi G R h ((q).app R a))
    simp only [leftTranslate_class, mul_assoc]

end MathlibExt.AlgebraicGeometry.WittQuotientActionModels
