/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.TensorSignsDownInt
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Actual positive product cones of opposite integer totals

The native coproduct total in the opposite category supplies its actual
product projections. If negative resolution cells are zero, the same
object is the product of the original nonnegative diagonal cells.
The cone lift is the unop of the native total desc, with zero maps on
negative cells. The differential projection law retains the native
horizontal sign one and vertical sign of the original first coordinate.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex₂

variable {D : Type u} [Category.{v} D] [Preadditive D]
  (P : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [P.HasTotal (.down ℤ)]

def oppositeTotalComplex : CochainComplex D ℤ := (P.total (.down ℤ)).unop

def oppositeTotalProjection (q r n : ℤ) (h : q + r = n) :
    (P.oppositeTotalComplex).X n ⟶ Opposite.unop ((P.X q).X r) :=
  (P.ιTotal (.down ℤ) q r n h).unop

def oppositeTotalPositiveFan (n : ℤ) :
    Fan (fun p : ℕ => Opposite.unop ((P.X (n - (p : ℤ))).X (p : ℤ))) :=
  Fan.mk ((P.oppositeTotalComplex).X n)
    (fun p => P.oppositeTotalProjection (n - (p : ℤ)) (p : ℤ) n (by omega))

private def positiveLiftFamily (n : ℤ)
    (s : Fan (fun p : ℕ => Opposite.unop ((P.X (n - (p : ℤ))).X (p : ℤ))))
    (q r : ℤ) (h : q + r = n) : (P.X q).X r ⟶ Opposite.op s.pt := by
  by_cases hr : 0 ≤ r
  · have hcast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr
    have hq : q = n - (r.toNat : ℤ) := by omega
    have he : (P.X q).X r = (P.X (n - (r.toNat : ℤ))).X (r.toNat : ℤ) :=
      congrArg₂ (fun q r : ℤ => (P.X q).X r) hq hcast.symm
    exact eqToHom he ≫ (s.π.app (Discrete.mk r.toNat)).op
  · exact 0

private theorem positiveLiftFamily_nat (n : ℤ)
    (s : Fan (fun p : ℕ => Opposite.unop ((P.X (n - (p : ℤ))).X (p : ℤ))))
    (p : ℕ) :
    P.positiveLiftFamily n s (n - (p : ℤ)) (p : ℤ) (by omega) =
      (s.π.app (Discrete.mk p)).op := by
  simp [positiveLiftFamily]

private def positiveProductLift (n : ℤ)
    (s : Fan (fun p : ℕ => Opposite.unop ((P.X (n - (p : ℤ))).X (p : ℤ)))) :
    s.pt ⟶ (P.oppositeTotalComplex).X n := by
  change s.pt ⟶ Opposite.unop ((P.total (.down ℤ)).X n)
  exact (P.totalDesc (c₁₂ := .down ℤ) (i₁₂ := n) (A := Opposite.op s.pt)
    (fun q r h => P.positiveLiftFamily n s q r (by change q + r = n at h; exact h))).unop

private theorem positiveProductLift_fac (n : ℤ)
    (s : Fan (fun p : ℕ => Opposite.unop ((P.X (n - (p : ℤ))).X (p : ℤ))))
    (p : ℕ) :
    P.positiveProductLift n s ≫
        P.oppositeTotalProjection (n - (p : ℤ)) (p : ℤ) n (by omega) =
      s.π.app (Discrete.mk p) := by
  dsimp only [positiveProductLift, oppositeTotalProjection]
  rw [← CategoryTheory.unop_comp, ι_totalDesc, positiveLiftFamily_nat]

/-- The positive product cone is proved for the SAME chosen native
total; no product identification is supplied as a premise. -/
def oppositeTotalPositiveFanIsLimit
    (hz : ∀ q r : ℤ, r < 0 → IsZero ((P.X q).X r)) (n : ℤ) :
    IsLimit (P.oppositeTotalPositiveFan n) where
  lift := by exact P.positiveProductLift n
  fac s j := by
    cases j with
    | mk p => exact P.positiveProductLift_fac n s p
  uniq s f hf := by
    have hop : f.op = (P.positiveProductLift n s).op := by
      apply HomologicalComplex₂.total.hom_ext
      intro q r h
      change q + r = n at h
      by_cases hr : 0 ≤ r
      · obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = r := ⟨r.toNat, Int.toNat_of_nonneg hr⟩
        subst r
        have hq : q = n - (p : ℤ) := by omega
        subst q
        have hf' : f ≫ P.oppositeTotalProjection (n - (p : ℤ)) (p : ℤ) n (by omega) =
            s.π.app (Discrete.mk p) := hf (Discrete.mk p)
        have he := hf'.trans (P.positiveProductLift_fac n s p).symm
        apply Quiver.Hom.unop_inj
        simpa only [CategoryTheory.unop_comp, Quiver.Hom.unop_op, oppositeTotalProjection] using he
      · exact (hz q r (by omega)).eq_of_src _ _
    exact congrArg (fun g : (P.total (.down ℤ)).X n ⟶ Opposite.op s.pt => g.unop) hop

private theorem unop_units_smul {X Y : Dᵒᵖ} (a : ℤˣ) (f : X ⟶ Y) :
    (a • f).unop = a • f.unop := by
  change (a.val • f).unop = a.val • f.unop
  exact unop_zsmul D a.val f

/-- The actual native total differential, with its original first-coordinate
vertical sign, read through its actual product projection. -/
theorem oppositeTotal_d_projection (q r n : ℤ) (h : q + r = n + 1) :
    (P.oppositeTotalComplex).d n (n + 1) ≫ P.oppositeTotalProjection q r (n + 1) h =
      P.oppositeTotalProjection (q - 1) r n (by omega) ≫ ((P.d q (q - 1)).f r).unop +
        (ComplexShape.down ℤ).ε q •
          (P.oppositeTotalProjection q (r - 1) n (by omega) ≫ ((P.X q).d r (r - 1)).unop) := by
  have h₁ : (ComplexShape.down ℤ).Rel q (q - 1) := by change q - 1 + 1 = q; omega
  have h₂ : (ComplexShape.down ℤ).Rel r (r - 1) := by change r - 1 + 1 = r; omega
  have hπ₁ : ComplexShape.π (.down ℤ) (.down ℤ) (.down ℤ) (q - 1, r) = n := by
    change (q - 1) + r = n
    omega
  have hπ₂ : ComplexShape.π (.down ℤ) (.down ℤ) (.down ℤ) (q, r - 1) = n := by
    change q + (r - 1) = n
    omega
  have hc : P.ιTotal (.down ℤ) q r (n + 1) h ≫ (P.total (.down ℤ)).d (n + 1) n =
      ((P.d q (q - 1)).f r ≫ P.ιTotal (.down ℤ) (q - 1) r n hπ₁) +
        (ComplexShape.down ℤ).ε q •
          ((P.X q).d r (r - 1) ≫ P.ιTotal (.down ℤ) q (r - 1) n hπ₂) := by
    change P.ιTotal (.down ℤ) q r (n + 1) h ≫
      (P.D₁ (.down ℤ) (n + 1) n + P.D₂ (.down ℤ) (n + 1) n) = _
    rw [Preadditive.comp_add, ι_D₁, ι_D₂,
      P.d₁_eq (.down ℤ) h₁ r n hπ₁, P.d₂_eq (.down ℤ) q h₂ n hπ₂]
    change (1 : ℤˣ) • _ + (ComplexShape.down ℤ).ε q • _ = _
    rw [one_smul]
  have hu := congrArg
    (fun f : (P.X q).X r ⟶ (P.total (.down ℤ)).X n => f.unop) hc
  simpa only [oppositeTotalComplex, oppositeTotalProjection, HomologicalComplex.unop_d,
    unop_comp, unop_add, unop_units_smul] using hu

end HomologicalComplex₂
