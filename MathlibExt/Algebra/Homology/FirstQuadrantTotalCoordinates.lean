/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.FirstQuadrantTotalQuasiIso
public import Mathlib.Algebra.Homology.Embedding.Restriction

/-!
# Original bounded-total coordinates on the first quadrant

Native restriction retains the original cells at `(a + i, j)`.
For a bicomplex zero below horizontal index `a` and below resolution
index zero, its original total coproduct in degree `a + n` has a
colimiting cofan at the same first-quadrant total object. The cofan
uses the explicit unit `ε(a)^j`. Native uniqueness of colimit objects
then earns the coordinate Iso and its original summand readers.
Differential compatibility is a separate assertion.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Restrict both coordinates by the existing native integer embeddings. -/
def firstQuadrantRestrictionFunctor (a : ℤ) :
    HomologicalComplex₂ C (.down ℤ) (.down ℤ) ⥤
      HomologicalComplex₂ C (.down ℕ) (.down ℕ) :=
  (ComplexShape.embeddingUpNat.op.restrictionFunctor C).mapHomologicalComplex (.down ℤ) ⋙
    ((ComplexShape.embeddingUpIntGE a).op.restrictionFunctor (ChainComplex C ℕ))

variable (M : HomologicalComplex₂ C (.down ℤ) (.down ℤ)) (a : ℤ)
    [(ComplexShape.down ℤ).TensorSigns] [M.HasTotal (.down ℤ)]

local notation "B" => (firstQuadrantRestrictionFunctor (C := C) a).obj M

/-- The actual phase needed to retain the original translated totalization signs. -/
def firstQuadrantTotalPhase (j : ℕ) : ℤˣ := (ComplexShape.down ℤ).ε a ^ j

/-- The original total leg retains its actual translated phase and support. -/
def firstQuadrantTotalCofanLeg (p q : ℤ) (n : ℕ)
    (h : p + q = a + (n : ℤ)) :
    (M.X p).X q ⟶ (B.total (.down ℕ)).X n := by
  by_cases hp : a ≤ p
  · by_cases hq : 0 ≤ q
    · let i := (p - a).toNat
      let j := q.toNat
      have hi : a + (i : ℤ) = p := by
        dsimp only [i]
        rw [Int.toNat_of_nonneg (by omega)]
        omega
      have hj : (j : ℤ) = q := Int.toNat_of_nonneg hq
      have hij : i + j = n := by omega
      exact eqToHom (by change (M.X p).X q = (M.X (a + (i : ℤ))).X (j : ℤ); rw [hi, hj]) ≫
        firstQuadrantTotalPhase a j • B.ιTotal (.down ℕ) i j n hij
    · exact 0
  · exact 0

/-- The original integer-degree cofan has the actual first-quadrant total as point. -/
def firstQuadrantTotalCofan (n : ℕ) :
    GradedObject.CofanMapObjFun M.toGradedObject
      (ComplexShape.π (.down ℤ) (.down ℤ) (.down ℤ)) (a + (n : ℤ)) :=
  Cofan.mk ((B.total (.down ℕ)).X n)
    (fun ⟨⟨p, q⟩, h⟩ => firstQuadrantTotalCofanLeg M a p q n h)

/-- The positive original summand retains the explicit translated phase. -/
theorem firstQuadrantTotalCofan_inj (i j n : ℕ) (h : i + j = n) :
    (firstQuadrantTotalCofan M a n).inj
        ⟨(a + (i : ℤ), (j : ℤ)), (by change a + (i : ℤ) + (j : ℤ) = a + (n : ℤ); omega)⟩ =
      firstQuadrantTotalPhase a j • B.ιTotal (.down ℕ) i j n h := by
  have hi : ((a + (i : ℤ)) - a).toNat = i := by
    have he : a + (i : ℤ) - a = (i : ℤ) := by omega
    rw [he, Int.toNat_natCast]
  change firstQuadrantTotalCofanLeg M a (a + (i : ℤ)) (j : ℤ) n _ = _
  simp only [firstQuadrantTotalCofanLeg, dif_pos (by omega : a ≤ a + (i : ℤ)),
    dif_pos (Int.natCast_nonneg j), hi, Int.toNat_natCast, eqToHom_refl, Category.id_comp]

/-- Actual support earns the original coproduct universal property at this same point. -/
def firstQuadrantTotalCofanIsColimit
    (hlow : ∀ p q : ℤ, p < a → IsZero ((M.X p).X q))
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q)) (n : ℕ) :
    IsColimit (firstQuadrantTotalCofan M a n) := by
  refine Cofan.IsColimit.mk _
    (fun t => B.totalDesc (fun i j h => firstQuadrantTotalPhase a j •
      t.inj ⟨(a + (i : ℤ), (j : ℤ)),
        (by change a + (i : ℤ) + (j : ℤ) = a + (n : ℤ); omega)⟩)) ?_ ?_
  · intro t ⟨⟨p, q⟩, h⟩
    by_cases hp : a ≤ p
    · by_cases hq : 0 ≤ q
      · obtain ⟨i, hi⟩ : ∃ i : ℕ, a + (i : ℤ) = p := by
          refine ⟨(p - a).toNat, ?_⟩
          rw [Int.toNat_of_nonneg (by omega)]
          omega
        obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = q :=
          ⟨q.toNat, Int.toNat_of_nonneg hq⟩
        have hij : i + j = n := by omega
        subst p
        subst q
        rw [firstQuadrantTotalCofan_inj M a i j n hij, Linear.units_smul_comp, ι_totalDesc,
          smul_smul, Int.units_mul_self, one_smul]
      · exact (hneg p q (by omega)).eq_of_src _ _
    · exact (hlow p q (by omega)).eq_of_src _ _
  · intro t m hm
    apply HomologicalComplex₂.total.hom_ext
    intro i j h
    have hc := hm
      ⟨(a + (i : ℤ), (j : ℤ)),
        (by change a + (i : ℤ) + (j : ℤ) = a + (n : ℤ); omega)⟩
    rw [firstQuadrantTotalCofan_inj M a i j n h, Linear.units_smul_comp] at hc
    have hs := congrArg (fun f => firstQuadrantTotalPhase a j • f) hc
    rw [smul_smul, Int.units_mul_self, one_smul] at hs
    rw [ι_totalDesc]
    exact hs

/-- Native colimit uniqueness earns the original translated total coordinate Iso. -/
def firstQuadrantTotalXIso
    (hlow : ∀ p q : ℤ, p < a → IsZero ((M.X p).X q))
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q)) (n : ℕ) :
    (B.total (.down ℕ)).X n ≅ (M.total (.down ℤ)).X (a + (n : ℤ)) :=
  GradedObject.CofanMapObjFun.iso (firstQuadrantTotalCofanIsColimit M a hlow hneg n)

/-- The inverse retains every original coproduct leg, including the actual support condition. -/
@[reassoc]
theorem ι_firstQuadrantTotalXIso_inv
    (hlow : ∀ p q : ℤ, p < a → IsZero ((M.X p).X q))
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
    (p q : ℤ) (n : ℕ) (h : p + q = a + (n : ℤ)) :
    M.ιTotal (.down ℤ) p q (a + (n : ℤ)) h ≫
        (firstQuadrantTotalXIso M a hlow hneg n).inv =
      (firstQuadrantTotalCofan M a n).inj ⟨(p, q), h⟩ :=
  GradedObject.CofanMapObjFun.ιMapObj_iso_inv
    (firstQuadrantTotalCofanIsColimit M a hlow hneg n) (p, q) h

/-- The forward coordinate map retains the same original summand and translated phase. -/
@[reassoc]
theorem ι_firstQuadrantTotalXIso_hom
    (hlow : ∀ p q : ℤ, p < a → IsZero ((M.X p).X q))
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
    (i j n : ℕ) (h : i + j = n) :
    B.ιTotal (.down ℕ) i j n h ≫ (firstQuadrantTotalXIso M a hlow hneg n).hom =
      firstQuadrantTotalPhase a j • M.ιTotal (.down ℤ) (a + (i : ℤ)) (j : ℤ)
        (a + (n : ℤ)) (by change a + (i : ℤ) + (j : ℤ) = a + (n : ℤ); omega) := by
  have hc := GradedObject.CofanMapObjFun.inj_iso_hom
    (firstQuadrantTotalCofanIsColimit M a hlow hneg n)
    (a + (i : ℤ), (j : ℤ))
    (by change a + (i : ℤ) + (j : ℤ) = a + (n : ℤ); omega)
  change (firstQuadrantTotalCofan M a n).inj _ ≫
    (firstQuadrantTotalXIso M a hlow hneg n).hom = _ at hc
  rw [firstQuadrantTotalCofan_inj M a i j n h, Linear.units_smul_comp] at hc
  have hs := congrArg (fun f => firstQuadrantTotalPhase a j • f) hc
  rw [smul_smul, Int.units_mul_self, one_smul] at hs
  exact hs

end HomologicalComplex₂
