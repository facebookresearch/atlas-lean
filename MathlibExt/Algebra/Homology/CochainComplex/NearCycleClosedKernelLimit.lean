/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.NearCycleTower
public import Mathlib.CategoryTheory.Limits.HasLimits
meta import Lean.Elab.Tactic.Omega

/-!
# Compatible near cycles and the original closed kernel

The kernel of the original degree differential has a canonical cone over the
near-cycle tower. If the later quotient projections jointly detect zero in
the next degree, this cone is a limit cone. Its universal map is computed
from the offset-zero leg of the original cone.

This compares compatible near cycles with actual closed elements. It does
not assert that finite-stage epimorphisms remain epimorphisms after taking
limits, or identify a homology quotient with a spectral-sequence infinity
term.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CochainComplex.DecreasingDiagram

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasKernels C] [HasCokernels C]
    (F : ℤᵒᵖ ⥤ CochainComplex C ℤ) (p n : ℤ)

/-- Actual closed elements give compatible elements in every near-cycle kernel. -/
def closedKernelCone : Cone (tower F p n) where
  pt := kernel ((F.obj (op p)).d n (n + 1))
  π :=
    { app := fun i => lift F p i.unop n
        (kernel.ι ((F.obj (op p)).d n (n + 1))) (by
          simp only [nearCycleTest, ← Category.assoc, kernel.condition, zero_comp])
      naturality := by
        intro i j f
        simp only [Functor.const_obj_map, Category.id_comp]
        apply (cancel_mono (ι F p j.unop n)).1
        simp only [tower, Category.assoc, map_ι, lift_ι, inclusion_self,
          HomologicalComplex.id_f, Category.comp_id] }

/-- Each leg of the closed-kernel cone retains the original kernel inclusion. -/
@[reassoc (attr := simp)]
theorem closedKernelCone_ι (r : ℕ) :
    (closedKernelCone F p n).π.app (op r) ≫ ι F p r n =
      kernel.ι ((F.obj (op p)).d n (n + 1)) :=
  kernel.lift_ι _ _ _

/-- The offset-zero leg of an actual near-cycle cone determines its degree map. -/
def nearCycleConeToPiece (s : Cone (tower F p n)) :
    s.pt ⟶ (F.obj (op p)).X n :=
  s.π.app (op 0) ≫ ι F p 0 n

/-- Every original leg gives the same degree map, without choosing a lift. -/
theorem nearCycleConeToPiece_eq (s : Cone (tower F p n)) (r : ℕ) :
    s.π.app (op r) ≫ ι F p r n = nearCycleConeToPiece F p n s := by
  have h := congrArg (fun a => a ≫ ι F p 0 n)
    (s.w ((homOfLE (show 0 ≤ r from Nat.zero_le r)).op))
  simpa only [tower, Category.assoc, map_ι, inclusion_self,
    HomologicalComplex.id_f, Category.comp_id, nearCycleConeToPiece] using h

/-- The differential of the degree map vanishes in every original later quotient. -/
@[reassoc]
theorem nearCycleConeToPiece_d_π (s : Cone (tower F p n)) (r : ℕ) :
    nearCycleConeToPiece F p n s ≫ (F.obj (op p)).d n (n + 1) ≫
      cokernel.π ((inclusion F p (p + (r : ℤ)) (by omega)).f (n + 1)) = 0 := by
  rw [← nearCycleConeToPiece_eq F p n s r]
  simp only [Category.assoc, ι_d_π, comp_zero]

/-- Joint detection by the actual quotients makes compatible near cycles closed. -/
theorem nearCycleConeToPiece_d
    (hsep : ∀ (W : C) (a : W ⟶ (F.obj (op p)).X (n + 1)),
      (∀ r : ℕ, a ≫
        cokernel.π ((inclusion F p (p + (r : ℤ)) (by omega)).f (n + 1)) = 0) → a = 0)
    (s : Cone (tower F p n)) :
    nearCycleConeToPiece F p n s ≫ (F.obj (op p)).d n (n + 1) = 0 := by
  apply hsep
  intro r
  simpa only [Category.assoc] using nearCycleConeToPiece_d_π F p n s r

/-- The actual closed kernel is the limit of the near-cycle tower under quotient separation. -/
def closedKernelConeIsLimit
    (hsep : ∀ (W : C) (a : W ⟶ (F.obj (op p)).X (n + 1)),
      (∀ r : ℕ, a ≫
        cokernel.π ((inclusion F p (p + (r : ℤ)) (by omega)).f (n + 1)) = 0) → a = 0) :
    IsLimit (closedKernelCone F p n) where
  lift s := kernel.lift _ (nearCycleConeToPiece F p n s)
    (nearCycleConeToPiece_d F p n hsep s)
  fac s j := by
    apply (cancel_mono (ι F p j.unop n)).1
    change (kernel.lift _ (nearCycleConeToPiece F p n s)
        (nearCycleConeToPiece_d F p n hsep s) ≫
        (closedKernelCone F p n).π.app j) ≫ ι F p j.unop n =
      s.π.app j ≫ ι F p j.unop n
    rw [Category.assoc, closedKernelCone_ι, kernel.lift_ι]
    exact (nearCycleConeToPiece_eq F p n s j.unop).symm
  uniq s m hm := by
    apply (cancel_mono (kernel.ι ((F.obj (op p)).d n (n + 1)))).1
    rw [kernel.lift_ι]
    have h := congrArg (fun a => a ≫ ι F p 0 n) (hm (op 0))
    simpa only [Category.assoc, closedKernelCone_ι, nearCycleConeToPiece] using h

/-- Quotient separation supplies the actual near-cycle limit, rather than assuming it. -/
theorem closedKernelCone_hasLimit
    (hsep : ∀ (W : C) (a : W ⟶ (F.obj (op p)).X (n + 1)),
      (∀ r : ℕ, a ≫
        cokernel.π ((inclusion F p (p + (r : ℤ)) (by omega)).f (n + 1)) = 0) → a = 0) :
    HasLimit (tower F p n) :=
  ⟨⟨closedKernelCone F p n, closedKernelConeIsLimit F p n hsep⟩⟩

/-- The chosen near-cycle limit has the canonical original closed-kernel comparison. -/
def closedKernelLimitIso [HasLimit (tower F p n)]
    (hsep : ∀ (W : C) (a : W ⟶ (F.obj (op p)).X (n + 1)),
      (∀ r : ℕ, a ≫
        cokernel.π ((inclusion F p (p + (r : ℤ)) (by omega)).f (n + 1)) = 0) → a = 0) :
    limit (tower F p n) ≅ kernel ((F.obj (op p)).d n (n + 1)) :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit _) (closedKernelConeIsLimit F p n hsep)

/-- The limit comparison is computed by the original offset-zero projection. -/
@[reassoc]
theorem closedKernelLimitIso_hom_ι [HasLimit (tower F p n)]
    (hsep : ∀ (W : C) (a : W ⟶ (F.obj (op p)).X (n + 1)),
      (∀ r : ℕ, a ≫
        cokernel.π ((inclusion F p (p + (r : ℤ)) (by omega)).f (n + 1)) = 0) → a = 0) :
    (closedKernelLimitIso F p n hsep).hom ≫
      kernel.ι ((F.obj (op p)).d n (n + 1)) =
        limit.π (tower F p n) (op 0) ≫ ι F p 0 n := by
  have h := congrArg (fun a => a ≫ ι F p 0 n)
    (IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _)
      (closedKernelConeIsLimit F p n hsep) (op 0))
  simpa only [Category.assoc, closedKernelCone_ι, closedKernelLimitIso] using h

/-- Filtration inclusions induce the original kernel maps on compatible near cycles. -/
@[reassoc]
theorem closedKernelLimitIso_map (q : ℤ) (hpq : p ≤ q)
    [HasLimit (tower F p n)] [HasLimit (tower F q n)]
    (hsepp : ∀ (W : C) (a : W ⟶ (F.obj (op p)).X (n + 1)),
      (∀ r : ℕ, a ≫
        cokernel.π ((inclusion F p (p + (r : ℤ)) (by omega)).f (n + 1)) = 0) → a = 0)
    (hsepq : ∀ (W : C) (a : W ⟶ (F.obj (op q)).X (n + 1)),
      (∀ r : ℕ, a ≫
        cokernel.π ((inclusion F q (q + (r : ℤ)) (by omega)).f (n + 1)) = 0) → a = 0) :
    limMap (towerMap F p q hpq n) ≫ (closedKernelLimitIso F p n hsepp).hom =
      (closedKernelLimitIso F q n hsepq).hom ≫
        kernel.map ((F.obj (op q)).d n (n + 1)) ((F.obj (op p)).d n (n + 1))
          ((inclusion F p q hpq).f n) ((inclusion F p q hpq).f (n + 1))
          ((inclusion F p q hpq).comm n (n + 1)).symm := by
  apply (cancel_mono (kernel.ι ((F.obj (op p)).d n (n + 1)))).1
  rw [Category.assoc, closedKernelLimitIso_hom_ι, ← Category.assoc, limMap_π]
  simp only [Category.assoc, towerMap, map_ι, kernel.map, kernel.lift_ι,
    closedKernelLimitIso_hom_ι_assoc]

end CochainComplex.DecreasingDiagram
