/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.CountableRoos.FiniteStrip
public import MathlibExt.Algebra.Homology.CountableRoos.TotalProjection

/-!
# Original product-total coordinates of the unbounded two-diagonal model

The actual chosen opposite-category total gives products in the original
module category. On either of its two diagonals, the native coproduct
universal property is reindexed by the original nonnegative resolution
coordinate. The resulting charts are constructed from the actual original
total inclusions; no product-total comparison is supplied as a hypothesis.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open LinearMap.CountableRoos
open HomologicalComplex₂.CountableRoos

universe u v

namespace ModuleCat.CountableRoos.Realization

variable {k : Type u} [CommRing k]
  {V : Type v} [AddCommGroup V] [Module k V]

abbrev coefficient := ModuleCat.of k V

def K (ρ : V →ₗ[k] V) : HomologicalComplex₂ (ModuleCat k)ᵒᵖ (.down ℤ) (.down ℤ) :=
  model (coefficient (k := k) (V := V)) 0 (ModuleCat.ofHom ρ) none

instance K_hasTotal (ρ : V →ₗ[k] V) : (K ρ).HasTotal (.down ℤ) := by
  dsimp [K]
  infer_instance

abbrev total (ρ : V →ₗ[k] V) := (K ρ).dualResolutionTotal

private theorem diagonal_cases (a : Fin 2) : (a.val : ℤ) = 0 ∨ (a.val : ℤ) = 1 := by
  have ha := a.isLt
  omega

private theorem diagonal_cell (a : Fin 2) (i j : ℤ)
    (h : i + j = (a.val : ℤ)) (hj : (a.val : ℤ) ≤ j) : Cell 0 none i j := by
  rcases diagonal_cases a with ha | ha
  · simp only [Cell]
    omega
  · simp only [Cell]
    omega

def cellDegreeIso (ρ : V →ₗ[k] V) (a : Fin 2) (i j : ℤ)
    (h : i + j = (a.val : ℤ)) (hj : (a.val : ℤ) ≤ j) :
    Opposite.unop (((K ρ).X i).X j) ≅ coefficient (k := k) (V := V) :=
  (modelCellIso (coefficient (k := k) (V := V)) 0 (ModuleCat.ofHom ρ)
    (diagonal_cell a i j h hj)).symm.unop

def degreeProjection (ρ : V →ₗ[k] V) (a : Fin 2) (m : ℕ) :
    (total ρ).X (a.val : ℤ) ⟶ coefficient (k := k) (V := V) :=
  actualTotalProjection (K ρ) (-(m : ℤ)) ((a.val : ℤ) + m) (a.val : ℤ) (by omega) ≫
    (cellDegreeIso ρ a (-(m : ℤ)) ((a.val : ℤ) + m) (by omega) (by omega)).hom

def degreeFan (ρ : V →ₗ[k] V) (a : Fin 2) :
    Fan (fun _ : ℕ => coefficient (k := k) (V := V)) :=
  Fan.mk ((total ρ).X (a.val : ℤ)) (degreeProjection ρ a)

def degreeFanIsLimit (ρ : V →ₗ[k] V) (a : Fin 2) : IsLimit (degreeFan ρ a) := by
  let μ (s : Fan (fun _ : ℕ => coefficient (k := k) (V := V)))
      (i j : ℤ) (h : i + j = (a.val : ℤ)) :
      (((K ρ).X i).X j) ⟶ Opposite.op s.pt :=
    if hj : (a.val : ℤ) ≤ j then
      (cellDegreeIso ρ a i j h hj).inv.op ≫
        (s.π.app (Discrete.mk (j - (a.val : ℤ)).toNat)).op else 0
  let lift (s : Fan (fun _ : ℕ => coefficient (k := k) (V := V))) :
      s.pt ⟶ (degreeFan ρ a).pt :=
    ((K ρ).totalDesc (μ s)).unop
  have hfac (s : Fan (fun _ : ℕ => coefficient (k := k) (V := V))) (m : ℕ) :
      lift s ≫ degreeProjection ρ a m = s.π.app (Discrete.mk m) := by
    apply Quiver.Hom.op_inj
    change
      (cellDegreeIso ρ a (-(m : ℤ)) ((a.val : ℤ) + m) (by omega) (by omega)).hom.op ≫
        (K ρ).ιTotal (.down ℤ) (-(m : ℤ)) ((a.val : ℤ) + m) (a.val : ℤ) (by omega) ≫
          (K ρ).totalDesc (μ s) = (s.π.app (Discrete.mk m)).op
    rw [(K ρ).ι_totalDesc (μ s)]
    have hj : (a.val : ℤ) ≤ (a.val : ℤ) + m := by omega
    have hm : (((a.val : ℤ) + m) - (a.val : ℤ)).toNat = m := by omega
    simp only [μ, dif_pos hj, hm, ← op_comp, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  refine { lift := lift, fac := ?_, uniq := ?_ }
  · intro s j
    rcases j with ⟨m⟩
    exact hfac s m
  · intro s g hg
    apply Quiver.Hom.op_inj
    apply HomologicalComplex₂.total.hom_ext (.down ℤ)
    intro i j h
    have hsum : i + j = (a.val : ℤ) := h
    by_cases hj : (a.val : ℤ) ≤ j
    · let m := (j - (a.val : ℤ)).toNat
      have hi : i = -(m : ℤ) := by dsimp [m]; omega
      have hj' : j = (a.val : ℤ) + m := by dsimp [m]; omega
      let e := cellDegreeIso ρ a i j hsum hj
      apply (cancel_epi e.hom.op).1
      have hproj : degreeProjection ρ a m =
          actualTotalProjection (K ρ) i j (a.val : ℤ) hsum ≫ e.hom := by
        dsimp only [e]
        rw [hi, hj']
        rfl
      have h₁ := congrArg Quiver.Hom.op (hg (Discrete.mk m))
      have h₂ := congrArg Quiver.Hom.op (hfac s m)
      rw [hproj] at h₁ h₂
      simpa only [degreeFan, actualTotalProjection, op_comp, Quiver.Hom.op_unop,
        Category.assoc, lift] using h₁.trans h₂.symm
    · have hcell : ¬ Cell 0 none i j := by
        intro hc
        have ha := diagonal_cases a
        simp only [Cell] at hc
        omega
      have hz : IsZero (((K ρ).X i).X j) :=
        model_isZero_of_not_cell (coefficient (k := k) (V := V)) 0
          (ModuleCat.ofHom ρ) none i j hcell
      exact hz.eq_of_src _ _

def sequenceFan : Fan (fun _ : ℕ => coefficient (k := k) (V := V)) :=
  Fan.mk (ModuleCat.of k (Sequences V)) (fun n => ModuleCat.ofHom (LinearMap.proj n))

def sequenceFanIsLimit : IsLimit (sequenceFan (k := k) (V := V)) where
  lift s := ModuleCat.ofHom (LinearMap.pi (fun n => (s.π.app (Discrete.mk n)).hom))
  fac s j := by rcases j with ⟨n⟩; ext x; rfl
  uniq s g hg := by
    ext x n
    exact congrArg (fun f => f x) (hg (Discrete.mk n))

/-- The chart is earned from the original chosen total and the explicit
sequence product, rather than imposed as an input. -/
def degreeIso (ρ : V →ₗ[k] V) (a : Fin 2) :
    (total ρ).X (a.val : ℤ) ≅ ModuleCat.of k (Sequences V) :=
  (degreeFanIsLimit ρ a).conePointUniqueUpToIso (sequenceFanIsLimit (k := k) (V := V))

@[reassoc]
theorem degreeIso_hom_projection (ρ : V →ₗ[k] V) (a : Fin 2) (n : ℕ) :
    (degreeIso ρ a).hom ≫ ModuleCat.ofHom (LinearMap.proj n) = degreeProjection ρ a n :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk n)

@[reassoc]
theorem degreeIso_inv_projection (ρ : V →ₗ[k] V) (a : Fin 2) (n : ℕ) :
    (degreeIso ρ a).inv ≫ degreeProjection ρ a n = ModuleCat.ofHom (LinearMap.proj n) :=
  IsLimit.conePointUniqueUpToIso_inv_comp _ _ (Discrete.mk n)

abbrev degreeZeroIso (ρ : V →ₗ[k] V) := degreeIso ρ (0 : Fin 2)

abbrev degreeOneIso (ρ : V →ₗ[k] V) := degreeIso ρ (1 : Fin 2)

/-- Arbitrary original diagonal coordinates are the retained nonnegative
sequence coordinate once their actual integer index is identified. -/
theorem projection_eq_degreeProjection (ρ : V →ₗ[k] V) (a : Fin 2)
    (i j : ℤ) (h : i + j = (a.val : ℤ)) (hj : (a.val : ℤ) ≤ j)
    (m : ℕ) (hi : i = -(m : ℤ)) (hj' : j = (a.val : ℤ) + m) :
    actualTotalProjection (K ρ) i j (a.val : ℤ) h ≫ (cellDegreeIso ρ a i j h hj).hom =
      degreeProjection ρ a m := by
  rw [hi, hj']
  rfl

/-- The same original total has no other nonzero degree objects. -/
theorem total_degree_isZero (ρ : V →ₗ[k] V) (n : ℤ) (h₀ : n ≠ 0) (h₁ : n ≠ 1) :
    IsZero ((total ρ).X n) := by
  have hz : IsZero (((K ρ).total (.down ℤ)).X n) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply HomologicalComplex₂.total.hom_ext (.down ℤ)
    intro i j h
    have hsum : i + j = n := h
    have hX : IsZero (((K ρ).X i).X j) :=
      model_isZero_of_total_ne (coefficient (k := k) (V := V)) 0
        (ModuleCat.ofHom ρ) none i j (by omega) (by omega)
    simpa only [Category.comp_id, comp_zero] using
      hX.eq_of_src ((K ρ).ιTotal (.down ℤ) i j n h) 0
  exact hz.unop

end ModuleCat.CountableRoos.Realization
