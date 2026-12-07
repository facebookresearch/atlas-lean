/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.CochainComplexPlus
public import Mathlib.CategoryTheory.Functor.OfSequence
public meta import Lean.Elab.Tactic.Omega

/-!
# The literal lower smart-truncation tower of a cochain complex

The canonical projections I→τ≥−n I form a compatible inverse tower. A map
τ≥a I→τ≥b I for a≤b is obtained by applying native truncation to the original
projection and then cancelling the native truncation of its strictly supported
target. Native projection naturality gives its literal factor equation.

The bonding maps therefore form a strict tower through the native sequence
constructor. The actual original projection is a quasi-isomorphism in every
degree above the cut, while each lower cohomology object is zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SmartTruncationTower

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The original native lower smart truncation. -/
abbrev cut (I : CochainComplex C ℤ) (n : ℕ) := I.truncGE (-(n : ℤ))

abbrev projection (I : CochainComplex C ℤ) (n : ℕ) := I.πTruncGE (-(n : ℤ))

/-- A comparison of actual native cuts, with its target cancellation earned
from the native strict-support property. -/
def desc (I : CochainComplex C ℤ) (a b : ℤ) (hab : a ≤ b) : I.truncGE a ⟶ I.truncGE b := by
  haveI : (I.truncGE b).IsStrictlyGE a := (I.truncGE b).isStrictlyGE_of_ge a b hab
  exact CochainComplex.truncGEMap (I.πTruncGE b) a ≫ inv ((I.truncGE b).πTruncGE a)

@[reassoc]
theorem projection_desc (I : CochainComplex C ℤ) (a b : ℤ) (hab : a ≤ b) :
    I.πTruncGE a ≫ desc I a b hab = I.πTruncGE b := by
  haveI : (I.truncGE b).IsStrictlyGE a := (I.truncGE b).isStrictlyGE_of_ge a b hab
  dsimp only [desc]
  rw [Category.assoc, CochainComplex.πTruncGE_naturality,
    Category.assoc, IsIso.hom_inv_id, Category.comp_id]

@[simp]
theorem desc_refl (I : CochainComplex C ℤ) (a : ℤ) : desc I a a le_rfl = 𝟙 _ := by
  apply (cancel_epi (I.πTruncGE a)).1
  rw [projection_desc, Category.comp_id]

@[reassoc]
theorem desc_comp (I : CochainComplex C ℤ) (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    desc I a b hab ≫ desc I b c hbc = desc I a c (hab.trans hbc) := by
  apply (cancel_epi (I.πTruncGE a)).1
  rw [← Category.assoc, projection_desc, projection_desc, projection_desc]

def object (I : CochainComplex C ℤ) (n : ℕ) : CochainComplex.Plus C :=
  ⟨cut I n, ⟨-(n : ℤ), inferInstance⟩⟩

def bond (I : CochainComplex C ℤ) (n : ℕ) : object I (n + 1) ⟶ object I n :=
  ObjectProperty.homMk (desc I (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (by omega))

@[reassoc]
theorem projection_bond (I : CochainComplex C ℤ) (n : ℕ) :
    projection I (n + 1) ≫ (bond I n).hom = projection I n :=
  projection_desc I _ _ (by omega)

/-- The literal native lower smart-truncation sequence in the bounded category. -/
def towerPlus (I : CochainComplex C ℤ) : ℕᵒᵖ ⥤ CochainComplex.Plus C :=
  Functor.ofOpSequence (bond I)

def tower (I : CochainComplex C ℤ) : ℕᵒᵖ ⥤ CochainComplex C ℤ := towerPlus I ⋙ CochainComplex.Plus.ι C

/-- The original projections give an actual cone, using literal adjacent
compatibility and the native natural-transformation sequence constructor. -/
def cone (I : CochainComplex C ℤ) : Cone (tower I) :=
  Cone.mk I (NatTrans.ofOpSequence (projection I) (fun n => by
    simp only [tower, towerPlus, Functor.comp_map, Functor.ofOpSequence_map_homOfLE_succ,
      Functor.const_map, Category.id_comp]
    exact (projection_bond I n).symm))

theorem projection_quasiIsoAt (I : CochainComplex C ℤ) (n : ℕ) (q : ℤ) (hq : -(n : ℤ) ≤ q) :
    QuasiIsoAt (projection I n) q := I.quasiIsoAt_πTruncGE (-(n : ℤ)) q hq

/-- In a degree strictly above the native smart boundary, the original
projection component is itself an isomorphism. -/
theorem projection_component_isIso (I : CochainComplex C ℤ) (n : ℕ) (q : ℤ) (hq : -(n : ℤ) < q) :
    IsIso ((projection I n).f q) := by
  let e := ComplexShape.embeddingUpIntGE (-(n : ℤ))
  let k : ℕ := (q + (n : ℤ)).toNat
  have hk : e.f k = q := by dsimp [e, k]; omega
  have hrel : (ComplexShape.up ℕ).Rel (k - 1) k := by
    change k - 1 + 1 = k
    dsimp [k]
    omega
  have hnb : ¬ e.BoundaryGE k := e.not_boundaryGE_next hrel
  change IsIso ((HomologicalComplex.πTruncGE I e).f q)
  dsimp only [HomologicalComplex.πTruncGE]
  rw [e.isIso_liftExtend_f_iff _ _ hk]
  exact I.isIso_restrictionToTruncGE' e k hnb

theorem cut_homology_below_isZero (I : CochainComplex C ℤ) (n : ℕ) (q : ℤ) (hq : q < -(n : ℤ)) :
    IsZero ((cut I n).homology q) :=
  ((cut I n).sc q).isZero_homology_of_isZero_X₂
    ((cut I n).isZero_of_isStrictlyGE (-(n : ℤ)) q hq)

end CochainComplex.SmartTruncationTower
