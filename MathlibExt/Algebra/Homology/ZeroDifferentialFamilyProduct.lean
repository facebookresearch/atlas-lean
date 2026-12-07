/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.ZeroDifferentialFamily
public import MathlibExt.Algebra.Homology.SequentialKInjectiveProducts
public meta import Lean.Elab.Tactic.Omega

/-!
# The actual varying-degree single product of an unbounded zero family

The native integer/natural equivalence indexes the original single-degree
complexes. The literal zero family has its native single projections as a
product cone. In each degree exactly the corresponding factor is nonzero;
its actual self-degree isomorphism proves the degree cone limit. Native
degree evaluation then earns the actual cochain product isomorphism.

If the original degree objects are injective, each single factor is natively
K-injective. The existing public countable-product K-injectivity engine and
the earned product isomorphism prove K-injectivity of the original unbounded
zero family. No new product homotopy or replacement engine is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.ZeroDifferentialFamilyProduct

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]

def degree (n : ℕ) : ℤ := (Denumerable.eqv ℤ).symm n
def index (q : ℤ) : ℕ := Denumerable.eqv ℤ q

@[simp]
theorem degree_index (q : ℤ) : degree (index q) = q := Equiv.symm_apply_apply _ q

@[simp]
theorem index_degree (n : ℕ) : index (degree n) = n := Equiv.apply_symm_apply _ n

def factors (X : ℤ → C) (n : ℕ) := (single C (ComplexShape.up ℤ) (degree n)).obj (X (degree n))

def tower (X : ℤ → C) : ℕᵒᵖ ⥤ CochainComplex C ℤ :=
  Functor.ofOpSequence (X := factors X) (fun _ => 0)

def projection (X : ℤ → C) (n : ℕ) : ZeroDifferentialFamily.complex X ⟶ factors X n :=
  ZeroDifferentialFamily.project X (degree n)

def diagram (X : ℤ → C) : Discrete ℕ ⥤ CochainComplex C ℤ := Discrete.functor (factors X)

def cone (X : ℤ → C) : Cone (diagram X) where
  pt := ZeroDifferentialFamily.complex X
  π := Discrete.natTrans (projection X)

/-- The original self-degree factor isomorphism in the unique active slot. -/
def activeIso (X : ℤ → C) (q : ℤ) : (factors X (index q)).X q ≅ X q := by
  simpa only [factors, degree_index] using singleObjXSelf (ComplexShape.up ℤ) q (X q)

@[simp]
theorem projection_active (X : ℤ → C) (q : ℤ) :
    (projection X (index q)).f q = (activeIso X q).inv := by
  simp only [projection, activeIso, degree_index, ZeroDifferentialFamily.project,
    mkHomToSingle_f, Category.id_comp]

theorem factor_isZero (X : ℤ → C) (q : ℤ) (n : ℕ) (hn : n ≠ index q) :
    IsZero ((factors X n).X q) := by
  apply isZero_single_obj_X
  intro h
  apply hn
  have hh := congrArg index h
  simpa only [index_degree] using hh.symm

/-- The native degree cone is an actual limit through its original active
projection and the zero off-degree coefficient objects. -/
def degreeIsLimit (X : ℤ → C) (q : ℤ) :
    IsLimit ((eval C (ComplexShape.up ℤ) q).mapCone (cone X)) where
  lift s := s.π.app (Discrete.mk (index q)) ≫ (activeIso X q).hom
  fac s n := by
    obtain ⟨n⟩ := n
    by_cases hn : n = index q
    · subst n
      simp only [Functor.mapCone_π_app, Discrete.natTrans_app, eval_map,
        projection_active, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · exact (factor_isZero X q n hn).eq_of_tgt _ _
  uniq s f h := by
    have hh := h (Discrete.mk (index q))
    simp only [Functor.mapCone_π_app, Discrete.natTrans_app, eval_map,
      projection_active] at hh
    apply (cancel_mono (activeIso X q).inv).1
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hh

def coneIsLimit (X : ℤ → C) : IsLimit (cone X) :=
  HomologicalComplex.isLimitOfEval (diagram X) (cone X) (degreeIsLimit X)

/-- The isomorphism is earned from the actual product cone and retains
its original native single projections. -/
def productIso (X : ℤ → C) : ZeroDifferentialFamily.complex X ≅ sequentialProduct (tower X) :=
  IsLimit.conePointUniqueUpToIso (coneIsLimit X) (limit.isLimit (diagram X))

@[reassoc]
theorem productIso_hom_projection (X : ℤ → C) (n : ℕ) :
    (productIso X).hom ≫ Pi.π (factors X) n = projection X n :=
  IsLimit.conePointUniqueUpToIso_hom_comp (coneIsLimit X) (limit.isLimit (diagram X)) (Discrete.mk n)

section Injective

variable (X : ℤ → C) [∀ q : ℤ, Injective (X q)]

local instance factor_injective (n : ℕ) (q : ℤ) : Injective ((factors X n).X q) := by
  by_cases hq : q = degree n
  · subst q
    exact Injective.of_iso (singleObjXSelf (ComplexShape.up ℤ) (degree n) (X (degree n))).symm inferInstance
  · exact (isZero_single_obj_X (ComplexShape.up ℤ) (degree n) (X (degree n)) q hq).injective

local instance factor_lowerBound (n : ℕ) : (factors X n).IsStrictlyGE (degree n) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro q hq
  exact isZero_single_obj_X (ComplexShape.up ℤ) (degree n) (X (degree n)) q (by omega)

local instance factor_isKInjective (n : ℕ) : (factors X n).IsKInjective :=
  CochainComplex.isKInjective_of_injective (factors X n) (degree n)

/-- Reuse the original public product engine and transport its earned
K-injectivity to the literal original unbounded complex. -/
theorem complex_isKInjective : (ZeroDifferentialFamily.complex X).IsKInjective := by
  haveI (n : ℕ) : ((tower X).obj (op n)).IsKInjective := factor_isKInjective X n
  haveI := SequentialKInjectiveProducts.product_isKInjective (tower X)
  exact CochainComplex.isKInjective_of_iso (productIso X).symm

end Injective

end CochainComplex.ZeroDifferentialFamilyProduct
