/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
meta import Lean.Elab.Tactic.Omega

/-!
# Finite stupid windows of the same mapped projective resolution

The finite shape retains the natural resolution degrees from 0 through N.
For p<N, the original window inclusion is an isomorphism in the three degrees
used by the native homology short complex. Its p-homology therefore computes
the same native derived object as the given projective resolution. The
functor is applied before truncation; no preservation of resolution exactness
is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ProjectiveResolution

/-- The actual finite natural-resolution segment, with the inherited downward relation. -/
def finiteWindowShape (N : ℕ) : ComplexShape (Fin (N + 1)) where
  Rel i j := (i : ℕ) = (j : ℕ) + 1
  next_eq h h' := by apply Fin.ext; omega
  prev_eq h h' := by apply Fin.ext; omega

/-- The finite-window shape embeds by its original natural degree. -/
def finiteWindowEmbedding (N : ℕ) : (finiteWindowShape N).Embedding (.down ℕ) :=
  ComplexShape.Embedding.mk' _ _ Fin.val Fin.val_injective (fun _ _ => ⟨Eq.symm, Eq.symm⟩)

instance finiteWindowEmbedding_isTruncGE (N : ℕ) : (finiteWindowEmbedding N).IsTruncGE where
  toIsRelIff := by unfold finiteWindowEmbedding; infer_instance
  mem_next := by
    intro j k h
    change (j : ℕ) = k + 1 at h
    refine ⟨⟨k, ?_⟩, rfl⟩
    have hj := j.isLt
    omega

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type u'} [Category.{v'} D] [Abelian D]

/-- The finite stupid window of the actual mapped complex. -/
def finiteWindow (K : ChainComplex D ℕ) (N : ℕ) : ChainComplex D ℕ :=
  K.stupidTrunc (finiteWindowEmbedding N)

/-- Inside the finite window, the same native inclusion induces a homology Iso. -/
theorem finiteWindow_homology_isIso (K : ChainComplex D ℕ) (N p : ℕ) (hp : p < N) :
    IsIso (homologyMap (K.ιStupidTrunc (finiteWindowEmbedding N)) p) := by
  let e := finiteWindowEmbedding N
  let f := K.ιStupidTrunc e
  have hf (k : ℕ) (hk : k ≤ N) : IsIso (f.f k) := by
    let j : Fin (N + 1) := ⟨k, by omega⟩
    exact K.isIso_ιStupidTrunc_f e (i := j) rfl
  have hprev : (ComplexShape.down ℕ).prev p = p + 1 :=
    (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (p + 1) p from rfl)
  have hnext : (ComplexShape.down ℕ).next p ≤ p := by
    by_cases h : p = 0
    · have hn : (ComplexShape.down ℕ).next p = p :=
        (ComplexShape.down ℕ).next_eq_self' p (by
          intro k hk
          change k + 1 = p at hk
          omega)
      rw [hn]
    · have hn : (ComplexShape.down ℕ).next p = p - 1 :=
        (ComplexShape.down ℕ).next_eq' (by change (p - 1) + 1 = p; omega)
      rw [hn]
      omega
  let φ := (shortComplexFunctor D (.down ℕ) p).map f
  haveI : IsIso φ.τ₁ := by
    change IsIso (f.f ((ComplexShape.down ℕ).prev p))
    apply hf
    rw [hprev]
    omega
  haveI : IsIso φ.τ₂ := hf p (Nat.le_of_lt hp)
  haveI : IsIso φ.τ₃ := hf _ (hnext.trans (Nat.le_of_lt hp))
  haveI : IsIso φ := ShortComplex.isIso_of_isIso φ
  have hq : QuasiIsoAt f p := (quasiIsoAt_iff f p).2 inferInstance
  exact (quasiIsoAt_iff_isIso_homologyMap f p).1 hq

variable [HasProjectiveResolutions C] {X : C}

/-- The original mapped finite window computes the native derived object of the same resolution. -/
def finiteWindowDerivedIso (P : ProjectiveResolution X) (F : C ⥤ D) [F.Additive]
    (N p : ℕ) (hp : p < N) :
    (finiteWindow ((F.mapHomologicalComplex (.down ℕ)).obj P.complex) N).homology p ≅
      (F.leftDerived p).obj X := by
  let K := (F.mapHomologicalComplex (.down ℕ)).obj P.complex
  letI := finiteWindow_homology_isIso K N p hp
  exact asIso (homologyMap (K.ιStupidTrunc (finiteWindowEmbedding N)) p) ≪≫
    (P.isoLeftDerivedObj F p).symm

/-- The reader first applies the actual finite-window inclusion on homology. -/
theorem finiteWindowDerivedIso_hom (P : ProjectiveResolution X) (F : C ⥤ D) [F.Additive]
    (N p : ℕ) (hp : p < N) :
    (finiteWindowDerivedIso P F N p hp).hom =
      homologyMap (((F.mapHomologicalComplex (.down ℕ)).obj P.complex).ιStupidTrunc
        (finiteWindowEmbedding N)) p ≫ (P.isoLeftDerivedObj F p).inv := rfl

end CategoryTheory.ProjectiveResolution
