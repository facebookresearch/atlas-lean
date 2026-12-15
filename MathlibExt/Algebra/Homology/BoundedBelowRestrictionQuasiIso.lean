/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.Algebra.Homology.ShortComplex.QuasiIso
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Reflection of quasi-isomorphisms on an original bounded-below complex

Restriction along the native embedding `k ↦ a + k` retains all
nonzero terms. At the first index, the original outgoing degree is
zero, so the native epi/isomorphism/mono short-complex criterion
compares the original and restricted homology. At later indices
the existing native restriction short-complex Iso applies.
All comparisons use the original map and original degree objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

private abbrev boundedBelowEmbedding (a : ℤ) := (ComplexShape.embeddingUpIntGE a).op

private def boundedBelowFirstSC (K : ChainComplex C ℤ) (a : ℤ) :
    K.sc' (a + 1) a (a - 1) ⟶ (K.restriction (boundedBelowEmbedding a)).sc' 1 0 0 where
  τ₁ := (K.restrictionXIso (boundedBelowEmbedding a)
    (by change a + (1 : ℤ) = a + 1; rfl)).inv
  τ₂ := (K.restrictionXIso (boundedBelowEmbedding a)
    (by change a + (0 : ℤ) = a; exact add_zero a)).inv
  τ₃ := 0
  comm₁₂ := by
    change (K.restrictionXIso (boundedBelowEmbedding a) _).inv ≫
        (K.restriction (boundedBelowEmbedding a)).d 1 0 =
      K.d (a + 1) a ≫ (K.restrictionXIso (boundedBelowEmbedding a) _).inv
    rw [restriction_d_eq _ _ (by change a + (1 : ℤ) = a + 1; rfl)
      (by change a + (0 : ℤ) = a; exact add_zero a), Iso.inv_hom_id_assoc]
  comm₂₃ := by
    change _ ≫ (K.restriction (boundedBelowEmbedding a)).d 0 0 = _ ≫ 0
    rw [(K.restriction (boundedBelowEmbedding a)).shape 0 0 (by omega),
      comp_zero, comp_zero]

private theorem boundedBelowFirstSC_quasiIso (K : ChainComplex C ℤ) (a : ℤ)
    (hK : ∀ n : ℤ, n < a → IsZero (K.X n)) :
    ShortComplex.QuasiIso (boundedBelowFirstSC K a) := by
  letI : Epi (boundedBelowFirstSC K a).τ₁ := by
    change Epi (K.restrictionXIso (boundedBelowEmbedding a) _).inv
    infer_instance
  letI : IsIso (boundedBelowFirstSC K a).τ₂ := by
    change IsIso (K.restrictionXIso (boundedBelowEmbedding a) _).inv
    infer_instance
  letI : Mono (boundedBelowFirstSC K a).τ₃ := by
    change Mono (0 : K.X (a - 1) ⟶ (K.restriction (boundedBelowEmbedding a)).X 0)
    exact ⟨fun {Z} f g _ => (hK (a - 1) (by omega)).eq_of_tgt f g⟩
  exact ShortComplex.quasiIso_of_epi_of_isIso_of_mono _

private theorem boundedBelowFirstSC_naturality {K L : ChainComplex C ℤ}
    (f : K ⟶ L) (a : ℤ) :
    (shortComplexFunctor' C (.down ℤ) (a + 1) a (a - 1)).map f ≫
        boundedBelowFirstSC L a =
      boundedBelowFirstSC K a ≫
        (shortComplexFunctor' C (.down ℕ) 1 0 0).map
          (restrictionMap f (boundedBelowEmbedding a)) := by
  apply ShortComplex.hom_ext
  · change f.f (a + 1) ≫ (L.restrictionXIso (boundedBelowEmbedding a) _).inv =
      (K.restrictionXIso (boundedBelowEmbedding a) _).inv ≫
        (restrictionMap f (boundedBelowEmbedding a)).f 1
    rw [restrictionMap_f' _ _ (by change a + (1 : ℤ) = a + 1; rfl),
      Iso.inv_hom_id_assoc]
  · change f.f a ≫ (L.restrictionXIso (boundedBelowEmbedding a) _).inv =
      (K.restrictionXIso (boundedBelowEmbedding a) _).inv ≫
        (restrictionMap f (boundedBelowEmbedding a)).f 0
    rw [restrictionMap_f' _ _ (by change a + (0 : ℤ) = a; exact add_zero a),
      Iso.inv_hom_id_assoc]
  · change _ ≫ 0 = 0 ≫ _
    rw [comp_zero, zero_comp]

private def boundedBelowLaterSC (K : ChainComplex C ℤ) (a : ℤ) (k : ℕ) :
    (K.restriction (boundedBelowEmbedding a)).sc' (k + 2) (k + 1) k ≅
      K.sc' (a + ((k + 1 : ℕ) : ℤ) + 1) (a + ((k + 1 : ℕ) : ℤ))
        (a + ((k + 1 : ℕ) : ℤ) - 1) :=
  restriction.sc'Iso K (boundedBelowEmbedding a) (k + 2) (k + 1) k
    (by change a + ((k + 2 : ℕ) : ℤ) = a + ((k + 1 : ℕ) : ℤ) + 1; omega)
    rfl (by change a + (k : ℤ) = a + ((k + 1 : ℕ) : ℤ) - 1; omega)
    (by simp) (by simp)

private theorem boundedBelowLaterSC_naturality {K L : ChainComplex C ℤ}
    (f : K ⟶ L) (a : ℤ) (k : ℕ) :
    (shortComplexFunctor' C (.down ℤ) (a + ((k + 1 : ℕ) : ℤ) + 1)
        (a + ((k + 1 : ℕ) : ℤ)) (a + ((k + 1 : ℕ) : ℤ) - 1)).map f ≫
        (boundedBelowLaterSC L a k).inv =
      (boundedBelowLaterSC K a k).inv ≫
        (shortComplexFunctor' C (.down ℕ) (k + 2) (k + 1) k).map
          (restrictionMap f (boundedBelowEmbedding a)) := by
  apply ShortComplex.hom_ext
  · change f.f (a + ((k + 1 : ℕ) : ℤ) + 1) ≫
        (L.restrictionXIso (boundedBelowEmbedding a) _).inv =
      (K.restrictionXIso (boundedBelowEmbedding a) _).inv ≫
        (restrictionMap f (boundedBelowEmbedding a)).f (k + 2)
    rw [restrictionMap_f' _ _
      (by change a + ((k + 2 : ℕ) : ℤ) = a + ((k + 1 : ℕ) : ℤ) + 1; omega),
      Iso.inv_hom_id_assoc]
  · change f.f (a + ((k + 1 : ℕ) : ℤ)) ≫
        (L.restrictionXIso (boundedBelowEmbedding a) rfl).inv =
      (K.restrictionXIso (boundedBelowEmbedding a) rfl).inv ≫
        (restrictionMap f (boundedBelowEmbedding a)).f (k + 1)
    rw [restrictionMap_f' _ _ rfl, Iso.inv_hom_id_assoc]
  · change f.f (a + ((k + 1 : ℕ) : ℤ) - 1) ≫
        (L.restrictionXIso (boundedBelowEmbedding a) _).inv =
      (K.restrictionXIso (boundedBelowEmbedding a) _).inv ≫
        (restrictionMap f (boundedBelowEmbedding a)).f k
    rw [restrictionMap_f' _ _
      (by change a + (k : ℤ) = a + ((k + 1 : ℕ) : ℤ) - 1; omega),
      Iso.inv_hom_id_assoc]

/-- Restriction reflects quasi-isomorphism when both original complexes vanish below the cutoff. -/
theorem quasiIso_of_boundedBelow_restriction {K L : ChainComplex C ℤ} (f : K ⟶ L) (a : ℤ)
    (hK : ∀ n : ℤ, n < a → IsZero (K.X n))
    (hL : ∀ n : ℤ, n < a → IsZero (L.X n))
    (hf : QuasiIso (restrictionMap f (ComplexShape.embeddingUpIntGE a).op)) : QuasiIso f := by
  rw [quasiIso_iff]
  intro n
  by_cases hn : n < a
  · rw [quasiIsoAt_iff_isIso_homologyMap]
    exact IsZero.isIso (ExactAt.of_isZero (hK n hn)).isZero_homology
      (ExactAt.of_isZero (hL n hn)).isZero_homology (homologyMap f n)
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, a + (k : ℤ) = n := by
      refine ⟨(n - a).toNat, ?_⟩
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    subst n
    letI : QuasiIso (restrictionMap f (boundedBelowEmbedding a)) := hf
    cases k with
    | zero =>
        simp only [Nat.cast_zero, add_zero]
        let g := (shortComplexFunctor' C (.down ℤ) (a + 1) a (a - 1)).map f
        let r := (shortComplexFunctor' C (.down ℕ) 1 0 0).map
          (restrictionMap f (boundedBelowEmbedding a))
        letI : ShortComplex.QuasiIso r := by
          exact (quasiIsoAt_iff' _ 1 0 0 (by simp) (by simp)).mp inferInstance
        letI : ShortComplex.QuasiIso (boundedBelowFirstSC K a) :=
          boundedBelowFirstSC_quasiIso K a hK
        letI : ShortComplex.QuasiIso (boundedBelowFirstSC L a) :=
          boundedBelowFirstSC_quasiIso L a hL
        letI : ShortComplex.QuasiIso (g ≫ boundedBelowFirstSC L a) := by
          rw [boundedBelowFirstSC_naturality]
          infer_instance
        have hg : ShortComplex.QuasiIso g :=
          ShortComplex.quasiIso_of_comp_right g (boundedBelowFirstSC L a)
        exact (quasiIsoAt_iff' f (a + 1) a (a - 1) (by simp) (by simp)).mpr hg
    | succ k =>
        let g := (shortComplexFunctor' C (.down ℤ) (a + ((k + 1 : ℕ) : ℤ) + 1)
          (a + ((k + 1 : ℕ) : ℤ)) (a + ((k + 1 : ℕ) : ℤ) - 1)).map f
        let r := (shortComplexFunctor' C (.down ℕ) (k + 2) (k + 1) k).map
          (restrictionMap f (boundedBelowEmbedding a))
        letI : ShortComplex.QuasiIso r :=
          (quasiIsoAt_iff' _ (k + 2) (k + 1) k (by simp) (by simp)).mp inferInstance
        letI : ShortComplex.QuasiIso (g ≫ (boundedBelowLaterSC L a k).inv) := by
          rw [boundedBelowLaterSC_naturality]
          infer_instance
        have hg : ShortComplex.QuasiIso g :=
          ShortComplex.quasiIso_of_comp_right g (boundedBelowLaterSC L a k).inv
        exact (quasiIsoAt_iff' f (a + ((k + 1 : ℕ) : ℤ) + 1)
          (a + ((k + 1 : ℕ) : ℤ)) (a + ((k + 1 : ℕ) : ℤ) - 1)
          (by simp) (by simp)).mpr hg

end HomologicalComplex
