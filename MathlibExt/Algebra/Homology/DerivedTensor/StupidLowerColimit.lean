/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.StupidLowerStep
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Filtered.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# Exhaustion by actual lower stupid truncations

For any integer cochain complex K, the native lower stupid truncations K≥d-n form a
sequential diagram with their actual inclusion maps. Its cocone has vertex K. In each module
degree i, the cocone map is an isomorphism once n≥max(0,d-i). This actual bound proves the
colimit property using native degreewise creation of complex colimits.

No upper bound on K is needed for this exhaustion theorem. The upper projective bound is
used separately to prove K-flatness of every stage. A coefficient complex is never truncated
or assumed bounded by this construction.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R]

/-- The actual inclusion of a narrower lower truncation into a wider one. -/
def stupidLowerInclusion (K : Complex R) (a b : ℤ) (hab : b ≤ a) :
    stupidLower K a ⟶ stupidLower K b := by
  letI : (stupidLower K a).IsStrictlyGE b :=
    (stupidLower K a).isStrictlyGE_of_ge b a hab
  exact inv ((stupidLower K a).ιStupidTrunc (ComplexShape.embeddingUpIntGE b)) ≫
    HomologicalComplex.stupidTruncMap (stupidLowerι K a) (ComplexShape.embeddingUpIntGE b)

/-- The inclusion is characterized by its actual map into K. -/
@[reassoc]
theorem stupidLowerInclusion_ι (K : Complex R) (a b : ℤ) (hab : b ≤ a) :
    stupidLowerInclusion K a b hab ≫ stupidLowerι K b = stupidLowerι K a := by
  letI : (stupidLower K a).IsStrictlyGE b :=
    (stupidLower K a).isStrictlyGE_of_ge b a hab
  dsimp only [stupidLowerInclusion]
  rw [Category.assoc, HomologicalComplex.ιStupidTrunc_naturality,
    ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

/-- The actual truncation inclusion of a stage into itself is the identity. -/
theorem stupidLowerInclusion_refl (K : Complex R) (a : ℤ) :
    stupidLowerInclusion K a a (le_refl a) = 𝟙 _ := by
  apply (cancel_mono (stupidLowerι K a)).1
  rw [stupidLowerInclusion_ι, Category.id_comp]

/-- Actual lower-truncation inclusions compose, by monicity of the common map into K. -/
theorem stupidLowerInclusion_comp (K : Complex R) (a b c : ℤ)
    (hab : b ≤ a) (hbc : c ≤ b) :
    stupidLowerInclusion K a b hab ≫ stupidLowerInclusion K b c hbc =
      stupidLowerInclusion K a c (hbc.trans hab) := by
  apply (cancel_mono (stupidLowerι K c)).1
  rw [Category.assoc, stupidLowerInclusion_ι, stupidLowerInclusion_ι,
    stupidLowerInclusion_ι]

/-- The actual sequential lower-truncation diagram, with lower bound d-n at stage n. -/
def stupidLowerDiagram (K : Complex R) (d : ℤ) : ℕ ⥤ Complex R where
  obj n := stupidLower K (d - (n : ℤ))
  map {n m} f := stupidLowerInclusion K (d - (n : ℤ)) (d - (m : ℤ)) (by
    have h := leOfHom f
    omega)
  map_id n := stupidLowerInclusion_refl K _
  map_comp f g := (stupidLowerInclusion_comp K _ _ _ _ _).symm

/-- The sequential exhaustion cocone consists of the original native truncation inclusions. -/
def stupidLowerCocone (K : Complex R) (d : ℤ) : Cocone (stupidLowerDiagram K d) where
  pt := K
  ι :=
    { app n := stupidLowerι K (d - (n : ℤ))
      naturality {n m} f := by
        change stupidLowerInclusion K (d - (n : ℤ)) (d - (m : ℤ)) _ ≫
          stupidLowerι K (d - (m : ℤ)) = stupidLowerι K (d - (n : ℤ)) ≫ 𝟙 K
        rw [Category.comp_id]
        exact stupidLowerInclusion_ι K _ _ _ }

/-- The native lower-truncation inclusion is an isomorphism in every degree in its image. -/
theorem stupidLowerι_f_isIso_of_le (K : Complex R) (a i : ℤ) (hai : a ≤ i) :
    IsIso ((stupidLowerι K a).f i) := by
  let n := (i - a).toNat
  have hn : (ComplexShape.embeddingUpIntGE a).f n = i := by
    change a + (n : ℤ) = i
    dsimp only [n]
    omega
  exact K.isIso_ιStupidTrunc_f (ComplexShape.embeddingUpIntGE a) hn

/-- A sequential cocone whose actual legs are isomorphisms after N is colimiting.
The inverse at N constructs the descent; later legs verify every earlier stage. -/
def sequenceCoconeIsColimitOfEventuallyIso
    {C : Type*} [Category* C] {F : ℕ ⥤ C} (c : Cocone F) (N : ℕ)
    (h : ∀ n : ℕ, N ≤ n → IsIso (c.ι.app n)) : IsColimit c := by
  letI : IsIso (c.ι.app N) := h N (le_refl N)
  refine
    { desc := fun t => inv (c.ι.app N) ≫ t.ι.app N
      fac := ?_
      uniq := ?_ }
  · intro t n
    let k := max N n
    have hNk : N ≤ k := le_max_left _ _
    have hnk : n ≤ k := le_max_right _ _
    letI : IsIso (c.ι.app k) := h k hNk
    have hd : inv (c.ι.app N) ≫ t.ι.app N = inv (c.ι.app k) ≫ t.ι.app k := by
      apply (cancel_epi (c.ι.app N)).1
      rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp,
        ← c.w (homOfLE hNk), Category.assoc, IsIso.hom_inv_id_assoc,
        t.w (homOfLE hNk)]
    rw [hd, ← c.w (homOfLE hnk), Category.assoc, IsIso.hom_inv_id_assoc,
      t.w (homOfLE hnk)]
  · intro t m hm
    apply (cancel_epi (c.ι.app N)).1
    rw [hm N, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

/-- The actual lower-truncation cocone is colimiting. Degree i is already unchanged
at every stage n≥max(0,d-i), and native complex colimits are created degreewise. -/
def stupidLowerCoconeIsColimit (K : Complex R) (d : ℤ) :
    IsColimit (stupidLowerCocone K d) :=
  HomologicalComplex.isColimitOfEval (stupidLowerDiagram K d) (stupidLowerCocone K d)
    (fun i => sequenceCoconeIsColimitOfEventuallyIso
      ((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℤ) i).mapCocone
        (stupidLowerCocone K d)) (d - i).toNat (fun n hn => by
          change IsIso ((stupidLowerι K (d - (n : ℤ))).f i)
          exact stupidLowerι_f_isIso_of_le K _ i (by omega)))

/-- The actual sequential lower truncations recover the entire original cochain complex. -/
def stupidLowerColimitIso (K : Complex R) (d : ℤ) :
    colimit (stupidLowerDiagram K d) ≅ K :=
  (colimit.isColimit (stupidLowerDiagram K d)).coconePointUniqueUpToIso
    (stupidLowerCoconeIsColimit K d)

end ModuleCat.DerivedTensor
