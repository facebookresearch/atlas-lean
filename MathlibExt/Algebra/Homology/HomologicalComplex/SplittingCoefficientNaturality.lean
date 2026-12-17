/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplittingCompatibleMaps
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Native coefficient maps on normalized split complexes

For zero-preserving functors \(F,G:C\to D\), the native map of complexes
associated to \(\tau:F\to G\) is compatible with the existing mapped
splittings. This holds for every complex shape and does not require an
invertible transformation or exact coefficient functor.

Mapping commutes with reflexive normalization without additivity. Standard
normalization also commutes with mapping when the functor is additive. Native
coefficient maps therefore preserve the given normalized components. Source
and coefficient maps retain their original naturality square.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uE vE w

namespace HomologicalComplex.Splitting

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {E : Type uE} [Category.{vE} E] {I : Type w} {c : ComplexShape I}

section ZeroMorphisms

variable [HasZeroMorphisms C] [HasZeroMorphisms D] {K L : HomologicalComplex C c}

/-- **An arbitrary native coefficient map preserves the actual splitting.**
Let \(C,D\) have zero morphisms, \(K\) have arbitrary shape \(c\), and
\(s\) split \(K\). For zero-preserving \(F,G:C\to D\) and any
\(\tau:F\to G\), its native complex map is compatible with \(F(s),G(s)\).

Source: derived here. -/
theorem compatible_coefficient (s : Splitting K) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) :
    Compatible (s.map F) (s.map G) ((NatTrans.mapHomologicalComplex τ c).app K) := by
  intro i j
  change F.map (s.hom i j) ≫ τ.app (K.X j) = τ.app (K.X i) ≫ G.map (s.hom i j)
  exact τ.naturality _

/-- **Reflexive normalization commutes with a zero-preserving coefficient.**
For a splitting \(s\) of an arbitrary-shape complex \(K\) in \(C\), and
zero-preserving \(F:C\to D\), the existing reverse maps satisfy
\(F(s^{\mathrm{ref}})=(F(s))^{\mathrm{ref}}\).

Source: derived here. -/
theorem map_reflexive (s : Splitting K) (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    s.reflexive.map F = (s.map F).reflexive := by
  apply Splitting.ext
  intro i j
  change F.map (s.hom i j ≫ K.d j i ≫ s.hom i j) =
    F.map (s.hom i j) ≫ F.map (K.d j i) ≫ F.map (s.hom i j)
  rw [F.map_comp, F.map_comp]

/-- **Coefficient mapping commutes with actual isomorphism transport.** Let
\(s\) split \(K\), let \(e:K\cong L\) be an actual complex isomorphism,
and let \(F:C\to D\) preserve zero morphisms. Mapping \(s^e\) equals
transporting \(F(s)\) by the native mapped isomorphism \(F(e)\).

Source: derived here. -/
theorem map_ofIso (s : Splitting K) (e : K ≅ L) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] :
    (s.ofIso e).map F = (s.map F).ofIso ((F.mapHomologicalComplex c).mapIso e) := by
  apply Splitting.ext
  intro i j
  change F.map (e.inv.f i ≫ s.hom i j ≫ e.hom.f j) =
    F.map (e.inv.f i) ≫ F.map (s.hom i j) ≫ F.map (e.hom.f j)
  rw [F.map_comp, F.map_comp]

/-- **The native functor-composition isomorphism preserves the mapped splitting.**
Let \(C,D,E\) have zero morphisms, \(K\) have shape \(c\) and splitting
\(s\), and let \(F:C\to D\), \(G:D\to E\) preserve zero morphisms.
Transporting \(G(F(s))\) through the actual native functor-composition
isomorphism gives the existing splitting \((G\circ F)(s)\).

Source: derived here. -/
theorem map_comp_ofIso [HasZeroMorphisms E] (s : Splitting K)
    (F : C ⥤ D) (G : D ⥤ E) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] :
    ((s.map F).map G).ofIso
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).app K) =
      s.map (F ⋙ G) := by
  apply Splitting.ext
  intro i j
  change (𝟙 _ ≫ G.map (F.map (s.hom i j)) ≫ 𝟙 _) = G.map (F.map (s.hom i j))
  rw [Category.id_comp, Category.comp_id]

/-- **The native identity-functor isomorphism preserves the original splitting.**
For a shape-\(c\) complex \(K\) in a category \(C\) with zero morphisms
and splitting \(s\), transporting its identity-functor image through the
native identity isomorphism recovers the same \(s\).

Source: derived here. -/
theorem map_id_ofIso (s : Splitting K) :
    (s.map (𝟭 C)).ofIso ((Functor.mapHomologicalComplexIdIso C c).app K) = s := by
  apply Splitting.ext
  intro i j
  change (𝟙 _ ≫ s.hom i j ≫ 𝟙 _) = s.hom i j
  rw [Category.id_comp, Category.comp_id]

/-- **Native coefficient isomorphisms preserve both splitting directions.**
Let \(s\) split an arbitrary-shape \(K\), and let zero-preserving
\(F,G:C\to D\) have a given \(e:F\cong G\). The actual hom and inv
of \(e\)'s native complex isomorphism are compatible with the two mapped
splittings, in their respective directions.

Source: derived here. -/
theorem compatible_coefficient_iso (s : Splitting K) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (e : F ≅ G) :
    Compatible (s.map F) (s.map G) ((NatIso.mapHomologicalComplex e c).app K).hom ∧
      Compatible (s.map G) (s.map F) ((NatIso.mapHomologicalComplex e c).app K).inv :=
  ⟨compatible_coefficient s F G e.hom, compatible_coefficient s G F e.inv⟩

end ZeroMorphisms

section Preadditive

variable [Preadditive C] [Preadditive D] {K L : HomologicalComplex C c}

/-- **Standard normalization commutes with additive coefficients.** For a
splitting \(s\) of a shape-\(c\) complex \(K\) in preadditive \(C\),
and additive \(F:C\to D\) into preadditive \(D\),
\(F(s^{\mathrm{norm}})=(F(s))^{\mathrm{norm}}\). Additivity is used for
the subtraction in the existing normalizing projector.

Source: derived here. -/
theorem map_normalize (s : Splitting K) (F : C ⥤ D) [F.Additive] :
    s.normalize.map F = (s.map F).normalize := by
  apply Splitting.ext
  intro i j
  simp only [map_hom, normalize_hom, reflexive_hom, Functor.map_comp,
    Functor.map_sub, Functor.map_id]

/-- **Arbitrary coefficient maps preserve the given normalized splittings.**
Let \(C,D\) be preadditive, \(K\) have arbitrary shape, and \(s\) split
it. For additive \(F,G:C\to D\) and any \(\tau:F\to G\), the native
complex map is compatible with \((F(s))^{\mathrm{norm}},(G(s))^{\mathrm{norm}}\).

Source: derived here. -/
theorem compatible_normalized_coefficient (s : Splitting K) (F G : C ⥤ D)
    [F.Additive] [G.Additive] (τ : F ⟶ G) :
    Compatible (s.map F).normalize (s.map G).normalize
      ((NatTrans.mapHomologicalComplex τ c).app K) :=
  (compatible_coefficient s F G τ).normalize

/-- **The normalized coefficient square uses the original reverse maps.**
For preadditive \(C,D\), arbitrary-shape \(K\), splitting \(s\), additive
\(F,G\), and \(\tau:F\to G\),
\(\tau_j F(s^{\mathrm{norm}}_{ij})=G(s^{\mathrm{norm}}_{ij})\tau_i\).
This is the actual native coefficient square, without invertibility.

Source: derived here. -/
theorem normalized_coefficient_square (s : Splitting K) (F G : C ⥤ D)
    [F.Additive] [G.Additive] (τ : F ⟶ G) (i j : I) :
    (s.map F).normalize.hom i j ≫ τ.app (K.X j) =
      τ.app (K.X i) ≫ (s.map G).normalize.hom i j := by
  have h := compatible_coefficient s.normalize F G τ i j
  simpa only [map_normalize] using h

/-- **Both mixed routes preserve the original normalized components.** Let
\(s,t\) split same-shape \(K,L\) in preadditive \(C\), with a compatible
\(\phi\). For additive \(F,G:C\to D\) and any \(\tau:F\to G\),
both equal source/coefficient routes are compatible with
\((F(s))^{\mathrm{norm}},(G(t))^{\mathrm{norm}}\).

Source: derived here. -/
theorem compatible_normalized_interchange {s : Splitting K} {t : Splitting L}
    {φ : K ⟶ L} (h : Compatible s t φ) (F G : C ⥤ D)
    [F.Additive] [G.Additive] (τ : F ⟶ G) :
    Compatible (s.map F).normalize (t.map G).normalize
        ((F.mapHomologicalComplex c).map φ ≫ (NatTrans.mapHomologicalComplex τ c).app L) ∧
      Compatible (s.map F).normalize (t.map G).normalize
        ((NatTrans.mapHomologicalComplex τ c).app K ≫ (G.mapHomologicalComplex c).map φ) := by
  exact ⟨(h.map F).normalize.comp (compatible_normalized_coefficient t F G τ),
    (compatible_normalized_coefficient s F G τ).comp (h.map G).normalize⟩

end Preadditive

end HomologicalComplex.Splitting
