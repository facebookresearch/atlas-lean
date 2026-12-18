/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import Mathlib.Algebra.Homology.Additive

/-!
# Compatible coefficients in the degrees of an arbitrary complex shape

A family of original natural transformations that agrees along every shape edge gives
an actual transformation of the cochain readers. The native forward coefficient is
exactly the special case of one transformation in every degree. Constant zero-differential
tests prove the precise condition for a family transformation to have that native form.

No zero object, product, connectedness or general-shape reconstruction hypothesis is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uI uC vC uD vD

namespace HomologicalComplex

variable {ι : Type uI} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]

/-- Let `C` be a category with zero morphisms, `ι` any index type, `c : ComplexShape ι`,
and `X : C`. The actual complex has every term equal to `X` and every differential zero:
\(K^i=X,\quad d^{ij}=0\). Its shape and differential-square equations hold directly.
A zero object or products are not needed.

Source: constructed here from the native `HomologicalComplex` record. -/
def constantZeroDifferential (c : ComplexShape ι) (X : C) : HomologicalComplex C c where
  X := fun _ => X
  d := fun _ _ => 0
  shape := by intro i j h; rfl
  d_comp_d' := by intro i j k; simp

/-- In a category `C` with zero morphisms and for an arbitrary shape `c` on `ι`, the
all-terms-`X`, zero-differential construction is a genuine functor
\(Z_c:C\to\mathrm{HomologicalComplex}(C,c)\). Every component of its map on `f` is
the original `f`; its cochain equations use zero differentials.

Source: constructed here from the native complex morphism and functor fields. -/
def constantZeroDifferentialFunctor (c : ComplexShape ι) : C ⥤ HomologicalComplex C c where
  obj X := constantZeroDifferential c X
  map f :=
    { f := fun _ => f
      comm' := by intro i j h; simp [constantZeroDifferential] }
  map_id := by intro X; ext i; rfl
  map_comp := by intro X Y Z f g; ext i; rfl

end HomologicalComplex

namespace CategoryTheory.NatTrans

variable {ι : Type uI} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {F G H : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [H.PreservesZeroMorphisms]

/-- Let independently universe-indexed `C,D` have zero morphisms, `F,G : C ⥤ D` preserve
zero, and `c` be any complex shape on an index type `ι`. Given actual coefficients
`a i : F ⟶ G` with `a i = a j` whenever `c.Rel i j`, the constructed transformation has
\((A_K)^i=(a_i)_{K^i}:F(K^i)\to G(K^i)\). Its differential equations are original
naturality along each differential together with the supplied edge agreement.

Source: constructed here from the native complex morphism and naturality fields. -/
def mapHomologicalComplexFamily (c : ComplexShape ι) (a : ι → (F ⟶ G))
    (ha : ∀ i j, c.Rel i j → a i = a j) :
    F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c where
  app K :=
    { f := fun i => (a i).app (K.X i)
      comm' := by
        intro i j hij
        change (a i).app (K.X i) ≫ G.map (K.d i j) =
          F.map (K.d i j) ≫ (a j).app (K.X j)
        rw [← ha i j hij]
        exact ((a i).naturality (K.d i j)).symm }
  naturality := by
    intro K L f
    ext i
    exact (a i).naturality (f.f i)

/-- For categories `C,D` with zero morphisms, functors `F,G` preserving zero, an arbitrary
shape `c`, and one actual natural transformation `α : F ⟶ G`, the constant degreewise
family gives exactly the existing native forward coefficient:
\(A_{(\alpha)_i}=\mathrm{mapHomologicalComplex}(\alpha,c)\).

Source: derived here from the native and constructed component definitions. -/
theorem mapHomologicalComplexFamily_constant (c : ComplexShape ι) (α : F ⟶ G) :
    mapHomologicalComplexFamily c (fun _ => α) (by intro i j h; rfl) =
      α.mapHomologicalComplex c := by
  ext K i
  rfl

/-- For independently universe-indexed categories `C,D` with zero morphisms, functors
`F,G,H` preserving zero, and any shape `c`, let `a i : F ⟶ G`, `b i : G ⟶ H` be actual
families agreeing along every shape edge. Their constructed transformations compose
\(A_a\,;\,A_b=A_{(a_i;b_i)_i}:H_F\to H_H\),
where the semicolon means first the left map, then the right map.

Source: derived here from actual component composition and native complex maps. -/
theorem mapHomologicalComplexFamily_comp (c : ComplexShape ι)
    (a : ι → (F ⟶ G)) (ha : ∀ i j, c.Rel i j → a i = a j)
    (b : ι → (G ⟶ H)) (hb : ∀ i j, c.Rel i j → b i = b j) :
    mapHomologicalComplexFamily c a ha ≫ mapHomologicalComplexFamily c b hb =
      mapHomologicalComplexFamily c (fun i => a i ≫ b i) (by
        intro i j hij
        rw [ha i j hij, hb i j hij]) := by
  ext K i
  rfl

/-- Let independently universe-indexed `C,D` have zero morphisms, `F,G` preserve zero,
`c` be any shape on `ι`, and `a i : F ⟶ G` agree along edges. If the actual constructed
transformation equals the native forward coefficient of `α : F ⟶ G`, then every
original coefficient is that same `α`:
\(A_a=H(\alpha)\Longrightarrow\forall i,\;a_i=\alpha\).
The all-terms-`X`, zero-differential tests retain the original object at every index.

Source: derived here by evaluating actual coefficient components on constant tests. -/
theorem mapHomologicalComplexFamily_eq_of_native (c : ComplexShape ι)
    (a : ι → (F ⟶ G)) (ha : ∀ i j, c.Rel i j → a i = a j) (α : F ⟶ G)
    (h : mapHomologicalComplexFamily c a ha = α.mapHomologicalComplex c) (i : ι) :
    a i = α := by
  ext X
  let K := HomologicalComplex.constantZeroDifferential c X
  exact congrArg
    (fun η : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c => (η.app K).f i) h

/-- In independently universe-indexed categories `C,D` with zero morphisms, for functors
`F,G` preserving zero, an arbitrary shape `c` and an edge-compatible actual coefficient
family `a`, the condition for native single-coefficient form is exact:
\((\exists\alpha,\;A_a=H(\alpha))\Longleftrightarrow
(\exists\alpha,\;\forall i,\;a_i=\alpha)\).
No connectedness, nonempty-index or reconstruction assumption is supplied.

Source: derived here from constant tests and the native forward component formula. -/
theorem mapHomologicalComplexFamily_native_iff (c : ComplexShape ι)
    (a : ι → (F ⟶ G)) (ha : ∀ i j, c.Rel i j → a i = a j) :
    (∃ α : F ⟶ G, mapHomologicalComplexFamily c a ha = α.mapHomologicalComplex c) ↔
      ∃ α : F ⟶ G, ∀ i, a i = α := by
  constructor
  · rintro ⟨α, h⟩
    exact ⟨α, fun i => mapHomologicalComplexFamily_eq_of_native c a ha α h i⟩
  · rintro ⟨α, h⟩
    refine ⟨α, ?_⟩
    ext K i
    change (a i).app (K.X i) = α.app (K.X i)
    rw [h i]

end CategoryTheory.NatTrans
