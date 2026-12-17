/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ResolutionProductTail
public import MathlibExt.Algebra.Homology.ProductTotalPositiveDegree
public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexNaturality
public import Lean.Elab.Tactic.Omega

/-!
# Maps of product-total resolution tails

Let \(D\) be abelian and \(K,L\) integer chain bicomplexes in \(D^{\mathrm{op}}\) whose totals exist. Write
\(T(K)=(K.\mathrm{total})^{\mathrm{unop}}\), and cut resolution tails by stupid truncation in the second
coordinate. A bicomplex map \(f:K\to L\) induces maps of the truncated bicomplexes. Totalization and opposition
then give maps \(T(L)\to T(K)\) and maps between the corresponding tails.

These maps commute with the tail inclusions, cutoff maps and diagonal projections, and form a natural
transformation of the integer tail diagrams. The construction applies to arbitrary bicomplexes with the stated
totals.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace HomologicalComplex₂

variable {D : Type u} [Category.{v} D] [Abelian D]
  {K L M : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)}
  [K.HasTotal (.down ℤ)] [L.HasTotal (.down ℤ)] [M.HasTotal (.down ℤ)]

/--
A bicomplex map \(f:K\to L\) induces the total map \(T(L)\to T(K)\) by totalization and opposition.
-/
def oppositeTotalMap (f : K ⟶ L) : L.oppositeTotalComplex ⟶ K.oppositeTotalComplex :=
  (HomologicalComplex.unopFunctor D (.down ℤ)).map (total.map f (.down ℤ)).op

/--
At each diagonal coordinate \(q+r=n\), the total map commutes with projection to the cell map
\(f_{q,r}^{\mathrm{unop}}\).
-/
@[reassoc]
theorem oppositeTotalMap_projection (f : K ⟶ L) (q r n : ℤ) (h : q + r = n) :
    (oppositeTotalMap f).f n ≫ K.oppositeTotalProjection q r n h =
      L.oppositeTotalProjection q r n h ≫ ((f.f q).f r).unop := by
  change ((total.map f (.down ℤ)).f n).unop ≫
      (K.ιTotal (.down ℤ) q r n h).unop =
    (L.ιTotal (.down ℤ) q r n h).unop ≫ ((f.f q).f r).unop
  simpa only [unop_comp] using congrArg Quiver.Hom.unop
    (HomologicalComplex₂.ιTotal_map (φ := f) (c₁₂ := .down ℤ) q r n h)

@[simp]
theorem oppositeTotalMap_id : oppositeTotalMap (𝟙 K) = 𝟙 K.oppositeTotalComplex := by
  simp only [oppositeTotalMap, total.map_id, op_id, Functor.map_id]

/--
The contravariant total maps satisfy \(T(f\mathbin{\gg}g)=T(g)\mathbin{\gg}T(f)\).
-/
theorem oppositeTotalMap_comp (f : K ⟶ L) (g : L ⟶ M) :
    oppositeTotalMap (f ≫ g) = oppositeTotalMap g ≫ oppositeTotalMap f := by
  simp only [oppositeTotalMap, total.map_comp, op_comp, Functor.map_comp]

/--
A bicomplex map \(f:K\to L\) induces a map between the second-coordinate truncations cut at \(a\).
-/
def resolutionTailHom (f : K ⟶ L) (a : ℤ) : K.resolutionTail a ⟶ L.resolutionTail a :=
  (((HomologicalComplex.resolutionTailEmbedding a).stupidTruncFunctor Dᵒᵖ).
    mapHomologicalComplex (.down ℤ)).map f

/--
The map of the truncations commutes with the projections from the full bicomplexes.
-/
@[reassoc]
theorem resolutionTailHom_projection (f : K ⟶ L) (a : ℤ) :
    K.resolutionTailProjection a ≫ resolutionTailHom f a =
      f ≫ L.resolutionTailProjection a := by
  apply HomologicalComplex.Hom.ext
  funext q
  change (K.X q).πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a) ≫
      HomologicalComplex.stupidTruncMap (f.f q)
        (HomologicalComplex.resolutionTailEmbedding a) =
    f.f q ≫ (L.X q).πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a)
  exact HomologicalComplex.πStupidTrunc_naturality (f.f q) _

@[simp]
theorem resolutionTailHom_id (a : ℤ) : resolutionTailHom (𝟙 K) a = 𝟙 _ := by
  simp only [resolutionTailHom, Functor.map_id]

theorem resolutionTailHom_comp (f : K ⟶ L) (g : L ⟶ M) (a : ℤ) :
    resolutionTailHom (f ≫ g) a = resolutionTailHom f a ≫ resolutionTailHom g a := by
  simp only [resolutionTailHom, Functor.map_comp]

/--
The truncation maps induced by \(f\) commute with every comparable-cutoff map.
-/
@[reassoc]
theorem resolutionTailHom_cutoff (f : K ⟶ L) {a b : ℤ} (hab : a ≤ b) :
    K.resolutionTailMap a b hab ≫ resolutionTailHom f b =
      resolutionTailHom f a ≫ L.resolutionTailMap a b hab := by
  apply (cancel_epi (K.resolutionTailProjection a)).1
  calc
    _ = K.resolutionTailProjection b ≫ resolutionTailHom f b := by
      rw [← Category.assoc, resolutionTailProjection_map]
    _ = f ≫ L.resolutionTailProjection b := resolutionTailHom_projection f b
    _ = f ≫ (L.resolutionTailProjection a ≫ L.resolutionTailMap a b hab) := by
      rw [resolutionTailProjection_map]
    _ = (K.resolutionTailProjection a ≫ resolutionTailHom f a) ≫
        L.resolutionTailMap a b hab := by
      rw [resolutionTailHom_projection, Category.assoc]
    _ = _ := Category.assoc _ _ _

/--
Totalization and opposition of the truncation map give the map from the resolution tail of \(L\) to that of \(K\).
-/
def dualResolutionTailHom (f : K ⟶ L) (a : ℤ) :
    L.dualResolutionTail a ⟶ K.dualResolutionTail a := by
  letI := K.hasTotal_resolutionTail a
  letI := L.hasTotal_resolutionTail a
  exact (HomologicalComplex.unopFunctor D (.down ℤ)).map
    (total.map (resolutionTailHom f a) (.down ℤ)).op

/--
The induced tail map commutes with inclusion into the full total and with the total map \(T(L)\to T(K)\).
-/
@[reassoc]
theorem dualResolutionTailHom_inclusion (f : K ⟶ L) (a : ℤ) :
    dualResolutionTailHom f a ≫ K.dualResolutionTailInclusion a =
      L.dualResolutionTailInclusion a ≫ oppositeTotalMap f := by
  letI := K.hasTotal_resolutionTail a
  letI := L.hasTotal_resolutionTail a
  have ht : total.map (K.resolutionTailProjection a) (.down ℤ) ≫
      total.map (resolutionTailHom f a) (.down ℤ) =
    total.map f (.down ℤ) ≫ total.map (L.resolutionTailProjection a) (.down ℤ) := by
    rw [← total.map_comp, resolutionTailHom_projection, total.map_comp]
  simpa only [dualResolutionTailHom, dualResolutionTailInclusion, oppositeTotalMap,
    op_comp, Functor.map_comp] using congrArg
      (fun t => (HomologicalComplex.unopFunctor D (.down ℤ)).map t.op) ht

/--
The induced maps of product-total tails commute with every comparable-cutoff map.
-/
@[reassoc]
theorem dualResolutionTailHom_cutoff (f : K ⟶ L) {a b : ℤ} (hab : a ≤ b) :
    dualResolutionTailHom f b ≫ K.dualResolutionTailMap a b hab =
      L.dualResolutionTailMap a b hab ≫ dualResolutionTailHom f a := by
  apply (cancel_mono (K.dualResolutionTailInclusion a)).1
  calc
    _ = dualResolutionTailHom f b ≫ K.dualResolutionTailInclusion b := by
      rw [Category.assoc, dualResolutionTailMap_inclusion]
    _ = L.dualResolutionTailInclusion b ≫ oppositeTotalMap f :=
      dualResolutionTailHom_inclusion f b
    _ = (L.dualResolutionTailMap a b hab ≫ L.dualResolutionTailInclusion a) ≫
        oppositeTotalMap f := by rw [dualResolutionTailMap_inclusion]
    _ = L.dualResolutionTailMap a b hab ≫
        (dualResolutionTailHom f a ≫ K.dualResolutionTailInclusion a) := by
      rw [Category.assoc, dualResolutionTailHom_inclusion]
    _ = _ := (Category.assoc _ _ _).symm

@[simp]
theorem dualResolutionTailHom_id (a : ℤ) : dualResolutionTailHom (𝟙 K) a = 𝟙 _ := by
  letI := K.hasTotal_resolutionTail a
  simp only [dualResolutionTailHom, resolutionTailHom_id, total.map_id,
    op_id, Functor.map_id]

theorem dualResolutionTailHom_comp (f : K ⟶ L) (g : L ⟶ M) (a : ℤ) :
    dualResolutionTailHom (f ≫ g) a = dualResolutionTailHom g a ≫ dualResolutionTailHom f a := by
  letI := K.hasTotal_resolutionTail a
  letI := L.hasTotal_resolutionTail a
  letI := M.hasTotal_resolutionTail a
  simp only [dualResolutionTailHom, resolutionTailHom_comp, total.map_comp,
    op_comp, Functor.map_comp]

/--
The tail inclusion is compatible with each diagonal projection of the full total.
-/
@[reassoc]
theorem dualResolutionTailInclusion_projection (a q r n : ℤ) (h : q + r = n) :
    (K.dualResolutionTailInclusion a).f n ≫ K.oppositeTotalProjection q r n h =
      K.dualResolutionTailDegreeProjection a q r n h := by
  letI := K.hasTotal_resolutionTail a
  simpa only [dualResolutionTailInclusion, oppositeTotalMap,
    dualResolutionTailDegreeProjection, oppositeTotalProjection, unop_comp] using
      oppositeTotalMap_projection (K.resolutionTailProjection a) q r n h

/--
The tail map is compatible with each diagonal cell map \(f_{q,r}^{\mathrm{unop}}\) through the tail projections.
-/
@[reassoc]
theorem dualResolutionTailHom_projection (f : K ⟶ L) (a q r n : ℤ) (h : q + r = n) :
    (dualResolutionTailHom f a).f n ≫ K.dualResolutionTailDegreeProjection a q r n h =
      L.dualResolutionTailDegreeProjection a q r n h ≫ ((f.f q).f r).unop := by
  have hi := congrArg (fun t => t.f n) (dualResolutionTailHom_inclusion f a)
  simp only [HomologicalComplex.comp_f] at hi
  rw [← dualResolutionTailInclusion_projection, ← Category.assoc, hi,
    Category.assoc, oppositeTotalMap_projection, ← Category.assoc,
    dualResolutionTailInclusion_projection]

/--
The tail maps induced by \(f:K\to L\) define a natural transformation from the integer tail diagram of \(L\) to
that of \(K\).
-/
def dualResolutionTailFunctorHom (f : K ⟶ L) :
    L.dualResolutionTailFunctor ⟶ K.dualResolutionTailFunctor where
  app i := dualResolutionTailHom f (-i)
  naturality i j t := by
    have hij : -j ≤ -i := by have h := leOfHom t; omega
    simpa only [dualResolutionTailFunctor] using (dualResolutionTailHom_cutoff f hij).symm

@[simp]
theorem dualResolutionTailFunctorHom_app (f : K ⟶ L) (i : ℤ) :
    (dualResolutionTailFunctorHom f).app i = dualResolutionTailHom f (-i) := rfl

@[simp]
theorem dualResolutionTailFunctorHom_id : dualResolutionTailFunctorHom (𝟙 K) = 𝟙 _ := by
  apply NatTrans.ext
  funext i
  change dualResolutionTailHom (𝟙 K) (-i) = 𝟙 _
  exact dualResolutionTailHom_id (-i)

theorem dualResolutionTailFunctorHom_comp (f : K ⟶ L) (g : L ⟶ M) :
    dualResolutionTailFunctorHom (f ≫ g) =
      dualResolutionTailFunctorHom g ≫ dualResolutionTailFunctorHom f := by
  apply NatTrans.ext
  funext i
  change dualResolutionTailHom (f ≫ g) (-i) =
    dualResolutionTailHom g (-i) ≫ dualResolutionTailHom f (-i)
  exact dualResolutionTailHom_comp f g (-i)

end HomologicalComplex₂
