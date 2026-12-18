/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.IdentityEdgeTestComplex

/-!
# Actual coefficient families for complex shapes without self-loops

Constant zero-differential tests reconstruct an original coefficient at each degree.
An actual identity edge proves agreement along that edge. Identity-edge and sink maps
recover every component of an arbitrary complex, giving a true equivalence with the
compatible coefficient families. Connectedness is not assumed.

The self-loop exclusion is explicit; a differential at a self-loop is not an identity test.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uI uC vC uD vD

namespace CategoryTheory.NatTrans

variable {ι : Type uI} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

/-- Let independently universe-indexed `C,D` have zero morphisms, `F,G` preserve zero,
and `c` be any shape on `ι`. For an actual `θ : H_F ⟶ H_G` and index `i`, the original
degree coefficient is constructed by
\((a_i)_X=(\theta_{Z_c(X)})^i:F(X)\to G(X)\).
Here `Z_c(X)` has all terms `X` and zero differentials. Its actual functor proves
naturality in `X`; connectedness or self-loop conditions are not needed for this definition.

Source: constructed here from constant tests and the original coefficient. -/
def shapeCoefficient (c : ComplexShape ι)
    (θ : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) (i : ι) : F ⟶ G where
  app X := (θ.app (constantZeroDifferential c X)).f i
  naturality := by
    intro X Y f
    have h := congrArg
      (fun a : (F.mapHomologicalComplex c).obj (constantZeroDifferential c X) ⟶
          (G.mapHomologicalComplex c).obj (constantZeroDifferential c Y) => a.f i)
      (θ.naturality ((constantZeroDifferentialFunctor c).map f))
    change F.map f ≫ (θ.app (constantZeroDifferential c Y)).f i =
      (θ.app (constantZeroDifferential c X)).f i ≫ G.map f at h
    exact h

/-- In independently universe-indexed categories `C,D` with zero morphisms, for functors
`F,G` preserving zero, actual `θ : H_F ⟶ H_G`, and a shape edge `i→j` with `i≠j`,
the reconstructed coefficients agree:
\(a_i=a_j:F\to G\).
The two original maps between the identity-edge test and constant tests identify its
endpoint coefficients, and its identity differential equates them.

Source: derived here from the constructed identity-edge maps and original naturality. -/
theorem shapeCoefficient_eq_of_nonloop_edge (c : ComplexShape ι)
    (θ : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c)
    (i j : ι) (hij : c.Rel i j) (hne : i ≠ j) :
    shapeCoefficient c θ i = shapeCoefficient c θ j := by
  ext X
  let T := identityEdgeTestComplex c i j hij hne X
  let S := constantZeroDifferential c X
  let s := identityEdgeTestStartMap c i j hij hne X
  let t := identityEdgeTestEndMap c i j hij hne X
  have hs : s.f i = 𝟙 X := identityEdgeTestStartMap_f_start c i j hij hne X
  have ht : t.f j = 𝟙 X := identityEdgeTestEndMap_f_end c i j hij hne X
  have hstart := congrArg
    (fun a : (F.mapHomologicalComplex c).obj T ⟶ (G.mapHomologicalComplex c).obj S => a.f i)
    (θ.naturality s)
  change F.map (s.f i) ≫ (θ.app S).f i = (θ.app T).f i ≫ G.map (s.f i) at hstart
  have hfirst : (θ.app S).f i = (θ.app T).f i := by
    simpa only [hs, Functor.map_id, Category.id_comp, Category.comp_id] using hstart
  have hcomm := (θ.app T).comm i j
  change (θ.app T).f i ≫ G.map (T.d i j) = F.map (T.d i j) ≫ (θ.app T).f j at hcomm
  have hd : T.d i j = 𝟙 X := identityEdgeTestComplex_d_edge c i j hij hne X
  have hmiddle : (θ.app T).f i = (θ.app T).f j := by
    simpa only [hd, Functor.map_id, Category.comp_id, Category.id_comp] using hcomm
  have hend := congrArg
    (fun a : (F.mapHomologicalComplex c).obj S ⟶ (G.mapHomologicalComplex c).obj T => a.f j)
    (θ.naturality t)
  change F.map (t.f j) ≫ (θ.app T).f j = (θ.app S).f j ≫ G.map (t.f j) at hend
  have hlast : (θ.app T).f j = (θ.app S).f j := by
    simpa only [ht, Functor.map_id, Category.id_comp, Category.comp_id] using hend
  exact hfirst.trans (hmiddle.trans hlast)

/-- Let independently universe-indexed `C,D` have zero morphisms, `F,G` preserve zero,
and let `c` have no self-loop: `∀i, ¬ c.Rel i i`. For actual `θ : H_F ⟶ H_G`, any complex
`K` and degree `i`, the reconstructed family retains the entire original component:
\((\theta_K)^i=(a_i)_{K^i}:F(K^i)\to G(K^i)\).
An outgoing edge supplies an identity-edge map to `K`; a sink supplies its constant map.
No connectedness, nonempty-index or desired component equality is an input.

Source: derived here from the actual identity-edge and sink tests. -/
theorem shapeCoefficient_component (c : ComplexShape ι) (hloop : ∀ i, ¬ c.Rel i i)
    (θ : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c)
    (K : HomologicalComplex C c) (i : ι) :
    (θ.app K).f i = (shapeCoefficient c θ i).app (K.X i) := by
  classical
  by_cases hout : ∃ j, c.Rel i j
  · obtain ⟨j, hij⟩ := hout
    have hne : i ≠ j := by
      intro h
      subst j
      exact (hloop i) hij
    let T := identityEdgeTestComplex c i j hij hne (K.X i)
    let S := constantZeroDifferential c (K.X i)
    let e := identityEdgeTestToComplex c K i j hij hne
    let s := identityEdgeTestStartMap c i j hij hne (K.X i)
    have he : e.f i = 𝟙 (K.X i) := identityEdgeTestToComplex_f_start c K i j hij hne
    have hs : s.f i = 𝟙 (K.X i) := identityEdgeTestStartMap_f_start c i j hij hne (K.X i)
    have hnat := congrArg
      (fun a : (F.mapHomologicalComplex c).obj T ⟶ (G.mapHomologicalComplex c).obj K => a.f i)
      (θ.naturality e)
    change F.map (e.f i) ≫ (θ.app K).f i = (θ.app T).f i ≫ G.map (e.f i) at hnat
    have hfirst : (θ.app K).f i = (θ.app T).f i := by
      simpa only [he, Functor.map_id, Category.id_comp, Category.comp_id] using hnat
    have hstart := congrArg
      (fun a : (F.mapHomologicalComplex c).obj T ⟶ (G.mapHomologicalComplex c).obj S => a.f i)
      (θ.naturality s)
    change F.map (s.f i) ≫ (θ.app S).f i = (θ.app T).f i ≫ G.map (s.f i) at hstart
    have hsecond : (θ.app S).f i = (θ.app T).f i := by
      simpa only [hs, Functor.map_id, Category.id_comp, Category.comp_id] using hstart
    exact hfirst.trans hsecond.symm
  · have hnone : ∀ j, ¬ c.Rel i j := by
      intro j hij
      exact hout ⟨j, hij⟩
    let S := constantZeroDifferential c (K.X i)
    let e := noOutgoingTestToComplex c K i hnone
    have he : e.f i = 𝟙 (K.X i) := noOutgoingTestToComplex_f_self c K i hnone
    have hnat := congrArg
      (fun a : (F.mapHomologicalComplex c).obj S ⟶ (G.mapHomologicalComplex c).obj K => a.f i)
      (θ.naturality e)
    change F.map (e.f i) ≫ (θ.app K).f i = (θ.app S).f i ≫ G.map (e.f i) at hnat
    simpa only [he, Functor.map_id, Category.id_comp, Category.comp_id] using hnat

/-- In categories `C,D` with zero morphisms, for zero-preserving `F,G`, arbitrary shape
`c` and an actual family `a` agreeing along shape edges, reconstruction from its
constructed transformation gives each original coefficient:
\(\mathrm{shapeCoefficient}(A_a,i)=a_i:F\to G\).
This left-inverse formula needs no self-loop or connectedness assumption.

Source: derived here from the original constant-test component formula. -/
theorem shapeCoefficient_mapHomologicalComplexFamily (c : ComplexShape ι)
    (a : ι → (F ⟶ G)) (ha : ∀ i j, c.Rel i j → a i = a j) (i : ι) :
    shapeCoefficient c (mapHomologicalComplexFamily c a ha) i = a i := by
  ext X
  rfl

/-- Let independently universe-indexed `C,D` have zero morphisms, `F,G` preserve zero,
and let `c` have no self-loop. The actual compatible coefficient families are exactly
the natural transformations of the cochain readers:
\(\{(a_i)\mid c.\mathrm{Rel}(i,j)\Rightarrow a_i=a_j\}\cong
\mathrm{Nat}(H_F,H_G)\).
The forward map is the original degreewise family map. Its inverse uses the constructed
constant-test coefficients, with both inverse laws proved. Connectedness and index
nonemptiness are not assumed.

Source: constructed here from actual edge agreement and full component recovery. -/
def mapHomologicalComplexFamilyEquiv (c : ComplexShape ι) (hloop : ∀ i, ¬ c.Rel i i) :
    {a : ι → (F ⟶ G) // ∀ i j, c.Rel i j → a i = a j} ≃
      (F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) where
  toFun a := mapHomologicalComplexFamily c a.val a.property
  invFun θ := ⟨fun i => shapeCoefficient c θ i, by
    intro i j hij
    apply shapeCoefficient_eq_of_nonloop_edge c θ i j hij
    intro h
    subst j
    exact (hloop i) hij⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    exact shapeCoefficient_mapHomologicalComplexFamily c a.val a.property i
  right_inv θ := by
    ext K i
    exact (shapeCoefficient_component c hloop θ K i).symm

end CategoryTheory.NatTrans
