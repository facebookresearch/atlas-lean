/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplittingCoefficientNaturality
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplittingHomologyImage

/-!
# Actual homology-image maps of compatible split complexes

For a complex \(K\) with splitting \(s\) in an abelian category, use the
existing chain projector \(p_s=1-dn-nd\), where \(n\) is its standard
normalized reverse map. Its native categorical image is the existing
zero-differential model \(I_s\). The inclusion \(m_s:I_s\to K\) and
projection \(e_s:K\to I_s\) satisfy \(m_se_s=p_s\) and \(e_sm_s=1\)
in ordinary mathematical composition order.

A complex map compatible with the original splitting maps commutes with this
projector and induces the native image map. An additive coefficient functor
commutes with the projector. These are actual squares involving the native
images and the original complex maps.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD w

namespace HomologicalComplex.Splitting

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {I : Type w} {c : ComplexShape I}

section Preadditive

variable [Preadditive C] {K L : HomologicalComplex C c}

/-- **The original compatible map commutes with the existing chain projector.**
Let \(K,L\) have shape \(c\) in preadditive \(C\), and let \(\phi\)
be compatible with their actual splittings \(s,t\). The standard normalized
projectors satisfy \(\phi\circ p_s=p_t\circ\phi\).

Source: derived here. -/
theorem homologyProjector_naturality {s : Splitting K} {t : Splitting L}
    {φ : K ⟶ L} (h : Compatible s t φ) :
    homologyProjector s ≫ φ = φ ≫ homologyProjector t := by
  have hh : Homotopy.nullHomotopicMap s.normalize.hom ≫ φ =
      φ ≫ Homotopy.nullHomotopicMap t.normalize.hom := by
    rw [Homotopy.nullHomotopicMap_comp, Homotopy.comp_nullHomotopicMap]
    exact congrArg
      (fun (a : ∀ i j, K.X i ⟶ L.X j) => Homotopy.nullHomotopicMap a)
      (funext fun i => funext fun j => h.normalize i j)
  simp only [homologyProjector, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id, hh]

/-- **Additive coefficients commute with the existing chain projector.**
For preadditive \(C,D\), an arbitrary-shape \(K\), a splitting \(s\), and
additive \(F:C\to D\), the native mapped projector equals the projector
of the existing mapped splitting: \(F(p_s)=p_{F(s)}\).

Source: derived here. -/
theorem map_homologyProjector [Preadditive D] (s : Splitting K) (F : C ⥤ D)
    [F.Additive] :
    (F.mapHomologicalComplex c).map (homologyProjector s) =
      homologyProjector (s.map F) := by
  have hn : (fun i j => F.map (s.normalize.hom i j)) = (s.map F).normalize.hom := by
    funext i j
    exact congrArg (fun r : Splitting ((F.mapHomologicalComplex c).obj K) => r.hom i j)
      (map_normalize s F).symm
  change (F.mapHomologicalComplex c).map (𝟙 K - Homotopy.nullHomotopicMap s.normalize.hom) =
    𝟙 _ - Homotopy.nullHomotopicMap (s.map F).normalize.hom
  rw [Functor.map_sub, Functor.map_id, Homotopy.map_nullHomotopicMap, hn]

end Preadditive

section Abelian

variable [Abelian C] {K L M : HomologicalComplex C c}

/-- **The native image map of the original projector square.** In abelian
\(C\), let \(s,t\) split shape-\(c\) complexes \(K,L\), and let
\(\phi:K\to L\) be compatible with them. The actual projector square
induces the native map \(I_s=\operatorname{im}p_s\to I_t=\operatorname{im}p_t\).

Source: derived here. -/
def homologyImageMap {s : Splitting K} {t : Splitting L} {φ : K ⟶ L}
    (h : Compatible s t φ) : homologyImageModel s ⟶ homologyImageModel t :=
  image.map (Arrow.homMk' φ φ (homologyProjector_naturality h).symm)

/-- **The native image map preserves the original image inclusion.** For
same-shape complexes in abelian \(C\) and a compatible \(\phi\), the map
\(I(\phi):I_s\to I_t\) satisfies \(m_t I(\phi)=\phi m_s\).

Source: derived here. -/
@[reassoc]
theorem homologyImageMap_ι {s : Splitting K} {t : Splitting L} {φ : K ⟶ L}
    (h : Compatible s t φ) :
    homologyImageMap h ≫ image.ι (homologyProjector t) =
      image.ι (homologyProjector s) ≫ φ :=
  image.map_homMk'_ι _

/-- **The native image map preserves the original epic projection.** With
abelian \(C\), shape \(c\), original splittings \(s,t\), and compatible
\(\phi\), one has \(I(\phi)e_s=e_t\phi\) on the native image objects.

Source: derived here. -/
@[reassoc]
theorem homologyImageMap_factor {s : Splitting K} {t : Splitting L} {φ : K ⟶ L}
    (h : Compatible s t φ) :
    factorThruImage (homologyProjector s) ≫ homologyImageMap h =
      φ ≫ factorThruImage (homologyProjector t) :=
  image.factor_map _

/-- **Identity on the actual homology image.** For a splitting \(s\) of an
arbitrary-shape complex \(K\) in abelian \(C\), the native image map of
the compatible identity \(1_K\) equals \(1_{I_s}\).

Source: derived here. -/
theorem homologyImageMap_id (s : Splitting K) :
    homologyImageMap (compatible_id s) = 𝟙 (homologyImageModel s) := by
  apply (cancel_mono (image.ι (homologyProjector s))).mp
  rw [homologyImageMap_ι, Category.comp_id, Category.id_comp]

/-- **Composition on the actual homology images.** In abelian \(C\), let
\(\phi:K\to L\), \(\psi:L\to M\) be compatible with \(s,t\) and
\(t,u\). Their native image maps satisfy
\(I(\psi\phi)=I(\psi)I(\phi)\), retaining the same three original images.

Source: derived here. -/
theorem homologyImageMap_comp {s : Splitting K} {t : Splitting L} {u : Splitting M}
    {φ : K ⟶ L} {ψ : L ⟶ M} (hφ : Compatible s t φ) (hψ : Compatible t u ψ) :
    homologyImageMap hφ ≫ homologyImageMap hψ = homologyImageMap (hφ.comp hψ) := by
  apply (cancel_mono (image.ι (homologyProjector u))).mp
  rw [Category.assoc, homologyImageMap_ι, ← Category.assoc, homologyImageMap_ι,
    Category.assoc, homologyImageMap_ι]

/-- **Addition on the actual homology images.** For shape-\(c\) complexes
\(K,L\) in abelian \(C\), two maps compatible with the same \(s,t\)
induce \(I(\phi+\psi)=I(\phi)+I(\psi)\) on their native image objects.

Source: derived here. -/
theorem homologyImageMap_add {s : Splitting K} {t : Splitting L} {φ ψ : K ⟶ L}
    (hφ : Compatible s t φ) (hψ : Compatible s t ψ) :
    homologyImageMap (hφ.add hψ) = homologyImageMap hφ + homologyImageMap hψ := by
  apply (cancel_mono (image.ι (homologyProjector t))).mp
  rw [homologyImageMap_ι, Preadditive.add_comp, homologyImageMap_ι,
    homologyImageMap_ι, Preadditive.comp_add]

/-- **The existing native image is an actual retract of the original complex.**
For a splitting \(s\) of a shape-\(c\) complex \(K\) in abelian \(C\),
the inclusion and projection satisfy \(e_sm_s=1_{I_s}\). This follows from
the existing projector's idempotence and the native epic/monic factorization.

Source: derived here. -/
@[reassoc]
theorem homologyImageModel_ι_factor (s : Splitting K) :
    image.ι (homologyProjector s) ≫ factorThruImage (homologyProjector s) =
      𝟙 (homologyImageModel s) := by
  apply (cancel_epi (factorThruImage (homologyProjector s))).mp
  apply (cancel_mono (image.ι (homologyProjector s))).mp
  calc
    _ = (factorThruImage (homologyProjector s) ≫ image.ι (homologyProjector s)) ≫
        (factorThruImage (homologyProjector s) ≫ image.ι (homologyProjector s)) := by
      simp only [Category.assoc]
    _ = homologyProjector s ≫ homologyProjector s := by rw [image.fac]
    _ = homologyProjector s := homologyProjector_idempotent s
    _ = (factorThruImage (homologyProjector s) ≫ 𝟙 _) ≫
        image.ι (homologyProjector s) := by rw [Category.comp_id, image.fac]

/-- **The original image inclusion is fixed by the chain projector.** For
abelian \(C\), an arbitrary-shape complex \(K\), and a splitting \(s\),
the actual maps satisfy \(p_sm_s=m_s\).

Source: derived here. -/
@[reassoc]
theorem homologyImageModel_ι_projector (s : Splitting K) :
    image.ι (homologyProjector s) ≫ homologyProjector s = image.ι (homologyProjector s) := by
  rw [← image.fac (homologyProjector s), ← Category.assoc,
    homologyImageModel_ι_factor, Category.id_comp]

/-- **The original epic projection is fixed by the chain projector.** For
abelian \(C\), shape \(c\), original \(K,s\), and the native
\(e_s:K\to I_s\), one has \(e_sp_s=e_s\).

Source: derived here. -/
@[reassoc]
theorem homologyImageModel_projector_factor (s : Splitting K) :
    homologyProjector s ≫ factorThruImage (homologyProjector s) =
      factorThruImage (homologyProjector s) := by
  rw [← image.fac (homologyProjector s), Category.assoc,
    homologyImageModel_ι_factor, Category.comp_id]

end Abelian

end HomologicalComplex.Splitting
