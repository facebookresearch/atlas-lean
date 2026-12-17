/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# The actual leading image maps to the associated image-filtration quotient

Let \(X\xrightarrow{f}Y\xrightarrow{\alpha}Z\) be exact in an abelian
category and let \(j:Y\to H\) be an actual full-homology map. The native
image inclusion \(\operatorname{im}(j\circ f)\to\operatorname{im}(j)\) has a
cokernel \(G\). Its quotient projection, composed with
\(Y\twoheadrightarrow\operatorname{im}(j)\), kills \(f\).

The native cokernel property of \(Y\twoheadrightarrow\operatorname{im}
(\alpha)\) therefore supplies a unique map
\(\operatorname{im}(\alpha)\to G\). It is epic because its composite with
the original image projection is the actual epic filtration quotient.
This constructs a comparison between the two different ambient images;
it does not identify them or assume an associated-grade isomorphism.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **The associated quotient of two actual image-filtration steps.**
For morphisms \(f:X\to Y\) and \(j:Y\to H\) in abelian \(C\), define
\(G=\operatorname{coker}(\operatorname{im}(j\circ f)\to\operatorname{im}(j))\).
The step map is the native image precomposition morphism; it is monic.
No monicity of \(f\) or assumed quotient comparison is required.

Source: derived here. -/
abbrev imageFiltrationGrade {X Y H : C} (f : X ⟶ Y) (j : Y ⟶ H) : C :=
  cokernel (image.preComp f j)

/-- **The original current-step map to its image-filtration quotient.**
For the same \(C,f,j\), this is
\(\pi\circ e_j:Y\to G\), where \(e_j:Y\twoheadrightarrow\operatorname{im}(j)\)
and \(\pi:\operatorname{im}(j)\twoheadrightarrow G\) are the native epic maps.

Source: derived here. -/
def imageFiltrationGradeProjection {X Y H : C} (f : X ⟶ Y) (j : Y ⟶ H) :
    Y ⟶ imageFiltrationGrade f j :=
  factorThruImage j ≫ cokernel.π (image.preComp f j)

/-- **The original filtration quotient projection is epic.**
For abelian \(C\) and actual \(f:X\to Y,j:Y\to H\), both native factors
of \(Y\to G\) are epic. Thus their displayed composite is epic.

Source: derived here. -/
instance imageFiltrationGradeProjection_epi {X Y H : C} (f : X ⟶ Y) (j : Y ⟶ H) :
    Epi (imageFiltrationGradeProjection f j) := by
  dsimp only [imageFiltrationGradeProjection]
  infer_instance

/-- **The earlier actual step is killed by the grade projection.**
For abelian \(C\) and \(f:X\to Y,j:Y\to H\), the native image
precomposition square gives \(\pi\circ e_j f=0\), as required by the
associated quotient. This concerns the actual maps, not a chosen model.

Source: derived here. -/
theorem imageFiltrationGradeProjection_step_zero {X Y H : C}
    (f : X ⟶ Y) (j : Y ⟶ H) :
    f ≫ imageFiltrationGradeProjection f j = 0 := by
  dsimp only [imageFiltrationGradeProjection]
  rw [← Category.assoc, ← image.factorThruImage_preComp, Category.assoc,
    cokernel.condition, comp_zero]

variable (S : ShortComplex C) (hS : S.Exact) {H : C} (j : S.X₂ ⟶ H)

/-- **The actual leading image maps to the image-filtration grade.**
Let \(C\) be abelian, \(S=(X\xrightarrow{f}Y\xrightarrow{\alpha}Z)\)
exact, and \(j:Y\to H\) the actual full-object map. The native image
projection \(e_\alpha\) is a cokernel of \(f\), so it factors the actual
grade projection uniquely:
\[
\operatorname{im}(\alpha)\xrightarrow{\lambda}
\operatorname{coker}(\operatorname{im}(j\circ f)\to\operatorname{im}(j)).
\]
Exactness and the original \(j\) are the inputs; \(\lambda\) is constructed.

Source: derived here. -/
def leadingImageToFiltrationGrade :
    image S.g ⟶ imageFiltrationGrade S.f j :=
  ((hS.isColimitImage).desc' (imageFiltrationGradeProjection S.f j)
    (imageFiltrationGradeProjection_step_zero S.f j)).val

/-- **The comparison retains the original grade projection.**
For the same \(C,S,h_S,j\), write \(e_\alpha:Y\twoheadrightarrow
\operatorname{im}(\alpha)\). The constructed map satisfies
\(\lambda\circ e_\alpha=\pi\circ e_j\).

Source: derived here. -/
@[reassoc]
theorem leadingImageToFiltrationGrade_projection :
    factorThruImage S.g ≫ leadingImageToFiltrationGrade S hS j =
      imageFiltrationGradeProjection S.f j :=
  ((hS.isColimitImage).desc' (imageFiltrationGradeProjection S.f j)
    (imageFiltrationGradeProjection_step_zero S.f j)).property

/-- **The constructed leading-image comparison is epic.**
For the same \(C,S,h_S,j\), the composite
\(\lambda\circ e_\alpha=\pi\circ e_j\) is the original epic grade
projection. It follows by epic cancellation that \(\lambda\) is epic.
No equality between the ambient leading image and filtration step is asserted.

Source: derived here. -/
instance leadingImageToFiltrationGrade_epi :
    Epi (leadingImageToFiltrationGrade S hS j) := by
  constructor
  intro Z u v huv
  apply (cancel_epi (imageFiltrationGradeProjection S.f j)).1
  simpa only [← Category.assoc, leadingImageToFiltrationGrade_projection] using
    congrArg (fun k => factorThruImage S.g ≫ k) huv

/-- **The comparison is uniquely determined by its actual projection equation.**
For the same \(C,S,h_S,j\), any \(m:\operatorname{im}(\alpha)\to G\)
with \(m e_\alpha=\pi\circ e_j\) equals \(\lambda\). The original image
projection is epic, so no additional quotient choice occurs.

Source: derived here. -/
theorem leadingImageToFiltrationGrade_unique
    (m : image S.g ⟶ imageFiltrationGrade S.f j)
    (hm : factorThruImage S.g ≫ m = imageFiltrationGradeProjection S.f j) :
    m = leadingImageToFiltrationGrade S hS j := by
  apply (cancel_epi (factorThruImage S.g)).1
  exact hm.trans (leadingImageToFiltrationGrade_projection S hS j).symm

/-- **An actual full-map boundary is killed by the leading-image comparison.**
For the same \(C,S,h_S,j\), let \(b:W\to Y\) satisfy \(jb=0\).
Then \(\lambda\circ e_\alpha\circ b=0\). This gives a concrete boundary arrow in
the kernel of the comparison, without assuming a boundary-image outcome.

Source: derived here. -/
@[reassoc]
theorem boundary_comp_leadingImageToFiltrationGrade_zero {W : C}
    (b : W ⟶ S.X₂) (hb : b ≫ j = 0) :
    (b ≫ factorThruImage S.g) ≫ leadingImageToFiltrationGrade S hS j = 0 := by
  rw [Category.assoc, leadingImageToFiltrationGrade_projection]
  dsimp only [imageFiltrationGradeProjection]
  have hbj : b ≫ factorThruImage j = 0 := by
    apply (cancel_mono (image.ι j)).1
    simpa only [Category.assoc, image.fac, zero_comp] using hb
  rw [← Category.assoc, hbj, zero_comp]

/-- **The comparison descends through the cokernel of an actual boundary image.**
For abelian \(C\), exact \(S=(f,\alpha)\), \(j:Y\to H\), and
\(b:W\to Y\) with \(jb=0\), the constructed \(\lambda\) induces
\[
\overline\lambda:\operatorname{coker}(e_\alpha\circ b)\to G.
\]
Its defining relation uses the actual boundary \(b\) and the actual
leading-image projection; no output map or isomorphism is an input.

Source: derived here. -/
def boundaryImageCokernelToFiltrationGrade {W : C}
    (b : W ⟶ S.X₂) (hb : b ≫ j = 0) :
    cokernel (b ≫ factorThruImage S.g) ⟶ imageFiltrationGrade S.f j :=
  cokernel.desc _ (leadingImageToFiltrationGrade S hS j)
    (boundary_comp_leadingImageToFiltrationGrade_zero S hS j b hb)

/-- **The boundary-cokernel descent computes on its native quotient projection.**
For the same \(C,S,h_S,j,b,h_b\),
\(\overline\lambda\circ\pi_{e_\alpha\circ b}=\lambda\).

Source: derived here. -/
@[reassoc]
theorem boundaryImageCokernelToFiltrationGrade_projection {W : C}
    (b : W ⟶ S.X₂) (hb : b ≫ j = 0) :
    cokernel.π (b ≫ factorThruImage S.g) ≫
        boundaryImageCokernelToFiltrationGrade S hS j b hb =
      leadingImageToFiltrationGrade S hS j := by
  dsimp only [boundaryImageCokernelToFiltrationGrade]
  exact cokernel.π_desc _ _ _

/-- **The boundary-cokernel descent is epic.**
For the same \(C,S,h_S,j,b,h_b\), its composite with the native cokernel
projection is the already epic \(\lambda\), hence the descent is epic.
Exactness of \(b,j\), needed later for an isomorphism, is not assumed here.

Source: derived here. -/
instance boundaryImageCokernelToFiltrationGrade_epi {W : C}
    (b : W ⟶ S.X₂) (hb : b ≫ j = 0) :
    Epi (boundaryImageCokernelToFiltrationGrade S hS j b hb) := by
  constructor
  intro Z u v huv
  apply (cancel_epi (leadingImageToFiltrationGrade S hS j)).1
  simpa only [← Category.assoc, boundaryImageCokernelToFiltrationGrade_projection] using
    congrArg (fun k => cokernel.π (b ≫ factorThruImage S.g) ≫ k) huv

/-- **The descended comparison is uniquely determined by the leading-image map.**
For the same \(C,S,h_S,j,b,h_b\), a map from
\(\operatorname{coker}(e_\alpha\circ b)\) to \(G\) that composes with its
native projection to \(\lambda\) is the constructed descent.

Source: derived here. -/
theorem boundaryImageCokernelToFiltrationGrade_unique {W : C}
    (b : W ⟶ S.X₂) (hb : b ≫ j = 0)
    (m : cokernel (b ≫ factorThruImage S.g) ⟶ imageFiltrationGrade S.f j)
    (hm : cokernel.π (b ≫ factorThruImage S.g) ≫ m =
      leadingImageToFiltrationGrade S hS j) :
    m = boundaryImageCokernelToFiltrationGrade S hS j b hb := by
  apply (cancel_epi (cokernel.π (b ≫ factorThruImage S.g))).1
  exact hm.trans (boundaryImageCokernelToFiltrationGrade_projection S hS j b hb).symm

end CategoryTheory
