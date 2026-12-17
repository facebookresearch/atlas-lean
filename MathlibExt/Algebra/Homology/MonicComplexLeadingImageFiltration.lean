/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeadingImageFiltrationBoundaryNaturality
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# The actual leading-image filtration quotient of a monic complex diagram

Let \(K_1\xrightarrow{f}K_2\xrightarrow{g}K_3\) be actual monic maps
of cochain complexes in an abelian category. The two native short exact
cokernel sequences supply actual long exact homology pairs. In degree \(n\),
write
\(\alpha=H^n(\pi_f)\), \(b=\delta_g^{n-1,n}\), and \(j=H^n(g)\).
The categorical comparison gives
\[
\operatorname{coker}(e_\alpha\circ b)\cong
\operatorname{coker}\bigl(\operatorname{im}(H^n(g)\circ H^n(f))
   \to\operatorname{im}(H^n(g))\bigr).
\]

This is a specialization to the actual complexes and the actual connecting
arrow, not an assumed associated-grade comparison. A natural transformation
between actual monic complex diagrams maps both native short exact sequences.
Their long exact naturality gives the original leading-image and boundary
cokernel squares. No invertibility or strictness of that transformation is used.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uI vI

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

private def monicComplexCokernelShortExact {K L : CochainComplex C ℤ}
    (f : K ⟶ L) [Mono f] : (ShortComplex.cokernelSequence f).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact f)
    (by change Mono f; infer_instance) (by infer_instance)

private def monicComplexHomologyPair {K L : CochainComplex C ℤ}
    (f : K ⟶ L) (n : ℤ) : ShortComplex C :=
  (ShortComplex.cokernelSequence f).map (homologyFunctor C (.up ℤ) n)

private lemma monicComplexHomologyPair_exact {K L : CochainComplex C ℤ}
    (f : K ⟶ L) [Mono f] (n : ℤ) : (monicComplexHomologyPair f n).Exact :=
  (monicComplexCokernelShortExact f).homology_exact₂ n

/-- **The actual full-object boundary is the native connecting homomorphism.**
For abelian \(C\), a monic \(g:K_2\to K_3\) of cochain complexes and
\(n\in\mathbb Z\), this is
\(\delta_g:H^{n-1}(\operatorname{coker}g)\to H^n(K_2)\) from the
native short exact cokernel sequence of \(g\).

Source: derived here. -/
def monicComplexFullBoundary {K L : CochainComplex C ℤ}
    (g : K ⟶ L) [Mono g] (n : ℤ) :
    (cokernel g).homology (n - 1) ⟶ K.homology n :=
  (monicComplexCokernelShortExact g).δ (n - 1) n (by
    change n - 1 + 1 = n
    omega)

private lemma monicComplexFullBoundary_zero {K L : CochainComplex C ℤ}
    (g : K ⟶ L) [Mono g] (n : ℤ) :
    monicComplexFullBoundary g n ≫ homologyMap g n = 0 :=
  (monicComplexCokernelShortExact g).δ_comp (n - 1) n (by
    change n - 1 + 1 = n
    omega)

private lemma monicComplexFullBoundary_exact {K L : CochainComplex C ℤ}
    (g : K ⟶ L) [Mono g] (n : ℤ) :
    (ShortComplex.mk (monicComplexFullBoundary g n) (homologyMap g n)
      (monicComplexFullBoundary_zero g n)).Exact :=
  (monicComplexCokernelShortExact g).homology_exact₁ (n - 1) n (by
    change n - 1 + 1 = n
    omega)

variable {K₁ K₂ K₃ : CochainComplex C ℤ}
  (f : K₁ ⟶ K₂) (g : K₂ ⟶ K₃) [Mono f] [Mono g] (n : ℤ)

/-- **The original one-band homology image maps to the actual filtration grade.**
For the same abelian \(C\), monic \(f,g\), and \(n\in\mathbb Z\), let
\(\alpha=H^n(\pi_f)\). The actual long exact pair
\((H^n(f),\alpha)\) gives the constructed epic map
\[
\operatorname{im}(\alpha)\to
\mathcal G(H^n(f),H^n(g)).
\]
The target is the quotient of the two actual images in \(H^n(K_3)\).

Source: derived here. -/
def monicComplexLeadingImageToFiltrationGrade :
    image (homologyMap (cokernel.π f) n) ⟶
      imageFiltrationGrade (homologyMap f n) (homologyMap g n) :=
  leadingImageToFiltrationGrade (monicComplexHomologyPair f n)
    (monicComplexHomologyPair_exact f n) (homologyMap g n)

/-- **The monic-complex comparison retains the original full homology projection.**
For the same \(C,f,g,n\), its composite with \(e_\alpha\) is
the native projection from \(H^n(K_2)\) to its image-filtration grade.

Source: derived here. -/
@[reassoc]
theorem monicComplexLeadingImageToFiltrationGrade_projection :
    factorThruImage (homologyMap (cokernel.π f) n) ≫
        monicComplexLeadingImageToFiltrationGrade f g n =
      imageFiltrationGradeProjection (homologyMap f n) (homologyMap g n) :=
  leadingImageToFiltrationGrade_projection (monicComplexHomologyPair f n)
    (monicComplexHomologyPair_exact f n) (homologyMap g n)

/-- **The actual boundary quotient of one-band homology is the actual image grade.**
For abelian \(C\), the same monic \(f,g\), and degree \(n\), let
\(\alpha=H^n(\pi_f)\) and \(b=\delta_g^{n-1,n}\). The two native
long exact pairs give
\[
\operatorname{coker}(e_\alpha\circ b)\cong \mathcal G(H^n(f),H^n(g)).
\]
Every arrow is the original homology or connecting arrow of \(f,g\).

Source: derived here. -/
def monicComplexLeadingBoundaryFiltrationGradeIso :
    cokernel (monicComplexFullBoundary g n ≫
      factorThruImage (homologyMap (cokernel.π f) n)) ≅
        imageFiltrationGrade (homologyMap f n) (homologyMap g n) :=
  leadingBoundaryFiltrationGradeIso (monicComplexHomologyPair f n)
    (monicComplexHomologyPair_exact f n) (monicComplexFullBoundary g n)
    (homologyMap g n) (monicComplexFullBoundary_zero g n)
    (monicComplexFullBoundary_exact g n)

/-- **The monic-complex grade isomorphism computes on the actual boundary projection.**
For the same \(C,f,g,n\), its composite with the native cokernel
projection is the preceding original leading-image comparison.

Source: derived here. -/
@[reassoc]
theorem monicComplexLeadingBoundaryFiltrationGradeIso_projection :
    cokernel.π (monicComplexFullBoundary g n ≫
        factorThruImage (homologyMap (cokernel.π f) n)) ≫
        (monicComplexLeadingBoundaryFiltrationGradeIso f g n).hom =
      monicComplexLeadingImageToFiltrationGrade f g n :=
  leadingBoundaryFiltrationGradeIso_projection (monicComplexHomologyPair f n)
    (monicComplexHomologyPair_exact f n) (monicComplexFullBoundary g n)
    (homologyMap g n) (monicComplexFullBoundary_zero g n)
    (monicComplexFullBoundary_exact g n)

section DiagramNaturality

variable {I : Type uI} [Category.{vI} I]
  (F G : I ⥤ CochainComplex C ℤ)
  [hF : ∀ {i j : I} (u : i ⟶ j), Mono (F.map u)]
  [hG : ∀ {i j : I} (u : i ⟶ j), Mono (G.map u)]
  (η : F ⟶ G)

private def complexCokernelSequenceMap
    {K L K' L' : CochainComplex C ℤ} (a : K ⟶ L) (a' : K' ⟶ L')
    (x : K ⟶ K') (y : L ⟶ L') (h : a ≫ y = x ≫ a') :
    ShortComplex.cokernelSequence a ⟶ ShortComplex.cokernelSequence a' where
  τ₁ := x
  τ₂ := y
  τ₃ := cokernel.map a a' x y h
  comm₁₂ := h.symm
  comm₂₃ := (cokernel.π_map a a' x y h).symm

private def monicDiagramHomologyPairMap {i j : I} (u : i ⟶ j) (n : ℤ) :
    monicComplexHomologyPair (F.map u) n ⟶ monicComplexHomologyPair (G.map u) n :=
  (homologyFunctor C (.up ℤ) n).mapShortComplex.map
    (complexCokernelSequenceMap (F.map u) (G.map u)
      (η.app i) (η.app j) (η.naturality u))

private lemma monicDiagramFullSquare {i j k : I}
    (u : i ⟶ j) (v : j ⟶ k) (n : ℤ) :
    (monicDiagramHomologyPairMap F G η u n).τ₂ ≫ homologyMap (G.map v) n =
      homologyMap (F.map v) n ≫ homologyMap (η.app k) n := by
  change homologyMap (η.app j) n ≫ homologyMap (G.map v) n =
    homologyMap (F.map v) n ≫ homologyMap (η.app k) n
  rw [← homologyMap_comp, ← homologyMap_comp]
  exact congrArg (fun m => homologyMap m n) (η.naturality v).symm

/-- **An actual natural transformation of monic complex diagrams maps the image grades.**
For abelian \(C\), actual monic complex diagrams \(F,G:I\to\operatorname{Cochain}(C)\),
arbitrary \(\eta:F\Rightarrow G\), composable \(u:i\to j,v:j\to k\), and
degree \(n\), the original component maps induce the associated-grade map.
Monicity is imposed on the diagram arrows, not on \(\eta\).

Source: derived here. -/
def monicDiagramImageFiltrationGradeMap {i j k : I}
    (u : i ⟶ j) (v : j ⟶ k) (n : ℤ) :
    imageFiltrationGrade (homologyMap (F.map u) n) (homologyMap (F.map v) n) ⟶
      imageFiltrationGrade (homologyMap (G.map u) n) (homologyMap (G.map v) n) :=
  imageFiltrationGradeTransport (monicDiagramHomologyPairMap F G η u n)
    (homologyMap (F.map v) n) (homologyMap (G.map v) n)
    (homologyMap (η.app k) n) (monicDiagramFullSquare F G η u v n)

/-- **The monic-diagram grade map retains the original current homology component.**
For the same \(C,I,F,G,\eta,u,v,n\), its native grade projections
commute with \(H^n(\eta_j)\). No strictness of \(\eta\) is required.

Source: derived here. -/
@[reassoc]
theorem monicDiagramImageFiltrationGradeMap_projection {i j k : I}
    (u : i ⟶ j) (v : j ⟶ k) (n : ℤ) :
    imageFiltrationGradeProjection (homologyMap (F.map u) n) (homologyMap (F.map v) n) ≫
        monicDiagramImageFiltrationGradeMap F G η u v n =
      homologyMap (η.app j) n ≫
        imageFiltrationGradeProjection (homologyMap (G.map u) n) (homologyMap (G.map v) n) :=
  imageFiltrationGradeProjection_transport (monicDiagramHomologyPairMap F G η u n)
    (homologyMap (F.map v) n) (homologyMap (G.map v) n)
    (homologyMap (η.app k) n) (monicDiagramFullSquare F G η u v n)

/-- **The actual one-band image comparison is natural in monic complex diagrams.**
For the same \(C,I,F,G,\eta,u,v,n\), the leading-image map induced by the
original quotient-component square commutes with the associated-grade map.
Both exact pairs are earned from the native short exact cokernel sequences.

Source: derived here. -/
theorem monicDiagramLeadingImageToFiltrationGrade_naturality {i j k : I}
    (u : i ⟶ j) (v : j ⟶ k) (n : ℤ) :
    monicComplexLeadingImageToFiltrationGrade (F.map u) (F.map v) n ≫
        monicDiagramImageFiltrationGradeMap F G η u v n =
      leadingImageTransport (monicDiagramHomologyPairMap F G η u n) ≫
        monicComplexLeadingImageToFiltrationGrade (G.map u) (G.map v) n :=
  leadingImageToFiltrationGrade_naturality (monicDiagramHomologyPairMap F G η u n)
    (homologyMap (F.map v) n) (homologyMap (G.map v) n)
    (homologyMap (η.app k) n) (monicDiagramFullSquare F G η u v n)
    (monicComplexHomologyPair_exact (F.map u) n)
    (monicComplexHomologyPair_exact (G.map u) n)

private def monicDiagramBoundarySourceMap {j k : I} (v : j ⟶ k) (n : ℤ) :
    (cokernel (F.map v)).homology (n - 1) ⟶ (cokernel (G.map v)).homology (n - 1) :=
  homologyMap (cokernel.map (F.map v) (G.map v)
    (η.app j) (η.app k) (η.naturality v)) (n - 1)

private lemma monicDiagramBoundarySquare {i j k : I}
    (u : i ⟶ j) (v : j ⟶ k) (n : ℤ) :
    monicComplexFullBoundary (F.map v) n ≫
        (monicDiagramHomologyPairMap F G η u n).τ₂ =
      monicDiagramBoundarySourceMap F G η v n ≫ monicComplexFullBoundary (G.map v) n :=
  HomologicalComplex.HomologySequence.δ_naturality
    (complexCokernelSequenceMap (F.map v) (G.map v)
      (η.app j) (η.app k) (η.naturality v))
    (monicComplexCokernelShortExact (F.map v))
    (monicComplexCokernelShortExact (G.map v)) (n - 1) n (by
      change n - 1 + 1 = n
      omega)

/-- **Actual monic-diagram naturality maps the leading-boundary cokernels.**
For the same \(C,I,F,G,\eta,u,v,n\), the native connecting-square
naturality supplies the boundary-source map. Together with the actual
leading-image square it gives the native map of boundary cokernels.

Source: derived here. -/
def monicDiagramLeadingBoundaryCokernelMap {i j k : I}
    (u : i ⟶ j) (v : j ⟶ k) (n : ℤ) :
    cokernel (monicComplexFullBoundary (F.map v) n ≫
        factorThruImage (homologyMap (cokernel.π (F.map u)) n)) ⟶
      cokernel (monicComplexFullBoundary (G.map v) n ≫
        factorThruImage (homologyMap (cokernel.π (G.map u)) n)) :=
  leadingBoundaryCokernelTransport (monicDiagramHomologyPairMap F G η u n)
    (monicComplexFullBoundary (F.map v) n) (monicComplexFullBoundary (G.map v) n)
    (monicDiagramBoundarySourceMap F G η v n) (monicDiagramBoundarySquare F G η u v n)

/-- **The actual associated-grade isomorphism is natural in monic complex diagrams.**
For the same \(C,I,F,G,\eta,u,v,n\), the native maps on the leading-boundary
cokernels and associated image-filtration grades commute with the constructed
isomorphism. The original natural transformation may be noninvertible.

Source: derived here. -/
theorem monicDiagramLeadingBoundaryFiltrationGradeIso_naturality {i j k : I}
    (u : i ⟶ j) (v : j ⟶ k) (n : ℤ) :
    (monicComplexLeadingBoundaryFiltrationGradeIso (F.map u) (F.map v) n).hom ≫
        monicDiagramImageFiltrationGradeMap F G η u v n =
      monicDiagramLeadingBoundaryCokernelMap F G η u v n ≫
        (monicComplexLeadingBoundaryFiltrationGradeIso (G.map u) (G.map v) n).hom :=
  leadingBoundaryFiltrationGradeIso_hom_naturality (monicDiagramHomologyPairMap F G η u n)
    (monicComplexFullBoundary (F.map v) n) (monicComplexFullBoundary (G.map v) n)
    (monicDiagramBoundarySourceMap F G η v n) (monicDiagramBoundarySquare F G η u v n)
    (monicComplexHomologyPair_exact (F.map u) n)
    (monicComplexHomologyPair_exact (G.map u) n)
    (homologyMap (F.map v) n) (homologyMap (G.map v) n)
    (homologyMap (η.app k) n) (monicDiagramFullSquare F G η u v n)
    (monicComplexFullBoundary_zero (F.map v) n) (monicComplexFullBoundary_zero (G.map v) n)
    (monicComplexFullBoundary_exact (F.map v) n) (monicComplexFullBoundary_exact (G.map v) n)

end DiagramNaturality

end CategoryTheory
