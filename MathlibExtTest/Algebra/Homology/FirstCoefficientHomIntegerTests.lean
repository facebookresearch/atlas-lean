/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FirstCoefficientCompositionNaturality
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.Algebra.Homology.Single
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# An integral Hom coefficient on the first-functor square

The first coefficient transformation is multiplication by two on
\(\mathbb Z\)-modules. The second functor is
\(\operatorname{Hom}(\mathbb Z/3,-)\), and its value on the identity
of \(\mathbb Z/3\) is a nonzero homomorphism after that transformation.
The same native component is retained by the complex composition square.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace FirstCoefficientHomIntegerTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev S : C := ModuleCat.of ℤ (ZMod 3)
private abbrev F : C ⥤ C := 𝟭 C
private abbrev α : F ⟶ F := (2 : ℕ) • 𝟙 F
private abbrev G : C ⥤ AddCommGrpCat.{0} := preadditiveCoyoneda.obj (Opposite.op S)
private abbrev K : CochainComplex C ℕ := (CochainComplex.single₀ C).obj S
private abbrev z : G.obj S := 𝟙 S
private abbrev m : G.obj S ⟶ G.obj S := G.map ((2 : ℕ) • 𝟙 S)

/-- **Original integral Hom coefficient image.** Let \(C=\operatorname{Module}_{\mathbb Z}\),
\(S=\mathbb Z/3\), \(F=\operatorname{Id}_C\), \(\alpha=2\operatorname{id}_F\), and
\(G=\operatorname{Hom}_{\mathbb Z}(S,-):C\to\operatorname{Ab}\). Let \(K=S[0]\) be the native
single nonnegative cochain complex, \(z=\operatorname{id}_S\in G(S)\), and
\(m=G(2\operatorname{id}_S):G(S)\to G(S)\).

The Hom coefficient map acts by postcomposition on the original identity homomorphism.

\(m(z)=2\operatorname{id}_S\in\operatorname{Hom}_{\mathbb Z}(S,S).\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
private theorem coefficient_image : m z = (2 : ℕ) • (𝟙 S) := by
  change (𝟙 S) ≫ (2 : ℕ) • (𝟙 S) = (2 : ℕ) • (𝟙 S)
  exact Category.id_comp _

/-- **Nonzero transformed integral Hom class.** Let \(C=\operatorname{Module}_{\mathbb Z}\),
\(S=\mathbb Z/3\), \(F=\operatorname{Id}_C\), \(\alpha=2\operatorname{id}_F\), and
\(G=\operatorname{Hom}_{\mathbb Z}(S,-):C\to\operatorname{Ab}\). Let \(K=S[0]\) be the native
single nonnegative cochain complex, \(z=\operatorname{id}_S\in G(S)\), and
\(m=G(2\operatorname{id}_S):G(S)\to G(S)\).

Evaluation at \(1\in\mathbb Z/3\) detects the value \(2\), so the original transformed
homomorphism is nonzero.

\(m(z)\ne0\in\operatorname{Hom}_{\mathbb Z}(S,S).\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
example : m z ≠ 0 := by
  intro hz
  rw [coefficient_image] at hz
  have h := ConcreteCategory.congr_hom hz (1 : ZMod 3)
  change (2 : ℕ) • (1 : ZMod 3) = 0 at h
  norm_num at h

/-- **Changed integral Hom class.** Let \(C=\operatorname{Module}_{\mathbb Z}\), \(S=\mathbb Z/3\),
\(F=\operatorname{Id}_C\), \(\alpha=2\operatorname{id}_F\), and \(G=\operatorname{Hom}_{\mathbb
Z}(S,-):C\to\operatorname{Ab}\). Let \(K=S[0]\) be the native single nonnegative cochain
complex, \(z=\operatorname{id}_S\in G(S)\), and \(m=G(2\operatorname{id}_S):G(S)\to G(S)\).

Evaluation at \(1\in\mathbb Z/3\) distinguishes the transformed homomorphism from the original
identity.

\(m(z)\ne z\in\operatorname{Hom}_{\mathbb Z}(S,S).\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
example : m z ≠ z := by
  intro hz
  rw [coefficient_image] at hz
  have h := ConcreteCategory.congr_hom hz (1 : ZMod 3)
  change (2 : ℕ) • (1 : ZMod 3) = (1 : ZMod 3) at h
  norm_num at h

/-- **Original single-complex Hom composition square.** Let \(C=\operatorname{Module}_{\mathbb Z}\),
\(S=\mathbb Z/3\), \(F=\operatorname{Id}_C\), \(\alpha=2\operatorname{id}_F\), and
\(G=\operatorname{Hom}_{\mathbb Z}(S,-):C\to\operatorname{Ab}\). Let \(K=S[0]\) be the native
single nonnegative cochain complex, \(z=\operatorname{id}_S\in G(S)\), and
\(m=G(2\operatorname{id}_S):G(S)\to G(S)\). Here \(GF=G\circ F\) and \(\alpha G\) is the
postcomposed transformation of \(GF\) to itself.

The additive functors preserve zero morphisms. Let \(F_{\mathrm{Ch}},G_{\mathrm{Ch}}\) be their
native cochain functors, \(c_F(K):G_{\mathrm{Ch}}(F_{\mathrm{Ch}}K)\cong(GF)_{\mathrm{Ch}}K\)
the composition comparison, and \(\alpha_{\mathrm{Ch}}(K)\) the original complex coefficient.

\((\alpha G)_{\mathrm{Ch}}(K)\gg c_F(K)^{-1}=c_F(K)^{-1}\gg
G_{\mathrm{Ch}}(\alpha_{\mathrm{Ch}}(K)).\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
example :
    (NatTrans.mapHomologicalComplex (Functor.whiskerRight α G) (ComplexShape.up ℕ)).app K ≫
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
          (ComplexShape.up ℕ)).app K).inv =
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
        (ComplexShape.up ℕ)).app K).inv ≫
        (G.mapHomologicalComplex (ComplexShape.up ℕ)).map
          ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app K) :=
  Functor.mapHomologicalComplexCompIso_inv_first_coefficient_naturality
    G (ComplexShape.up ℕ) α K

end FirstCoefficientHomIntegerTests
