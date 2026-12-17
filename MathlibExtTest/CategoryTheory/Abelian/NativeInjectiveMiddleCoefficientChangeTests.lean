/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.CategoryTheory.Abelian.NativeInjectiveMiddleModSixTests
public import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveEmbeddingCoefficients

/-!
# Nonzero original injective-cokernel coefficients survive an actual embedding change

Retain the actual Mod-six representable, native injective middle $I$, original
embedding $i:\mathbb Z\to I$, and nonzero connecting class $b$. Its original
mapped cokernel class is $c=[x]\in\operatorname{coker}H_T(q_i)$.
The earned chart sends $c$ to the same $b$.

Use a second genuine native injective $J=\operatorname{Injective.under}(I)$
and the original mono $j=i;\iota_I$. The earned embedding change carries
$c$ to a class with exactly the same connecting image. Scalar two and scalar
three remain nonzero on both classes, while scalar six kills them. The actual
coefficient transformations $a\,\mathrm{id}_{H_T}$ commute with this same
embedding-change map by the published original coefficient square.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExtTest.NativeInjectiveMiddleModSix

namespace MathlibExtTest.NativeInjectiveMiddleCoefficientChange

variable [HasInjectiveResolutions C] [HasDerivedCategory C]
  [HasDerivedCategory AddCommGrpCat.{0}]

/-- **The actual original mapped injective cokernel.**
$Q_i=\operatorname{coker}H_T(q_i)$ uses the native original projection $q_i$.

Source: derived here. -/
abbrev Qi : AddCommGrpCat.{0} := cokernel (H.map q)

/-- **The original nonzero coefficient class before the earned chart.**
$c=\pi_{H_T(q_i)}(x)$ retains the actual Mod-six map constructed in the injective middle.

Source: derived here. -/
def originalClass : Qi := cokernel.π (H.map q) x

/-- **The earned original injective chart carries the actual quotient class to $b$.**
$\kappa_i(c)=b$ is the original connecting projection characteristic.

Source: derived here. -/
lemma originalClass_chart : (H.nativeInjectiveEmbeddingIso i).hom originalClass = boundary := by
  have h := congrArg (fun f : H.obj Y ⟶ (H.rightDerived 1).obj Z => f x)
    (H.nativeInjectiveCokernelComparison_projection S hS)
  exact h

/-- **The original coefficient class is nonzero.** $c\ne0$ because its actual
connecting image $b$ is nonzero.

Source: derived here. -/
lemma originalClass_ne_zero : originalClass ≠ 0 := by
  intro h
  have hh := originalClass_chart
  rw [h, map_zero] at hh
  exact boundary_ne_zero hh.symm

/-- **Scalar two remains nonzero in the original mapped injective cokernel.**
$2c\ne0$ because $\kappa_i(2c)=2b\ne0$.

Source: derived here. -/
lemma two_originalClass_ne_zero : (2 : ℤ) • originalClass ≠ 0 := by
  intro h
  have hh := congrArg (fun z : Qi => (H.nativeInjectiveEmbeddingIso i).hom z) h
  rw [map_zsmul, originalClass_chart, map_zero] at hh
  exact two_boundary_ne_zero hh

/-- **Scalar three remains nonzero in the original mapped injective cokernel.**
$3c\ne0$ because $\kappa_i(3c)=3b\ne0$.

Source: derived here. -/
lemma three_originalClass_ne_zero : (3 : ℤ) • originalClass ≠ 0 := by
  intro h
  have hh := congrArg (fun z : Qi => (H.nativeInjectiveEmbeddingIso i).hom z) h
  rw [map_zsmul, originalClass_chart, map_zero] at hh
  exact three_boundary_ne_zero hh

/-- **Six kills the original mapped injective cokernel class.** $6c=0$ follows
from the injective earned chart and the exact original equation $6b=0$.

Source: derived here. -/
lemma six_originalClass : (6 : ℤ) • originalClass = 0 := by
  have hi := (AddCommGrpCat.mono_iff_injective (H.nativeInjectiveEmbeddingIso i).hom).1
    inferInstance
  apply hi
  rw [map_zsmul, originalClass_chart, six_boundary, map_zero]

/-- **A second genuine native injective object.**
$J=\operatorname{Injective.under}(I)$ is injective by the native presentation.

Source: derived here. -/
abbrev J : C := Injective.under I

/-- **The second original injective embedding.** $j=i;\iota_I$ is an actual mono.

Source: derived here. -/
def j : Z ⟶ J := i ≫ Injective.ι I

/-- **The second original embedding is mono.** Both original factors of $j$ are mono.

Source: derived here. -/
instance j_mono : Mono j := by dsimp only [j]; infer_instance

/-- **The actual second mapped injective cokernel.** $Q_j=\operatorname{coker}H_T(\pi_j)$.

Source: derived here. -/
abbrev Qj : AddCommGrpCat.{0} := cokernel (H.map (cokernel.π j))

/-- **The actual earned embedding change.** $e:Q_i\cong Q_j$ is constructed
through the two native first-derived charts, with no model-isomorphism premise.

Source: derived here. -/
def embeddingChange : Qi ≅ Qj := H.nativeInjectiveEmbeddingChangeIso i j

/-- **The same original class in the second genuine embedding.** $c_j=e(c)$.

Source: derived here. -/
def changedClass : Qj := embeddingChange.hom originalClass

/-- **The second actual chart retains the same original connecting class.**
$\kappa_j(c_j)=b$ follows from the earned embedding-change definition.

Source: derived here. -/
lemma changedClass_chart : (H.nativeInjectiveEmbeddingIso j).hom changedClass = boundary := by
  have h : embeddingChange.hom ≫ (H.nativeInjectiveEmbeddingIso j).hom =
      (H.nativeInjectiveEmbeddingIso i).hom := by
    simp only [embeddingChange, Functor.nativeInjectiveEmbeddingChangeIso,
      Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  calc
    _ = ((embeddingChange.hom ≫ (H.nativeInjectiveEmbeddingIso j).hom) originalClass) := rfl
    _ = (H.nativeInjectiveEmbeddingIso i).hom originalClass := by rw [h]
    _ = boundary := originalClass_chart

/-- **Changing the actual injective embedding preserves nonzeroness.** $c_j\ne0$.

Source: derived here. -/
lemma changedClass_ne_zero : changedClass ≠ 0 := by
  intro h
  have hh := changedClass_chart
  rw [h, map_zero] at hh
  exact boundary_ne_zero hh.symm

/-- **The original scalar-two action remains nonzero after the embedding change.**
$2c_j\ne0$ because the actual chart retains $2b$.

Source: derived here. -/
lemma two_changedClass_ne_zero : (2 : ℤ) • changedClass ≠ 0 := by
  intro h
  have hh := congrArg (fun z : Qj => (H.nativeInjectiveEmbeddingIso j).hom z) h
  rw [map_zsmul, changedClass_chart, map_zero] at hh
  exact two_boundary_ne_zero hh

/-- **The original scalar-three action remains nonzero after the embedding change.**
$3c_j\ne0$ because the actual chart retains $3b$.

Source: derived here. -/
lemma three_changedClass_ne_zero : (3 : ℤ) • changedClass ≠ 0 := by
  intro h
  have hh := congrArg (fun z : Qj => (H.nativeInjectiveEmbeddingIso j).hom z) h
  rw [map_zsmul, changedClass_chart, map_zero] at hh
  exact three_boundary_ne_zero hh

/-- **The second actual class retains its original annihilator.** $6c_j=0$.

Source: derived here. -/
lemma six_changedClass : (6 : ℤ) • changedClass = 0 := by
  change (6 : ℤ) • embeddingChange.hom originalClass = 0
  rw [← map_zsmul, six_originalClass, map_zero]

/-- **The actual scalar coefficient transformation.**
$\alpha_a=a\,\mathrm{id}_{H_T}$ is an original natural transformation of the additive representable.

Source: derived here. -/
def scalarCoefficient (a : ℤ) : H ⟶ H := a • 𝟙 H

/-- **The actual coefficient quotient acts by the original scalar on $c$.**
$Q_i(\alpha_a)(c)=a c$ follows from the original cokernel projection square.

Source: derived here. -/
lemma scalarCoefficient_originalClass (a : ℤ) :
    Functor.nativeInjectiveEmbeddingCoefficient (scalarCoefficient a) i originalClass =
      a • originalClass := by
  have h := congrArg (fun f : H.obj Y ⟶ Qi => f x)
    (Functor.nativeInjectiveCokernelCoefficient_projection (scalarCoefficient a) S)
  change Functor.nativeInjectiveEmbeddingCoefficient (scalarCoefficient a) i originalClass =
    cokernel.π (H.map q) (a • x) at h
  exact h.trans (map_zsmul (cokernel.π (H.map q)) a x)

/-- **The scalar-two original injective coefficient map is nonzero.**
$Q_i(\alpha_2)\ne0$ because its actual value on $c$ is the nonzero class $2c$.

Source: derived here. -/
lemma scalarCoefficient_two_ne_zero :
    Functor.nativeInjectiveEmbeddingCoefficient (scalarCoefficient 2) i ≠ 0 := by
  intro h
  have hh := scalarCoefficient_originalClass 2
  rw [h] at hh
  exact two_originalClass_ne_zero (by simpa using hh.symm)

/-- **The scalar-three original injective coefficient map is not the identity.**
$Q_i(\alpha_3)\ne\mathrm{id}$ since equality would force $2c=0$.

Source: derived here. -/
lemma scalarCoefficient_three_ne_id :
    Functor.nativeInjectiveEmbeddingCoefficient (scalarCoefficient 3) i ≠ 𝟙 Qi := by
  intro h
  have hh := scalarCoefficient_originalClass 3
  rw [h] at hh
  have hc : (3 : ℤ) • originalClass = originalClass := by simpa using hh.symm
  apply two_originalClass_ne_zero
  have hn : (2 : ℤ) = 3 - 1 := by norm_num
  rw [hn, sub_smul, hc, one_smul, sub_self]

/-- **Original scalar coefficients commute with this actual injective embedding change.**
$e;Q_j(\alpha_a)=Q_i(\alpha_a);e$ is the published earned coefficient square.

Source: derived here. -/
lemma scalarCoefficient_change_square (a : ℤ) :
    embeddingChange.hom ≫ Functor.nativeInjectiveEmbeddingCoefficient (scalarCoefficient a) j =
      Functor.nativeInjectiveEmbeddingCoefficient (scalarCoefficient a) i ≫ embeddingChange.hom :=
  Functor.nativeInjectiveEmbeddingChangeIso_coefficient (scalarCoefficient a) i j

end MathlibExtTest.NativeInjectiveMiddleCoefficientChange
