/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyCoefficientMaps

/-!
# Integer actions of original complex coefficients on cohomology classes

The native quotient-Hom reader is additive. It identifies the original quotient
source and target maps with ordinary precomposition and postcomposition in the
homotopy category. Therefore these maps are additive in the coefficient morphism
and retain its integer action, including noninvertible scalar coefficients.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex.CohomologyClass

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K K' L L' : CochainComplex C ℤ} {n : ℤ}

/-- **Original source coefficient addition is retained by the quotient map.**
Fix preadditive $C:\mathrm{Type}\,u$ with Hom world $v$, integer complexes
$K',K,L$, $n\in\mathbb Z$, $a,b:K'\to K$ and $x\in H^n\operatorname{Hom}(K,L)$.
Then $(a+b)^*x=a^*x+b^*x$ in the original native quotient.

Source: derived here. -/
lemma precompAddHom_add_coefficient (a b : K' ⟶ K) (x : CohomologyClass K L n) :
    precompAddHom (a + b) x = precompAddHom a x + precompAddHom b x := by
  apply (CohomologyClass.homAddEquiv).injective
  change toHom _ = toHom _
  simp only [toHom_precompAddHom, Functor.map_add, map_add, Preadditive.add_comp]

/-- **Original target coefficient addition is retained by the quotient map.**
For preadditive $C$, integer complexes $K,L,L'$, $n\in\mathbb Z$,
$a,b:L\to L'$ and $x\in H^n\operatorname{Hom}(K,L)$,
$(a+b)_*x=a_*x+b_*x$ with the original native target coefficients.

Source: derived here. -/
lemma postcompAddHom_add_coefficient (a b : L ⟶ L') (x : CohomologyClass K L n) :
    postcompAddHom (a + b) x = postcompAddHom a x + postcompAddHom b x := by
  apply (CohomologyClass.homAddEquiv).injective
  change toHom _ = toHom _
  simp only [toHom_postcompAddHom, Functor.map_add, map_add, Preadditive.comp_add]

/-- **The original source coefficient retains its integer scalar action.**
Fix preadditive $C$, integer complexes $K',K,L$, $n\in\mathbb Z$, $r\in\mathbb Z$,
$a:K'\to K$ and $x\in H^n\operatorname{Hom}(K,L)$. Then
$(r\,a)^*x=r(a^*x)$, where the right action is the additive quotient group action.

Source: derived here. -/
lemma precompAddHom_zsmul_coefficient (r : ℤ) (a : K' ⟶ K)
    (x : CohomologyClass K L n) : precompAddHom (r • a) x = r • precompAddHom a x := by
  apply (CohomologyClass.homAddEquiv).injective
  change toHom _ = toHom _
  simp only [toHom_precompAddHom, Functor.map_zsmul, map_zsmul, Preadditive.zsmul_comp]

/-- **The original target coefficient retains its integer scalar action.**
For preadditive $C$, integer complexes $K,L,L'$, $n\in\mathbb Z$, $r\in\mathbb Z$,
$b:L\to L'$ and $x\in H^n\operatorname{Hom}(K,L)$,
$(r\,b)_*x=r(b_*x)$ in the original additive quotient group.

Source: derived here. -/
lemma postcompAddHom_zsmul_coefficient (r : ℤ) (b : L ⟶ L')
    (x : CohomologyClass K L n) : postcompAddHom (r • b) x = r • postcompAddHom b x := by
  apply (CohomologyClass.homAddEquiv).injective
  change toHom _ = toHom _
  simp only [toHom_postcompAddHom, Functor.map_zsmul, map_zsmul, Preadditive.comp_zsmul]

/-- **The original identity source coefficient fixes its cohomology class.**
Fix preadditive $C$, integer complexes $K,L$, $n\in\mathbb Z$ and a native class
$x\in H^n\operatorname{Hom}(K,L)$. Then $(\mathrm{id}_K)^*x=x$.

Source: derived here. -/
lemma precompAddHom_identity (x : CohomologyClass K L n) : precompAddHom (𝟙 K) x = x := by
  apply (CohomologyClass.homAddEquiv).injective
  change toHom _ = toHom _
  rw [toHom_precompAddHom, Functor.map_id, Category.id_comp]

/-- **The original identity target coefficient fixes its cohomology class.**
For preadditive $C$, integer complexes $K,L$, $n\in\mathbb Z$ and native class
$x\in H^n\operatorname{Hom}(K,L)$, one has $(\mathrm{id}_L)_*x=x$.

Source: derived here. -/
lemma postcompAddHom_identity (x : CohomologyClass K L n) : postcompAddHom (𝟙 L) x = x := by
  apply (CohomologyClass.homAddEquiv).injective
  change toHom _ = toHom _
  simp only [toHom_postcompAddHom, Functor.map_id, Category.comp_id]

/-- **A scalar identity source coefficient acts by the same integer on the native class.**
Fix preadditive $C$, integer complexes $K,L$, $n\in\mathbb Z$, $r\in\mathbb Z$
and $x\in H^n\operatorname{Hom}(K,L)$. Then $(r\,\mathrm{id}_K)^*x=r x$.

Source: derived here. -/
lemma precompAddHom_integer_identity (r : ℤ) (x : CohomologyClass K L n) :
    precompAddHom (r • 𝟙 K) x = r • x := by
  rw [precompAddHom_zsmul_coefficient, precompAddHom_identity]

/-- **A scalar identity target coefficient acts by the same integer on the native class.**
For preadditive $C$, integer complexes $K,L$, $n\in\mathbb Z$, $r\in\mathbb Z$
and $x\in H^n\operatorname{Hom}(K,L)$, one has $(r\,\mathrm{id}_L)_*x=r x$.

Source: derived here. -/
lemma postcompAddHom_integer_identity (r : ℤ) (x : CohomologyClass K L n) :
    postcompAddHom (r • 𝟙 L) x = r • x := by
  rw [postcompAddHom_zsmul_coefficient, postcompAddHom_identity]

end CochainComplex.HomComplex.CohomologyClass
