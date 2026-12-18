/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyIntegerCoefficients

/-!
# Homotopic original coefficients and composition on the cohomology quotient

The earned source and target quotient maps retain the actual composition of their
complex morphisms. Native homotopies identify the corresponding maps by their
original homotopy-category readers. A rectangle whose two composite coefficients
are homotopic therefore gives equality on the native cohomology quotient.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex.CohomologyClass

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K K' K'' L L' L'' : CochainComplex C ℤ} {n : ℤ}

/-- **Original source coefficient composition is contravariant on the quotient.**
Fix preadditive $C$ with Hom world $v$, integer complexes $K'',K',K,L$,
$n\in\mathbb Z$, $a:K'\to K$, $b:K''\to K'$ and native class $x$.
Then $(b;a)^*x=b^*(a^*x)$ with the actual original composite.

Source: derived here. -/
lemma precompAddHom_comp_coefficient (a : K' ⟶ K) (b : K'' ⟶ K')
    (x : CohomologyClass K L n) :
    precompAddHom (b ≫ a) x = precompAddHom b (precompAddHom a x) := by
  apply (CohomologyClass.homAddEquiv).injective
  change toHom _ = toHom _
  simp only [toHom_precompAddHom, Functor.map_comp, Category.assoc]

/-- **Original target coefficient composition is covariant on the quotient.**
For preadditive $C$, integer complexes $K,L,L',L''$, $n\in\mathbb Z$,
$a:L\to L'$, $b:L'\to L''$ and native class $x$,
$(a;b)_*x=b_*(a_*x)$ with the actual original composite.

Source: derived here. -/
lemma postcompAddHom_comp_coefficient (a : L ⟶ L') (b : L' ⟶ L'')
    (x : CohomologyClass K L n) :
    postcompAddHom (a ≫ b) x = postcompAddHom b (postcompAddHom a x) := by
  apply (CohomologyClass.homAddEquiv).injective
  change toHom _ = toHom _
  simp only [toHom_postcompAddHom, Functor.map_comp, Category.assoc]

/-- **A native homotopy of original source coefficients gives equal quotient maps.**
Fix preadditive $C$, integer complexes $K',K,L$, $n\in\mathbb Z$,
$a,b:K'\to K$, a native homotopy $a\simeq b$, and native class $x$.
Then $a^*x=b^*x$ by the existing homotopy quotient reader.

Source: derived here. -/
lemma precompAddHom_eq_of_homotopy {a b : K' ⟶ K} (h : Homotopy a b)
    (x : CohomologyClass K L n) : precompAddHom a x = precompAddHom b x := by
  apply (CohomologyClass.homAddEquiv).injective
  change toHom _ = toHom _
  rw [toHom_precompAddHom, toHom_precompAddHom,
    HomotopyCategory.eq_of_homotopy a b h]

/-- **A native homotopy of original target coefficients gives equal quotient maps.**
For preadditive $C$, integer complexes $K,L,L'$, $n\in\mathbb Z$,
$a,b:L\to L'$, a native homotopy $a\simeq b$ and native class $x$,
$a_*x=b_*x$. The shifted homotopy is the native one in degree $n$.

Source: derived here. -/
lemma postcompAddHom_eq_of_homotopy {a b : L ⟶ L'} (h : Homotopy a b)
    (x : CohomologyClass K L n) : postcompAddHom a x = postcompAddHom b x := by
  apply (CohomologyClass.homAddEquiv).injective
  change toHom _ = toHom _
  rw [toHom_postcompAddHom, toHom_postcompAddHom,
    HomotopyCategory.eq_of_homotopy (a⟦n⟧') (b⟦n⟧') (h.shift n)]

/-- **A homotopic source composite retains the original contravariant quotient action.**
Fix preadditive $C$, integer complexes $K'',K',K,L$, $n\in\mathbb Z$,
$a:K'\to K$, $b:K''\to K'$, $c:K''\to K$ and native homotopy $c\simeq b;a$.
For an original native class $x$, one has $c^*x=b^*(a^*x)$.

Source: derived here. -/
lemma precompAddHom_comp_of_homotopy (a : K' ⟶ K) (b : K'' ⟶ K')
    (c : K'' ⟶ K) (h : Homotopy c (b ≫ a)) (x : CohomologyClass K L n) :
    precompAddHom c x = precompAddHom b (precompAddHom a x) := by
  rw [precompAddHom_eq_of_homotopy h, precompAddHom_comp_coefficient]

/-- **A homotopic target composite retains the original covariant quotient action.**
For preadditive $C$, integer complexes $K,L,L',L''$, $n\in\mathbb Z$,
$a:L\to L'$, $b:L'\to L''$, $c:L\to L''$ and native homotopy $c\simeq a;b$,
the original class $x$ obeys $c_*x=b_*(a_*x)$.

Source: derived here. -/
lemma postcompAddHom_comp_of_homotopy (a : L ⟶ L') (b : L' ⟶ L'')
    (c : L ⟶ L'') (h : Homotopy c (a ≫ b)) (x : CohomologyClass K L n) :
    postcompAddHom c x = postcompAddHom b (postcompAddHom a x) := by
  rw [postcompAddHom_eq_of_homotopy h, postcompAddHom_comp_coefficient]

/-- **A source rectangle commuting up to native homotopy gives the same quotient action.**
Fix preadditive $C$, integer complexes $K'',K_1,K_2,K,L$, $n\in\mathbb Z$,
$a_1:K_1\to K$, $b_1:K''\to K_1$, $a_2:K_2\to K$, $b_2:K''\to K_2$, and
native homotopy $b_1;a_1\simeq b_2;a_2$. For native class $x$,
$b_1^*(a_1^*x)=b_2^*(a_2^*x)$ without an assumed quotient-level square.

Source: derived here. -/
lemma precompAddHom_rectangle_of_homotopy {K₁ K₂ : CochainComplex C ℤ}
    (a₁ : K₁ ⟶ K) (b₁ : K'' ⟶ K₁) (a₂ : K₂ ⟶ K) (b₂ : K'' ⟶ K₂)
    (h : Homotopy (b₁ ≫ a₁) (b₂ ≫ a₂)) (x : CohomologyClass K L n) :
    precompAddHom b₁ (precompAddHom a₁ x) = precompAddHom b₂ (precompAddHom a₂ x) := by
  rw [← precompAddHom_comp_coefficient, ← precompAddHom_comp_coefficient]
  exact precompAddHom_eq_of_homotopy h x

end CochainComplex.HomComplex.CohomologyClass
