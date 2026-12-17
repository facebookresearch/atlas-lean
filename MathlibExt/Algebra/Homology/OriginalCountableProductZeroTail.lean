/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CountableProductTail

/-!
# The original zero-cut product tail is the original complex

For a given complex $K$ with its actual product coordinate charts, the prefix
of length zero has the empty product in every original degree. It is therefore
a zero complex. The original zero-cut tail is the kernel of the zero projection
onto that prefix, and its original inclusion into $K$ is an isomorphism.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} {c : ComplexShape I}
  (K : HomologicalComplex C c) (X : I → ℕ → C)
  [∀ i, HasProduct (X i)] (χ : ∀ i, K.X i ≅ ∏ᶜ X i)
  (b : ∀ i j n, X i n ⟶ X j n)
  (a : ∀ i j n, (k : Fin n) → X i k.val ⟶ X j n)
  (hrow : ∀ i j n, K.d i j ≫ (χ j).hom ≫ Pi.π (X j) n =
    (χ i).hom ≫ (Pi.π (X i) n ≫ b i j n +
      ∑ k : Fin n, Pi.π (X i) k.val ≫ a i j n k))

/-- **The original empty prefix is zero in every degree.**

Let C be abelian, I an index type with complex shape c, and K a complex of shape c. Let
X:I->N->C be the actual factor family, with its full product given in every degree. The charts
chi_i identify K^i with that product. The maps b_{i,j,n} and a_{i,j,n,k} are the actual diagonal
and earlier-coordinate differential rows, and hrow is their displayed original differential
identity. The prefix P^0 uses the empty finite product in each degree.

For the original $K,X,\chi,b,a$ and row equations above, the prefix complex
$P^0$ has degree-$i$ term $\prod_{k\in\operatorname{Fin}(0)}X_{i,k}$.
Its identity is zero by the empty product's coordinate equations, so
$\operatorname{IsZero}(P^0)$.

Source: derived here. -/
lemma originalCountableProductZeroPrefix_isZero :
    IsZero (countableProductPrefix K X χ b a hrow 0) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply HomologicalComplex.hom_ext
  intro i
  change (𝟙 (∏ᶜ (fun k : Fin 0 => X i k.val))) = 0
  apply Pi.hom_ext
  intro k
  exact Fin.elim0 k

/-- **The original zero-cut tail inclusion is invertible.**

Let C be abelian, K a complex of shape c on I, and X:I->N->C its actual factor family, with full
products supplied in every degree. The charts chi_i:K^i~=product_n X_{i,n} and maps b_{i,j,n},
a_{i,j,n,k} satisfy the original differential-row identity hrow. Let P^0 be the native
empty-prefix complex and q_0:K->P^0 its actual projection; T^0 is its native kernel.

With the same original data, let $q_0:K\to P^0$ be the original empty-prefix
projection and $T^0=\ker(q_0)$ its native kernel. The actual original inclusion
$T^0\to K$ is an isomorphism, because $P^0$ is zero and $q_0=0$.

Source: derived here. -/
lemma originalCountableProductZeroTail_inclusion_isIso :
    IsIso (kernel.ι (countableProductPrefixProjection K X χ b a hrow 0)) := by
  have hq : countableProductPrefixProjection K X χ b a hrow 0 = 0 :=
    (originalCountableProductZeroPrefix_isZero K X χ b a hrow).eq_of_tgt _ _
  rw [hq]
  infer_instance

end HomologicalComplex
