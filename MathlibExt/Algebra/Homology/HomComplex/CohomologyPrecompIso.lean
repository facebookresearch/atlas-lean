/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyClassMaps

/-!
**Precomposition by a complex isomorphism on cohomology classes.**

For $e:K\simeq L$ and an integer degree $n$, the existing precomposition maps
on cohomology classes give an additive equivalence from the classes $L\to M[n]$
to those $K\to M[n]$. Its inverse is precomposition by $e^{-1}$.
This packages the identity and composition laws of the original class maps.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex.CohomologyClass

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K L : CochainComplex C ℤ} (M : CochainComplex C ℤ) (n : ℤ)

/-- **Additive cohomology equivalence induced by a source complex isomorphism.**

For $e:K\simeq L$, precomposition by $e$ is the additive equivalence
$H^n\operatorname{Hom}(L,M)\simeq H^n\operatorname{Hom}(K,M)$.
Its inverse uses $e^{-1}$ and the existing class-map composition laws.

Source: derived here.
-/
def precompIsoAddEquiv (e : K ≅ L) : CohomologyClass L M n ≃+ CohomologyClass K M n where
  toFun := precompMap e.hom
  invFun := precompMap e.inv
  left_inv x := by
    change ((precompMap e.inv).comp (precompMap e.hom)) x = x
    simp only [precompMap_comp, e.inv_hom_id, precompMap_id, AddMonoidHom.id_apply]
  right_inv x := by
    change ((precompMap e.hom).comp (precompMap e.inv)) x = x
    simp only [precompMap_comp, e.hom_inv_id, precompMap_id, AddMonoidHom.id_apply]
  map_add' := (precompMap e.hom).map_add

/-- **Forward map of the source-isomorphism cohomology equivalence.**

For $e:K\simeq L$, the equivalence sends a class from $L$ to $M[n]$
to its original precomposition by $e:K\to L$.

Source: derived here.
-/
theorem precompIsoAddEquiv_apply (e : K ≅ L) (x : CohomologyClass L M n) :
    precompIsoAddEquiv M n e x = precompMap e.hom x := rfl

/-- **Inverse map of the source-isomorphism cohomology equivalence.**

For $e:K\simeq L$, the inverse equivalence sends a class from $K$ to $M[n]$
to its original precomposition by $e^{-1}:L\to K$.

Source: derived here.
-/
theorem precompIsoAddEquiv_symm_apply (e : K ≅ L) (x : CohomologyClass K M n) :
    (precompIsoAddEquiv M n e).symm x = precompMap e.inv x := rfl

end CochainComplex.HomComplex.CohomologyClass
