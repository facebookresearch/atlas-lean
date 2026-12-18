/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedKernelFunctorNaturality

/-!
# Independence of weighted coefficient decompositions from cofactor choices

Fix the actual product $P$ and primary operators $A_i$ in a preadditive category with
kernels. Two structural weighted factorizations may use different cofactors and weights,
but each inverse adds the same original kernel inclusions. Their finite decompositions are
therefore equal. The same argument after coefficient transport requires preservation only
at $P$ and the $A_i$, and permits independent choices for two coefficient functors.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasKernels C]
variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasKernels D]
variable [HasFiniteBiproducts C] [HasFiniteBiproducts D]
variable {X : C} {n : ℕ} (P : End X) (A T W T' W' : Fin n → End X)
variable (hAT : ∀ i, A i * T i = P) (hTA : ∀ i, T i * A i = P)
variable (hAW : ∀ i, Commute (A i) (W i))
variable (hdiv : ∀ i j, i ≠ j → ∃ d : End X, T j = d * A i)
variable (htotal : ∑ i, W i * T i = 1)
variable (hAT' : ∀ i, A i * T' i = P) (hTA' : ∀ i, T' i * A i = P)
variable (hAW' : ∀ i, Commute (A i) (W' i))
variable (hdiv' : ∀ i j, i ≠ j → ∃ d : End X, T' j = d * A i)
variable (htotal' : ∑ i, W' i * T' i = 1)

/-- **The original finite kernel decomposition is independent of structural cofactors.**
For fixed actual $P,A_i$ in a preadditive category with kernels and finite biproducts,
any two weighted factorizations satisfying the original product, commutation,
cross-divisibility and total equations give the same kernel isomorphism. Both inverses
are the sum of the same original factor-kernel inclusions.

Source: derived here.
-/
theorem familyIso_choice_independent :
    familyIso P A T W hAT hTA hAW hdiv htotal =
      familyIso P A T' W' hAT' hTA' hAW' hdiv' htotal' := by
  have hi : (familyIso P A T W hAT hTA hAW hdiv htotal).inv =
      (familyIso P A T' W' hAT' hTA' hAW' hdiv' htotal').inv := by
    rw [familyIso_inv_eq_desc, familyIso_inv_eq_desc]
    rfl
  apply Iso.ext
  apply (cancel_mono (familyIso P A T W hAT hTA hAW hdiv htotal).inv).mp
  rw [Iso.hom_inv_id, hi, Iso.hom_inv_id]

/-- **Coefficient transport retains the same independence of all structural choices.**
For additive $F:C\to D$ preserving only the actual kernels of $P$ and the $A_i$,
the finite coefficient decomposition is independent of both the chosen cofactors and
weights. The source and target operators, original inclusions and native kernel comparisons
are fixed; no comparison of unrelated kernel objects is assumed.

Source: derived here.
-/
theorem mapFamilyIso_choice_independent (F : C ⥤ D) [F.Additive]
    [PreservesLimit (parallelPair P.asHom 0) F]
    [∀ i, PreservesLimit (parallelPair (A i).asHom 0) F] :
    mapFamilyIso F P A T W hAT hTA hAW hdiv htotal =
      mapFamilyIso F P A T' W' hAT' hTA' hAW' hdiv' htotal' := by
  have h := familyIso_choice_independent P A T W T' W' hAT hTA hAW hdiv htotal
    hAT' hTA' hAW' hdiv' htotal'
  simpa only [mapFamilyIso, h]

/-- **A coefficient natural transformation permits independent cofactor choices.**
For additive $F,G:C\to D$ preserving the actual product and primary kernels,
$\tau:F\Rightarrow G$ intertwines the $F$-decomposition built from one structural
factorization and the $G$-decomposition built from another. The square is earned from
native naturality and inverse-sum independence, with no compatibility premise on the weights.

Source: derived here.
-/
@[reassoc] theorem mapFamilyIso_natTrans_independent
    (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G)
    [PreservesLimit (parallelPair P.asHom 0) F]
    [PreservesLimit (parallelPair P.asHom 0) G]
    [∀ i, PreservesLimit (parallelPair (A i).asHom 0) F]
    [∀ i, PreservesLimit (parallelPair (A i).asHom 0) G] :
    kernel.map (F.map P.asHom) (G.map P.asHom) (τ.app X) (τ.app X)
        (τ.naturality P.asHom) ≫
        (mapFamilyIso G P A T' W' hAT' hTA' hAW' hdiv' htotal').hom =
      (mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).hom ≫
        biproduct.map (fun i => kernel.map (F.map (A i).asHom) (G.map (A i).asHom)
          (τ.app X) (τ.app X) (τ.naturality (A i).asHom)) := by
  rw [← mapFamilyIso_choice_independent P A T W T' W' hAT hTA hAW hdiv htotal
    hAT' hTA' hAW' hdiv' htotal' G]
  exact mapFamilyIso_natTrans F G τ P A T W hAT hTA hAW hdiv htotal

end CategoryTheory.Limits.WeightedKernel
