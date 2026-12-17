/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedKernelFamilyIso

/-!
# Independence and original-map naturality of weighted primary comparisons

In a preadditive category with kernels, the inverse weighted primary
comparison is original addition of the kernel inclusions. It is independent
of the chosen weighted Bezout coefficients. An original morphism intertwining
the product and primary operators therefore commutes with the actual finite
kernel comparison, without a commutation premise for the chosen weights.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C]

/-- **Actual pair comparison is independent of structural weighted Bezout coefficients.**
For actual commuting endomorphisms $A,B$ in a preadditive category with kernels,
two coefficient pairs satisfying the cross-commutations and weighted Bezout
equation give the same original kernel biproduct projection.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
theorem pairIso_hom_independent {X : C} (A B U V U' V' : End X)
    (hAB : Commute A B) (hAV : Commute A V) (hBU : Commute B U)
    (hAV' : Commute A V') (hBU' : Commute B U')
    (h : U * A + V * B = 1) (h' : U' * A + V' * B = 1)
    [HasBinaryBiproduct (kernel A.asHom) (kernel B.asHom)] :
    (pairIso A B U V hAB hAV hBU h).hom =
      (pairIso A B U' V' hAB hAV' hBU' h').hom := by
  apply (cancel_mono (pairIso A B U V hAB hAV hBU h).inv).mp
  rw [Iso.hom_inv_id]
  change 𝟙 _ = (pairIso A B U' V' hAB hAV' hBU' h').hom ≫
    (pairIso A B U' V' hAB hAV' hBU' h').inv
  exact (pairIso A B U' V' hAB hAV' hBU' h').hom_inv_id.symm

variable {X Y : C} {n : ℕ}
variable (P : End X) (A T W : Fin n → End X)
variable (Q : End Y) (B Z V : Fin n → End Y)
variable (hAT : ∀ i, A i * T i = P) (hTA : ∀ i, T i * A i = P)
variable (hAW : ∀ i, Commute (A i) (W i))
variable (hdiv : ∀ i j, i ≠ j → ∃ D : End X, T j = D * A i)
variable (htotal : ∑ i, W i * T i = 1)
variable (hBZ : ∀ i, B i * Z i = Q) (hZB : ∀ i, Z i * B i = Q)
variable (hBV : ∀ i, Commute (B i) (V i))
variable (hdiv' : ∀ i j, i ≠ j → ∃ D : End Y, Z j = D * B i)
variable (htotal' : ∑ i, V i * Z i = 1)
variable (f : X ⟶ Y) (hP : P.asHom ≫ f = f ≫ Q.asHom)
variable (hA : ∀ i, (A i).asHom ≫ f = f ≫ (B i).asHom)

/-- **Original operator intertwiners commute with actual factor kernel inclusions.**
In a preadditive category with kernels, an original morphism intertwining
the common-product and primary operators gives the same two native maps
from each original primary kernel to the target common-product kernel.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
theorem factorInclusion_naturality (i : Fin n) :
    kernel.map (A i).asHom (B i).asHom f f (hA i) ≫ factorInclusion Q B Z hZB i =
      factorInclusion P A T hTA i ≫ kernel.map P.asHom Q.asHom f f hP := by
  apply (cancel_mono (kernel.ι Q.asHom)).mp
  simp [factorInclusion, kernel.map, Category.assoc]

variable [HasBiproduct (fun i => kernel (A i).asHom)]
variable [HasBiproduct (fun i => kernel (B i).asHom)]

/-- **Original finite weighted kernel addition is natural in operator intertwiners.**
For source and target structural weighted factorization data in a preadditive
category with kernels, an original morphism intertwining $P,A_i$ with $Q,B_i$
commutes with the inverse actual finite comparison. No compatibility of the
original morphism with the chosen weights is assumed.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
theorem familyIso_inv_naturality :
    biproduct.map (fun i => kernel.map (A i).asHom (B i).asHom f f (hA i)) ≫
        (familyIso Q B Z V hBZ hZB hBV hdiv' htotal').inv =
      (familyIso P A T W hAT hTA hAW hdiv htotal).inv ≫
        kernel.map P.asHom Q.asHom f f hP := by
  apply biproduct.hom_ext'
  intro i
  simp only [Category.assoc, biproduct.ι_map_assoc, ι_familyIso_inv_assoc,
    ι_familyIso_inv]
  exact factorInclusion_naturality P A T Q B Z hTA hZB f hP hA i

/-- **Actual finite weighted primary comparison is natural in original operator maps.**
For source and target structural weighted factorization data, an original
morphism intertwining the product and primary operators commutes with the
actual forward finite comparison. Naturality is earned from original inverse
addition, without a weight-intertwining or expected comparison-square premise.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
theorem familyIso_hom_naturality :
    kernel.map P.asHom Q.asHom f f hP ≫
        (familyIso Q B Z V hBZ hZB hBV hdiv' htotal').hom =
      (familyIso P A T W hAT hTA hAW hdiv htotal).hom ≫
        biproduct.map (fun i => kernel.map (A i).asHom (B i).asHom f f (hA i)) := by
  apply (cancel_mono (familyIso Q B Z V hBZ hZB hBV hdiv' htotal').inv).mp
  have hn := familyIso_inv_naturality P A T W Q B Z V hAT hTA hAW hdiv htotal
    hBZ hZB hBV hdiv' htotal' f hP hA
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hn, Iso.hom_inv_id_assoc]

end CategoryTheory.Limits.WeightedKernel
