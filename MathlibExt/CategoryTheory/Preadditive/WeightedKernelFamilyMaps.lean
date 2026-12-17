/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedKernelProjectors

/-!
# Actual finite primary maps from weighted endomorphism factorizations

Let $C$ be a preadditive category with kernels and $X$ an object. For finitely
many actual endomorphisms $A_i$, let $P=A_iT_i=T_iA_i$ be their common product
and let $W_i$ commute with $A_i$. The weighted cofactors $W_iT_i$ then give
actual maps $\ker P\to\ker A_i$, with the original kernel inclusions in the
reverse direction. If every other cofactor $T_j$ is right-divisible by $A_i$
and $\sum_iW_iT_i=1$, these maps have the primary Kronecker identities.
All conditions are equations or factorizations between the original operators.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C]
variable {X : C} {n : ℕ}
variable (P : End X) (A T W : Fin n → End X)
variable (hAT : ∀ i, A i * T i = P) (hTA : ∀ i, T i * A i = P)
variable (hAW : ∀ i, Commute (A i) (W i))
variable (hdiv : ∀ i j, i ≠ j → ∃ D : End X, T j = D * A i)
variable (htotal : ∑ i, W i * T i = 1)

/-- **An original factor kernel lies in the original common-product kernel.**
In a preadditive category with kernels, the actual factorization $T_iA_i=P$
gives the native inclusion $\ker A_i\to\ker P$ retaining the original map to $X$.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
def factorInclusion (i : Fin n) : kernel (A i).asHom ⟶ kernel P.asHom :=
  kernel.lift P.asHom (kernel.ι (A i).asHom) (by
    rw [← hTA i, End.mul_asHom, ← Category.assoc, kernel.condition, zero_comp])

/-- **The weighted cofactor is killed by its actual primary operator.**
In a preadditive category with kernels, $A_iT_i=P$ and $A_iW_i=W_iA_i$
make the original restricted map $W_iT_i$ on $\ker P$ killed by $A_i$.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
theorem factorWeighted_condition (i : Fin n) :
    (kernel.ι P.asHom ≫ (W i * T i).asHom) ≫ (A i).asHom = 0 := by
  have hc : A i * (W i * T i) = W i * P := by
    rw [← mul_assoc, (hAW i).eq, mul_assoc, hAT i]
  have he : (W i * T i).asHom ≫ (A i).asHom = P.asHom ≫ (W i).asHom :=
    congrArg End.asHom hc
  rw [Category.assoc, he, ← Category.assoc, kernel.condition, zero_comp]

/-- **Actual finite weighted primary projection.** In a preadditive category
with kernels, the native lift of $W_iT_i$ under $A_iT_i=P$ and $A_iW_i=W_iA_i$
gives an actual map $\ker P\to\ker A_i$ without an expected splitting premise.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
def factorProjection (i : Fin n) : kernel P.asHom ⟶ kernel (A i).asHom :=
  kernel.lift (A i).asHom (kernel.ι P.asHom ≫ (W i * T i).asHom)
    (factorWeighted_condition P A T W hAT hAW i)

/-- **The actual finite factor inclusion keeps the original kernel inclusion.**
For $T_iA_i=P$ in a preadditive category with kernels, inclusion into
$\ker P$ followed by its native inclusion in $X$ is exactly the original
inclusion of $\ker A_i$.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
@[reassoc (attr := simp)] theorem factorInclusion_ι (i : Fin n) :
    factorInclusion P A T hTA i ≫ kernel.ι P.asHom = kernel.ι (A i).asHom := by
  simp [factorInclusion]

/-- **The actual finite projection keeps the original weighted cofactor.**
For $A_iT_i=P$ and $A_iW_i=W_iA_i$ in a preadditive category with kernels,
the primary projection followed by its native inclusion is exactly the
restricted original map $W_iT_i$.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
@[reassoc (attr := simp)] theorem factorProjection_ι (i : Fin n) :
    factorProjection P A T W hAT hAW i ≫ kernel.ι (A i).asHom =
      kernel.ι P.asHom ≫ (W i * T i).asHom := by
  simp [factorProjection]

/-- **Every other weighted cofactor kills an original primary kernel.**
In a preadditive category with kernels, if $T_j=DA_i$ for $i\ne j$,
then the original restricted map $W_jT_j$ is zero on $\ker A_i$.
No commutation between $W_j$ and $A_i$ is needed for this off-diagonal law.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
theorem factorWeighted_off_diagonal (i j : Fin n) (hij : i ≠ j) :
    kernel.ι (A i).asHom ≫ (W j * T j).asHom = 0 := by
  obtain ⟨D, hD⟩ := hdiv i j hij
  rw [hD]
  simp only [End.mul_asHom, Category.assoc]
  rw [← Category.assoc, kernel.condition, zero_comp]

/-- **The total actual weighted cofactors retain each original primary kernel.**
In a preadditive category with kernels, if $\sum_jW_jT_j=1$ and all other
cofactors are right-divisible by $A_i$, then the restricted map $W_iT_i$
is the identity on $\ker A_i$, read through its original inclusion in $X$.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
theorem factorWeighted_on_kernel (i : Fin n) :
    kernel.ι (A i).asHom ≫ (W i * T i).asHom = kernel.ι (A i).asHom := by
  have he : (∑ j, (W j * T j).asHom) = 𝟙 X := by
    simpa only [End.sum_asHom] using congrArg End.asHom htotal
  have hh := congrArg (fun f : X ⟶ X => kernel.ι (A i).asHom ≫ f) he
  rw [Preadditive.comp_sum, Category.comp_id] at hh
  have hs : (∑ j, kernel.ι (A i).asHom ≫ (W j * T j).asHom) =
      kernel.ι (A i).asHom ≫ (W i * T i).asHom := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      exact factorWeighted_off_diagonal A T W hdiv i j hji.symm
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  exact hs.symm.trans hh

/-- **Actual finite factor inclusion and projection give the diagonal identity.**
In a preadditive category with kernels, common-product factorizations,
the indicated cofactor commutations, cross-divisibility and weighted total
$\sum_iW_iT_i=1$ give the identity on each original primary kernel.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
@[reassoc (attr := simp)] theorem factorInclusion_projection_self (i : Fin n) :
    factorInclusion P A T hTA i ≫ factorProjection P A T W hAT hAW i =
      𝟙 (kernel (A i).asHom) := by
  apply (cancel_mono (kernel.ι (A i).asHom)).mp
  simp only [Category.assoc, factorProjection_ι, factorInclusion_ι_assoc, Category.id_comp]
  exact factorWeighted_on_kernel A T W hdiv htotal i

/-- **Actual finite factor inclusion and projection give zero off the diagonal.**
In a preadditive category with kernels, the same common-product and
cross-divisibility data give zero from an original primary summand to any
different projected primary summand.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
@[reassoc (attr := simp)] theorem factorInclusion_projection_ne
    (i j : Fin n) (hij : i ≠ j) :
    factorInclusion P A T hTA i ≫ factorProjection P A T W hAT hAW j = 0 := by
  apply (cancel_mono (kernel.ι (A j).asHom)).mp
  simp only [Category.assoc, factorProjection_ι, factorInclusion_ι_assoc, zero_comp]
  exact factorWeighted_off_diagonal A T W hdiv i j hij

end CategoryTheory.Limits.WeightedKernel
