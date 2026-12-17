/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.CategoryTheory.Preadditive.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# An original-cone lift through the sequential identity-minus-bond difference

Let $C$ be preadditive with countable products, let $A:\mathbb N^{\mathrm{op}}\to C$
be an inverse diagram, and let $c=(X,p_N)$ be any original cone. Put
$L_c=(p_N)_N:X\to\prod_NA_N$ and $D_A(x)_N=x_N-a_Nx_{N+1}$.

The original maps $-Np_N$ define $R_c:X\to\prod_NA_N$. Their difference is exactly
$D_AR_c=L_c$, because $a_Np_{N+1}=p_N$ and $(N+1)-N=1$. Thus the original cone
inclusion has an actual lift through the same difference. No splitting of the tower,
limiting property of the cone, or epimorphic-difference hypothesis is a premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
  (A : ℕᵒᵖ ⥤ C) (c : Cone A)

/-- **Original cone inclusion into the sequential product.**

For any cone $c=(X,p_N)$ on the inverse diagram $A$, its original product map is
$L_c:X\to\prod_NA_N$, with $N$-th coordinate $p_N$. The cone need not be limiting.

Source: derived here. -/
def sequentialConeOriginalToProduct : c.pt ⟶ sequentialProduct A :=
  Pi.lift (fun N : ℕ => c.π.app (op N))

/-- **Original coordinate of the cone product inclusion.**

For the original cone inclusion $L_c$, the exact projection equation is
$\pi_NL_c=p_N$. The chosen product and the original cone legs are unchanged.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem sequentialConeOriginalToProduct_π (N : ℕ) :
    sequentialConeOriginalToProduct A c ≫ Pi.π (fun N : ℕ => A.obj (op N)) N =
      c.π.app (op N) :=
  Pi.lift_comp_π _ _

/-- **Actual original-cone lift through the identity-minus-bond difference.**

For the original cone $c$, define $R_c:X\to\prod_NA_N$ by
$\pi_NR_c=-Np_N$. This is a product of scalar multiples of the original maps, without
choosing any inverses of the bonding morphisms.

Source: derived here. -/
def sequentialConeDifferenceLift : c.pt ⟶ sequentialProduct A :=
  Pi.lift (fun N : ℕ => (-(N : ℤ)) • c.π.app (op N))

/-- **Original weighted coordinate of the difference lift.**

For the actual lift $R_c$, the $N$-th coordinate is exactly $-Np_N$. The negative
integer coefficient matches the original identity-minus-successor difference.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem sequentialConeDifferenceLift_π (N : ℕ) :
    sequentialConeDifferenceLift A c ≫ Pi.π (fun N : ℕ => A.obj (op N)) N =
      (-(N : ℤ)) • c.π.app (op N) :=
  Pi.lift_comp_π _ _

/-- **The original difference of the weighted cone lift is the cone inclusion.**

For the original inverse diagram and cone, the constructed maps satisfy
$D_AR_c=L_c$. At every coordinate the calculation is
$-Np_N+(N+1)a_Np_{N+1}=p_N$, using only the original cone equation.

Source: derived here. -/
@[reassoc]
theorem sequentialConeDifferenceLift_comp_difference :
    sequentialConeDifferenceLift A c ≫ sequentialDifference A =
      sequentialConeOriginalToProduct A c := by
  apply Pi.hom_ext
  intro N
  simp only [Category.assoc, sequentialDifference_π, Preadditive.comp_sub,
    sequentialConeDifferenceLift_π, sequentialConeDifferenceLift_π_assoc,
    sequentialConeOriginalToProduct_π, Preadditive.zsmul_comp]
  rw [c.w (homOfLE (Nat.le_succ N)).op, ← sub_zsmul]
  have h : (-(N : ℤ)) - -((N + 1 : ℕ) : ℤ) = 1 := by omega
  rw [h, one_zsmul]

/-- **Original cone-morphism naturality of the constructed difference lift.**

For $\alpha:A\to B$ and an actual cone morphism $m:\alpha_*c\to d$,
$P\alpha\,R_c=R_dm$. The equation preserves the same original cone legs and
the same coefficient $-N$ at every stage, without invertibility assumptions.

Source: derived here. -/
@[reassoc]
theorem sequentialConeDifferenceLift_naturality {B : ℕᵒᵖ ⥤ C} (α : A ⟶ B)
    (d : Cone B) (m : (Cone.postcompose α).obj c ⟶ d) :
    sequentialConeDifferenceLift A c ≫ sequentialProductMap α =
      m.hom ≫ sequentialConeDifferenceLift B d := by
  apply Pi.hom_ext
  intro N
  simp only [Category.assoc, sequentialProductMap_π, sequentialConeDifferenceLift_π,
    sequentialConeDifferenceLift_π_assoc, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  rw [m.w]

section Cokernel

variable [HasCokernels C]

/-- **The original cone inclusion is zero in the native Roos cokernel.**

For the native sequential Roos cokernel $\operatorname{coker}(D_A)$, the original cone
map satisfies $\pi_DL_c=0$. The vanishing follows from the explicit lift $R_c$; it
does not assert that the whole Roos cokernel vanishes.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem sequentialConeOriginalToProduct_limOneπ :
    sequentialConeOriginalToProduct A c ≫ sequentialLimOneπ A = 0 := by
  rw [← sequentialConeDifferenceLift_comp_difference A c, Category.assoc,
    sequentialDifference_comp_limOneπ, CategoryTheory.Limits.comp_zero]

/-- **The chosen-limit inclusion has the same zero native Roos-cokernel image.**

When $A$ has a chosen limit, the canonical inclusion
$L_A:\varprojlim A\to\prod_NA_N$ satisfies $\pi_DL_A=0$. This is the original
limit cone specialization of the explicit weighted-cone lift.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem sequentialLimitToProduct_limOneπ [HasLimit A] :
    sequentialLimitToProduct A ≫ sequentialLimOneπ A = 0 :=
  sequentialConeOriginalToProduct_limOneπ A (limit.cone A)

end Cokernel

end CategoryTheory.Limits
