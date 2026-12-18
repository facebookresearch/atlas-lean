/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceKernelCoefficientCriteria

/-!
# Actual image-stage and cokernel-boundary obstructions

An actual coefficient factorization `t = p ≫ j` has an epi first factor
and mono second factor when represented by the two original short exact
sequences `A → B → I` and `I → D → Q`. The killed class first maps to `I`;
in positive degrees its image can be a nonzero cokernel boundary. In degree
zero the native mono coefficient map is injective, leaving a kernel-stage lift.

The statements use the actual short exact sequences and existing kernel maps.
No image, quotient, boundary or factorization factory is defined.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceKernelExact

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y A B I D Q : C} (r : Retract X Y)
  (i : A ⟶ B) (p : B ⟶ I) (j : I ⟶ D) (q : D ⟶ Q)
  (hip : i ≫ p = 0) (hjq : j ≫ q = 0)

local notation "S₁" => ShortComplex.mk i p hip
local notation "S₂" => ShortComplex.mk j q hjq

variable (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)

/-- **The original factorization retains the actual kernel coefficient composition.**
For `r : Retract X Y`, original `p : B ⟶ I`, `j : I ⟶ D` and degree `n`,
\(C_{j\circ p}(k)=C_j(C_p(k))\).

Source: the public kernel coefficient composition law.
-/
private theorem factor_coefficient (n : ℕ) (k : sourceKernel r n B) :
    sourceKernelCoefficient r n (p ≫ j) k =
      sourceKernelCoefficient r n j (sourceKernelCoefficient r n p k) :=
  congrArg (fun a : sourceKernel r n B →+ sourceKernel r n D => a k)
    (sourceKernelCoefficient_comp r n p j)

/-- **A killed positive-degree coefficient class has its actual image-stage boundary witness.**
For `r : Retract X Y`, `t : B ⟶ D`, actual `t=p≫j`, short exact
`S₂ : I → D → Q`, and `n+1=m`,
\(C_t(k)=0\iff\exists a\in K_r^n(Q),\ a\cdot[S_2]=C_p(k)\).
The class `C_p(k)` need not be zero in positive degrees.

Source: the earned preceding-boundary exactness for the actual second sequence.
-/
theorem coefficient_factorization_obstruction {n m : ℕ} (h : n + 1 = m)
    (t : B ⟶ D) (ht : t = p ≫ j) (k : sourceKernel r m B) :
    sourceKernelCoefficient r m t k = 0 ↔
      ∃ a : sourceKernel r n Q,
        sourceKernelRightComp r n h₂.extClass h a = sourceKernelCoefficient r m p k := by
  rw [ht, factor_coefficient]
  exact previous_boundary_lift_iff r h₂ h (sourceKernelCoefficient r m p k)

/-- **Equal image-stage classes differ by the actual first-sequence coefficient image.**
For `r : Retract X Y`, short exact `S₁ : A → B → I`, degree `m` and
`k,ℓ ∈ K_rᵐ(B)`,
\(\exists a\in K_r^m(A),\ C_i(a)=k-\ell\iff C_p(k)=C_p(\ell)\).
This gives the original first-stage ambiguity without a new quotient factory.

Source: the earned coefficient-image exactness.
-/
include h₁ in
theorem image_stage_difference_lift_iff {m : ℕ} (k ℓ : sourceKernel r m B) :
    (∃ a : sourceKernel r m A, sourceKernelCoefficient r m i a = k - ℓ) ↔
      sourceKernelCoefficient r m p k = sourceKernelCoefficient r m p ℓ := by
  rw [← coefficient_lift_iff r h₁ (k - ℓ),
    (sourceKernelCoefficient r m p).map_sub, sub_eq_zero]

/-- **Two actual second-stage boundary witnesses differ by the preceding quotient image.**
For `r : Retract X Y`, short exact `S₂ : I → D → Q`, `n+1=m` and
`a,b ∈ K_rⁿ(Q)`,
\(\exists z\in K_r^n(D),\ C_q(z)=a-b\iff a\cdot[S_2]=b\cdot[S_2]\).
The witness ambiguity is earned from the same native covariant sequence.

Source: the earned zero-boundary exactness.
-/
theorem boundary_witness_difference_lift_iff {n m : ℕ} (h : n + 1 = m)
    (a b : sourceKernel r n Q) :
    (∃ z : sourceKernel r n D, sourceKernelCoefficient r n q z = a - b) ↔
      sourceKernelRightComp r n h₂.extClass h a =
        sourceKernelRightComp r n h₂.extClass h b := by
  rw [← boundary_zero_lift_iff r h₂ h (a - b),
    (sourceKernelRightComp r n h₂.extClass h).map_sub, sub_eq_zero]

/-- **The actual degree-zero factorization obstruction is a first-stage kernel lift.**
For `r : Retract X Y`, actual `t=p≫j`, short exact `S₁ : A → B → I`
and `S₂ : I → D → Q`,
\(C_t(k)=0\iff\exists a\in K_r^0(A),\ C_i(a)=k\).
The native mono `j` is used only in degree zero.

Source: native degree-zero coefficient injectivity and the earned first-sequence lift.
-/
include h₁ h₂ in
theorem coefficient_factorization_degree_zero (t : B ⟶ D) (ht : t = p ≫ j)
    (k : sourceKernel r 0 B) :
    sourceKernelCoefficient r 0 t k = 0 ↔
      ∃ a : sourceKernel r 0 A, sourceKernelCoefficient r 0 i a = k := by
  letI : Mono j := h₂.mono_f
  have hj : sourceKernelCoefficient r 0 j (sourceKernelCoefficient r 0 p k) = 0 ↔
      sourceKernelCoefficient r 0 p k = 0 := by
    constructor
    · intro hz
      apply coefficient_injective_degree_zero_of_mono r j
      exact hz.trans (sourceKernelCoefficient r 0 j).map_zero.symm
    · intro hz
      rw [hz, (sourceKernelCoefficient r 0 j).map_zero]
  rw [ht, factor_coefficient, hj]
  exact coefficient_lift_iff r h₁ k

end CategoryTheory.Abelian.Ext.SourceKernelExact
