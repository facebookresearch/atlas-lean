/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveBimoduleCoefficient

/-!
# Original integer coefficient operators on projective derived tensor

Integer multiples of the coefficient identity are actual bimodule maps for
arbitrary rings. Their derived transformations retain multiplication order and
the inverse of minus one, without a noncommutative scalar action on Hom sets.

Source: derived here.
-/

@[expose] public section
noncomputable section

open CategoryTheory MulOpposite

universe u

namespace CochainComplex.Bounded

variable {R S : Type u} [Ring R] [Ring S]
    (E : Type u) [AddCommGroup E] [Module S E] [Module Rᵐᵒᵖ E]
    [SMulCommClass S Rᵐᵒᵖ E]

/-- **Integer multiplication is the original coefficient module map.**

For `z : ℤ`, define $m_z:E\to E$ by $e\mapsto z e$, using the actual
additive integer structure of the original left `S`-module.

Source: derived here. -/
def integerBimoduleCoefficient (z : ℤ) : E →ₗ[S] E :=
  z • (LinearMap.id : E →ₗ[S] E)

/-- **The integer coefficient reads the original multiple of each vector.**

For `e : E`, the value of $m_z$ is exactly $z e$.

Source: derived here. -/
@[simp] theorem integerBimoduleCoefficient_apply (z : ℤ) (e : E) :
    integerBimoduleCoefficient (S := S) E z e = z • e := by
  simp only [integerBimoduleCoefficient, LinearMap.smul_apply, LinearMap.id_apply]

/-- **Integer coefficients preserve the actual right ring action.**

For `r : R` and `e : E`, additivity of the original right action gives
$m_z(e r)=m_z(e)r$; no commutativity of `R` or `S` is used.

Source: derived here. -/
theorem integerBimoduleCoefficient_right (z : ℤ) (r : R) (e : E) :
    integerBimoduleCoefficient (S := S) E z (op r • e) =
      op r • integerBimoduleCoefficient (S := S) E z e := by
  rw [integerBimoduleCoefficient_apply, integerBimoduleCoefficient_apply]
  exact (map_zsmul (DistribSMul.toAddMonoidHom E (op r)) e z).symm

/-- **The integer unit gives the original coefficient identity.**

The map $m_1$ is the identity of the original `S`-module `E`.

Source: derived here. -/
@[simp] theorem integerBimoduleCoefficient_one :
    integerBimoduleCoefficient (S := S) E 1 = LinearMap.id := by
  ext e
  simp only [integerBimoduleCoefficient_apply, one_smul, LinearMap.id_apply]

/-- **Integer coefficient maps compose by the actual product.**

Applying $m_n$ and then $m_m$ gives $m_{mn}$ on every original coefficient vector.

Source: derived here. -/
theorem integerBimoduleCoefficient_comp (m n : ℤ) :
    (integerBimoduleCoefficient (S := S) E m).comp
        (integerBimoduleCoefficient (S := S) E n) =
      integerBimoduleCoefficient (S := S) E (m * n) := by
  ext e
  simp only [LinearMap.comp_apply, integerBimoduleCoefficient_apply]
  exact (mul_smul m n e).symm

variable [Module.Finite S E] [Module.Projective Rᵐᵒᵖ E]

/-- **The integer coefficient acts by its actual derived natural transformation.**

For a finite projective right coefficient `E`, native lifting of $m_z$ gives
$D(m_z):D_E\to D_E$. No scalar module on derived Hom sets is introduced.

Source: derived here. -/
def projectiveBimoduleIntegerCoefficient (z : ℤ) :
    projectiveBimoduleDerived (R := R) (S := S) E ⟶
      projectiveBimoduleDerived (R := R) (S := S) E :=
  projectiveBimoduleCoefficient (integerBimoduleCoefficient (S := S) E z)
    (integerBimoduleCoefficient_right E z)

/-- **The actual derived integer unit is the identity.**

The original identity coefficient $m_1$ induces $1_{D_E}$.

Source: derived here. -/
@[simp] theorem projectiveBimoduleIntegerCoefficient_one :
    projectiveBimoduleIntegerCoefficient (R := R) (S := S) E 1 =
      𝟙 (projectiveBimoduleDerived (R := R) (S := S) E) := by
  unfold projectiveBimoduleIntegerCoefficient
  simp only [integerBimoduleCoefficient_one, projectiveBimoduleCoefficient_id]

/-- **Derived integer coefficients retain their original composition order.**

The map for `n` followed by the map for `m` is the actual map for $mn$.

Source: derived here. -/
theorem projectiveBimoduleIntegerCoefficient_comp (m n : ℤ) :
    projectiveBimoduleIntegerCoefficient (R := R) (S := S) E n ≫
        projectiveBimoduleIntegerCoefficient (R := R) (S := S) E m =
      projectiveBimoduleIntegerCoefficient (R := R) (S := S) E (m * n) := by
  unfold projectiveBimoduleIntegerCoefficient
  rw [← projectiveBimoduleCoefficient_comp, integerBimoduleCoefficient_comp]

/-- **Minus one gives an actual involutive derived coefficient isomorphism.**

The original coefficient $m_{-1}$ is its own inverse because
$(-1)(-1)=1$, and the constructed derived transformations retain this identity.

Source: derived here. -/
def projectiveBimoduleNegationIso :
    projectiveBimoduleDerived (R := R) (S := S) E ≅
      projectiveBimoduleDerived (R := R) (S := S) E where
  hom := projectiveBimoduleIntegerCoefficient E (-1)
  inv := projectiveBimoduleIntegerCoefficient E (-1)
  hom_inv_id := by
    rw [projectiveBimoduleIntegerCoefficient_comp, neg_mul_neg, one_mul,
      projectiveBimoduleIntegerCoefficient_one]
  inv_hom_id := by
    rw [projectiveBimoduleIntegerCoefficient_comp, neg_mul_neg, one_mul,
      projectiveBimoduleIntegerCoefficient_one]

end CochainComplex.Bounded
