/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomPowerKernelSequences

/-!
# Actual backward cokernel ladders of native end-Hom powers

The original ranges decrease as the native endomorphism power increases.
The native quotient factor map therefore gives a surjective map from the
next actual Hom cokernel to the previous one. Together with original range
inclusion and Hom identity, this is a morphism of the two short exact
range-cokernel sequences.

The intermediate range-to-next-cokernel-to-current-cokernel triple is exact.
Its kernel criterion retains the actual quotient representative and original
power range; no separate pointwise lift is promoted to a coefficient map.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE

namespace MathlibExt.EndHom

variable {E : Type uE} [Category.{vE} E] [Preadditive E] {X Y : E}

/-- **The actual next-power range lies in the original power range.**
One has \(I_{n+1}\subseteq I_n\), where \(I_n=\operatorname{range}P_{e^n}\).

**Context.** The retained witness for \(P_{e^{n+1}}(f)\) in \(I_n\)
is \(P_e(f)\), using the original native End multiplication order.

Source: derived here. -/
theorem powerRange_succ_le (e : End Y) (n : ℕ) :
    (postOperator X (e ^ (n + 1))).range ≤ (postOperator X (e ^ n)).range := by
  rintro f ⟨g, rfl⟩
  refine ⟨postOperator X e g, ?_⟩
  rw [pow_succ, postOperator_mul]
  rfl

/-- **The actual native quotient factor gives backward power-cokernel transport.**
The map \(b_n:C_{n+1}\to C_n\) sends the original class \([f]\) to \([f]\).

**Context.** The proved inclusion \(I_{n+1}\subseteq I_n\) supplies
native quotient well-definedness, with no expected factor map as a premise.

Source: derived here. -/
def decreasePowerCokernel (X : E) (e : End Y) (n : ℕ) :
    Cokernel X (e ^ (n + 1)) →ₗ[ℤ] Cokernel X (e ^ n) :=
  Submodule.factor (powerRange_succ_le (X := X) e n)

/-- **The backward factor retains the original Hom representative.**
For \(f:X\to Y\), one has \(b_n([f]_{n+1})=[f]_n\).

Source: derived here. -/
@[simp] theorem decreasePowerCokernel_mk (e : End Y) (n : ℕ) (f : X ⟶ Y) :
    decreasePowerCokernel X e n (Submodule.Quotient.mk f) = Submodule.Quotient.mk f := rfl

/-- **The actual backward power-cokernel factor is surjective.**
Every current quotient class has its original representative as a next
quotient-class preimage.

**Context.** This is native quotient-factor surjectivity, not an
assumed cokernel or coefficient functor outcome.

Source: derived here. -/
theorem decreasePowerCokernel_surjective (e : End Y) (n : ℕ) :
    Function.Surjective (decreasePowerCokernel X e n) :=
  Submodule.factor_surjective (powerRange_succ_le (X := X) e n)

/-- **The actual range-cokernel power ladder is a native short-complex morphism.**
Its three maps are \(I_{n+1}\hookrightarrow I_n\), \(1_A\), and \(b_n\).

**Context.** Both sequences are the original short exact range-cokernel
sequences; the two squares retain native subtype and quotient factor maps.

Source: derived here. -/
def rangeCokernelPowerStep (X : E) (e : End Y) (n : ℕ) :
    rangeCokernelSequence X (e ^ (n + 1)) ⟶ rangeCokernelSequence X (e ^ n) where
  τ₁ := ModuleCat.ofHom (Submodule.inclusion (powerRange_succ_le (X := X) e n))
  τ₂ := 𝟙 _
  τ₃ := ModuleCat.ofHom (decreasePowerCokernel X e n)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    rfl

/-- **An actual range element maps to its original next-power cokernel class.**
The map \(r_n:I_n\to C_{n+1}\) sends \(y\) to \([y]_{n+1}\).

**Context.** The original range subtype and next actual range quotient
are used, with no enlarged or altered range object.

Source: derived here. -/
def rangeToNextCokernel (X : E) (e : End Y) (n : ℕ) :
    (postOperator X (e ^ n)).range →ₗ[ℤ] Cokernel X (e ^ (n + 1)) :=
  (postOperator X (e ^ (n + 1))).range.mkQ.comp (postOperator X (e ^ n)).range.subtype

/-- **The range-to-cokernel map retains the original range value.**
For \(y\in I_n\), its image is the native quotient class \([y]_{n+1}\).

Source: derived here. -/
@[simp] theorem rangeToNextCokernel_apply (e : End Y) (n : ℕ)
    (y : (postOperator X (e ^ n)).range) :
    rangeToNextCokernel X e n y = Submodule.Quotient.mk (y : X ⟶ Y) := rfl

/-- **The actual range-to-cokernel-to-cokernel triple.**
The native short complex is \(I_n\xrightarrow{r_n}C_{n+1}\xrightarrow{b_n}C_n\).

**Context.** Every original range element is zero in its original
cokernel, proving the original composite is zero without a comparison premise.

Source: derived here. -/
def powerRangeCokernelTriple (X : E) (e : End Y) (n : ℕ) :
    ShortComplex (ModuleCat.{vE} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom (rangeToNextCokernel X e n))
    (ModuleCat.ofHom (decreasePowerCokernel X e n)) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      exact Submodule.Quotient.mk_eq_zero.mpr y.property)

/-- **The actual range-cokernel triple is exact.**
The kernel of \(b_n\) consists precisely of the original classes of \(I_n\).

**Context.** An actual next-cokernel representative \(f\) with \(b_n([f])=0\)
lies in \(I_n\) by native quotient zero. That same representative gives the lift.

Source: derived here. -/
theorem powerRangeCokernelTriple_exact (e : End Y) (n : ℕ) :
    (powerRangeCokernelTriple X e n).Exact := by
  apply (powerRangeCokernelTriple X e n).moduleCat_exact_iff.mpr
  intro q hq
  obtain ⟨f, rfl⟩ := (postOperator X (e ^ (n + 1))).range.mkQ_surjective q
  exact ⟨⟨f, Submodule.Quotient.mk_eq_zero.mp hq⟩, rfl⟩

end MathlibExt.EndHom
