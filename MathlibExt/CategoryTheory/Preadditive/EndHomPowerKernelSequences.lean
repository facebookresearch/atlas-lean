/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomExactSequences

/-!
# Actual short exact ladders of native end-Hom power kernels

For each original endomorphism power, the actual kernel-range sequence is
short exact. One more operator application gives a genuine morphism of these
short complexes: kernel inclusion on the left, identity on the original Hom
object, and the actual next-power map on the range.

The next-range map is surjective by its original power witness. No splitting,
expected power comparison, or finite-dimensional input is needed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE

namespace MathlibExt.EndHom

variable {E : Type uE} [Category.{vE} E] [Preadditive E] {X Y : E}

/-- **One more actual native End power is one more original Hom-operator application.**
The relation is \(P_{e^{n+1}}=P_e\circ P_{e^n}\).

**Context.** Native End multiplication and actual integer-linear operator
composition retain their original order.

Source: derived here. -/
theorem postOperator_power_succ (e : End Y) (n : ℕ) :
    postOperator X (e ^ (n + 1)) = (postOperator X e).comp (postOperator X (e ^ n)) := by
  rw [pow_succ', postOperator_mul]

/-- **The actual next-power kernel contains the original power kernel.**
One has \(\ker P_{e^n}\subseteq\ker P_{e^{n+1}}\).

**Context.** The inclusion uses the original next-operator equation;
no enlarged or projected kernel object is substituted.

Source: derived here. -/
theorem powerKernel_le_succ (e : End Y) (n : ℕ) :
    (postOperator X (e ^ n)).ker ≤ (postOperator X (e ^ (n + 1))).ker := by
  intro f hf
  change postOperator X (e ^ n) f = 0 at hf
  change postOperator X (e ^ (n + 1)) f = 0
  rw [postOperator_power_succ]
  change postOperator X e (postOperator X (e ^ n) f) = 0
  rw [hf, map_zero]

/-- **The actual power range advances by the original operator.**
The linear map \(a_n:I_n\to I_{n+1}\) sends \(y\) to \(P_e(y)\).

**Context.** An original witness \(y=P_{e^n}(f)\) gives the next-range
witness \(P_{e^{n+1}}(f)\). The same Hom source map is retained.

Source: derived here. -/
def advancePowerRange (X : E) (e : End Y) (n : ℕ) :
    (postOperator X (e ^ n)).range →ₗ[ℤ] (postOperator X (e ^ (n + 1))).range :=
  ((postOperator X e).domRestrict (postOperator X (e ^ n)).range).codRestrict
    (postOperator X (e ^ (n + 1))).range (by
      rintro ⟨y, f, hf⟩
      refine ⟨f, ?_⟩
      rw [postOperator_power_succ]
      change postOperator X e (postOperator X (e ^ n) f) = postOperator X e y
      rw [hf])

/-- **The range advance retains the original operator value.**
The underlying Hom map of \(a_n(y)\) is exactly \(P_e(y)\).

Source: derived here. -/
@[simp] theorem advancePowerRange_apply (e : End Y) (n : ℕ)
    (y : (postOperator X (e ^ n)).range) :
    (advancePowerRange X e n y : X ⟶ Y) = postOperator X e y := rfl

/-- **The actual next-range map is surjective.**
Every \(P_{e^{n+1}}(f)\) is the image of the actual original range element
\(P_{e^n}(f)\), with the same retained Hom witness \(f\).

**Context.** No epi or splitting outcome is assumed; the power
factorization constructs the actual range preimage.

Source: derived here. -/
theorem advancePowerRange_surjective (e : End Y) (n : ℕ) :
    Function.Surjective (advancePowerRange X e n) := by
  rintro ⟨y, f, hf⟩
  refine ⟨⟨postOperator X (e ^ n) f, f, rfl⟩, ?_⟩
  apply Subtype.ext
  change postOperator X e (postOperator X (e ^ n) f) = y
  rw [← LinearMap.comp_apply, ← postOperator_power_succ, hf]

/-- **The actual kernel-range power ladder is a morphism of native short complexes.**
Its three components are \(K_n\hookrightarrow K_{n+1}\), \(1_A\), and \(a_n\).

**Context.** Both endpoint sequences are the actual short exact
kernel-range sequences. Native subtype and power equations prove both squares.

Source: derived here. -/
def kernelRangePowerStep (X : E) (e : End Y) (n : ℕ) :
    kernelRangeSequence X (e ^ n) ⟶ kernelRangeSequence X (e ^ (n + 1)) where
  τ₁ := ModuleCat.ofHom (Submodule.inclusion (powerKernel_le_succ (X := X) e n))
  τ₂ := 𝟙 _
  τ₃ := ModuleCat.ofHom (advancePowerRange X e n)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    exact LinearMap.congr_fun (postOperator_power_succ (X := X) e n) f

/-- **The actual ladder is between short exact sequences at every power.**
Both \(K_n\to A\to I_n\) and \(K_{n+1}\to A\to I_{n+1}\) are short exact.

**Context.** The original kernel and range are retained at each power;
this is actual exactness, not a preservation or splitting premise.

Source: derived here. -/
theorem kernelRangePowerStep_shortExact (e : End Y) (n : ℕ) :
    (kernelRangeSequence X (e ^ n)).ShortExact ∧
      (kernelRangeSequence X (e ^ (n + 1))).ShortExact :=
  ⟨kernelRangeSequence_shortExact _, kernelRangeSequence_shortExact _⟩

end MathlibExt.EndHom
