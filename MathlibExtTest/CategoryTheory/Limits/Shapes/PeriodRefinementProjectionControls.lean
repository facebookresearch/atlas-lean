/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialIdentityWordRefinement
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRefinementProjectionKernelSequence
public import MathlibExtTest.CategoryTheory.Limits.Shapes.FiniteWordSixCoefficientObstructions
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# Integral and nonflat zero-divisor controls for actual refinement projections

For the identity endomorphism and zero word, the original quotient model is
the actual coefficient module. Two repetitions act by doubling in the forward
direction and by an actual isomorphism in the reverse direction. On integer
modules doubling is nonsurjective. On the original nonflat integer module
`ZMod 6`, the nonzero scalar-three map is killed by doubling.

The actual completion maps are nonzero in both settings. These controls use
the original quotient charts and concrete maps, without a field, flatness or
model-isomorphism premise.

Source: actual identity-word quotient characteristics and explicit scalar witnesses.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.PeriodicGeneral
open CategoryTheory.Limits.PeriodicGeneral.NormRefinement

namespace MathlibExtTest.PeriodRefinementProjectionControls

/-- The integral coefficient module is the actual rank-one module `ℤ`.

Source: the native integer module category. -/
abbrev Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- The zero-divisor coefficient is the actual integer module `ℤ/6`.

Source: the native integer module structure on ZMod 6. -/
abbrev Q : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 6)

/-- **The actual doubling coefficient map.** On the integer module `Q=ℤ/6`,
\[
 a_2=2\,1_Q:Q\longrightarrow Q.
\]
It is the original natural-number scalar map.

Source: native preadditive scalar multiplication. -/
abbrev two : Q ⟶ Q := (2 : ℕ) • 𝟙 Q

/-- **The actual nonzero annihilating coefficient map.** On `Q=ℤ/6`,
\[
 a_3=3\,1_Q:Q\longrightarrow Q.
\]
Its component at the actual element one is the nonzero element three.

Source: native preadditive scalar multiplication. -/
abbrev three : Q ⟶ Q := (3 : ℕ) • 𝟙 Q

/-- **The original annihilating coefficient map is nonzero.** On the actual
integer module `Q=ℤ/6`,
\[
 a_3\ne0.
\]
Evaluation at one gives the concrete nonzero coefficient three.

Source: the original scalar map on the actual module. -/
theorem three_ne_zero : three ≠ 0 := by
  intro h
  have hx := congrArg (fun f : Q ⟶ Q => f.hom (1 : ZMod 6)) h
  change (3 : ℕ) • (1 : ZMod 6) = 0 at hx
  rw [nsmul_eq_mul, mul_one] at hx
  exact (by decide : (3 : ZMod 6) ≠ 0) hx

/-- **The actual scalar-three map is killed by doubling.** On `Q=ℤ/6`,
\[
 a_3\,a_2=0.
\]
The equality holds on every original module element, since `2*3=0` in `ℤ/6`.

Source: explicit native scalar actions. -/
theorem three_comp_two_zero : three ≫ two = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : ℕ) • ((3 : ℕ) • (x : ZMod 6)) = 0
  simp only [nsmul_eq_mul]
  rw [← mul_assoc, show (2 : ZMod 6) * (3 : ZMod 6) = 0 by decide, zero_mul]

/-- **The original doubling map is nonmonic.** On the actual integer module
`Q=ℤ/6`,
\[
 \neg\operatorname{Mono}(a_2).
\]
The nonzero actual map `a_3` and its zero composite are the cancellation witness.

Source: native monomorphism cancellation on the two original scalar maps. -/
theorem two_not_mono : ¬ Mono two := by
  intro h
  letI : Mono two := h
  apply three_ne_zero
  apply (cancel_mono two).1
  rw [three_comp_two_zero, zero_comp]

/-- **The actual forward twofold refinement on the nonflat coefficient.**
Use the original identity endomorphism of `Q=ℤ/6`, the zero word of positive
length one, and repeat it twice. The published quotient map is
\[
 I_Q:\operatorname{coker}\rho_1\longrightarrow\operatorname{coker}\rho_2.
\]
Both quotient objects are the actual native cokernels.

Source: the published refinementQuotientMap. -/
def modSixForward :
    cokernel (finiteRelation Q Q (𝟙 Q) 1 (fun _ : Fin 1 => 0)) ⟶
      cokernel (finiteRelation Q Q (𝟙 Q) 2 (fun _ : Fin 2 => 0)) :=
  refinementQuotientMap Q Q (𝟙 Q) 1 (by decide) (fun _ : Fin 1 => 0) 2

/-- **The actual reverse twofold projection on the nonflat coefficient.**
For the same original identity endomorphism and zero word over `Q=ℤ/6`,
\[
 P_Q:\operatorname{coker}\rho_2\longrightarrow\operatorname{coker}\rho_1
\]
uses the actual auxiliary identity endomorphism of the second endpoint.

Source: the earned reverse refinementQuotientProjection. -/
def modSixReverse :
    cokernel (finiteRelation Q Q (𝟙 Q) 2 (fun _ : Fin 2 => 0)) ⟶
      cokernel (finiteRelation Q Q (𝟙 Q) 1 (fun _ : Fin 1 => 0)) :=
  refinementQuotientProjection Q Q (𝟙 Q) (𝟙 Q) 1 (by decide)
    (fun _ : Fin 1 => 0) (by intro i; simp) 2

/-- **The original quotient charts identify the forward refinement with doubling.**
For the actual identity/zero-word models over the integer module `Q=ℤ/6`,
\[
 E_1^{-1}I_QE_2=a_2.
\]
No scalar or model comparison is assumed in this calculation.

Source: identityZeroWordForward_norm and the actual identity norm for two repetitions. -/
theorem modSixForward_normalized :
    (identityZeroWordQuotientIso Q Q 1).inv ≫ modSixForward ≫
        (identityZeroWordQuotientIso Q Q 2).hom = two := by
  simpa only [normMap_identity_two] using
    identityZeroWordForward_norm Q Q 1 (by decide) 2

/-- **The actual forward quotient refinement is nonmonic.** For the original
nonflat coefficient `Q=ℤ/6` and the actual twofold zero-word refinement,
\[
 \neg\operatorname{Mono}(I_Q).
\]
Its native quotient normalization is the actual nonmonic doubling map.

Source: original quotient chart isomorphisms and the concrete scalar-three kernel witness. -/
theorem modSixForward_not_mono : ¬ Mono modSixForward := by
  intro h
  letI : Mono modSixForward := h
  apply two_not_mono
  rw [← modSixForward_normalized]
  infer_instance

/-- **The actual reverse quotient projection is invertible.** For the same
nonflat coefficient and twofold identity/zero-word refinement,
\[
 \operatorname{IsIso}(P_Q).
\]
The isomorphism is earned by the actual quotient charts, despite the nonmonic
forward norm action.

Source: identityZeroWordProjection_isIso. -/
theorem modSixReverse_isIso : IsIso modSixReverse := by
  exact identityZeroWordProjection_isIso Q Q (𝟙 Q) 1 (by decide) 2

/-- **The actual nonflat coefficient has a nonzero completion map.** For the
identity endomorphism and zero word on the integer module `Q=ℤ/6`,
\[
 \widehat\pi:Q\longrightarrow\lim Q_\bullet\quad\text{is nonzero}.
\]
The actual original quotient projection detects the nonzero identity at one.

Source: the actual zero-word completion characteristic. -/
theorem modSixCompletion_ne_zero :
    refinedWordCompletionMap Q Q (𝟙 Q) (𝟙 Q) 1 (by decide)
      (fun _ : Fin 1 => 0) (by intro i; simp) ≠ 0 := by
  have hQ : ¬ IsZero Q := by
    intro h
    have hx := congrArg (fun f : Q ⟶ Q => f.hom (1 : ZMod 6))
      (h.eq_of_src (𝟙 Q) 0)
    change (1 : ZMod 6) = 0 at hx
    exact (by decide : (1 : ZMod 6) ≠ 0) hx
  exact identityZeroWordCompletion_ne_zero Q Q (𝟙 Q) 1 (by decide) hQ

/-- **The concrete coefficient retains its original integral nonflatness.**
The same actual module used by the two scalar maps and quotient models satisfies
\[
 \neg\operatorname{Module.Flat}_{\mathbb Z}(\mathbb Z/6).
\]
This is the already published integral coefficient control.

Source: FiniteWordSixCoefficientObstructions.integral_mod_six_not_flat. -/
theorem modSix_not_flat : ¬ Module.Flat ℤ (ZMod 6) := by
  exact FiniteWordSixCoefficientObstructions.integral_mod_six_not_flat

/-- **The actual integral forward twofold refinement.** For the original
rank-one integer module `Z=ℤ`, identity endomorphism and zero word of length one,
\[
 I_Z:\operatorname{coker}\rho_1\longrightarrow\operatorname{coker}\rho_2.
\]
It is the same published forward norm construction on actual native quotients.

Source: refinementQuotientMap on the original integral module. -/
def integerForward :
    cokernel (finiteRelation Z Z (𝟙 Z) 1 (fun _ : Fin 1 => 0)) ⟶
      cokernel (finiteRelation Z Z (𝟙 Z) 2 (fun _ : Fin 2 => 0)) :=
  refinementQuotientMap Z Z (𝟙 Z) 1 (by decide) (fun _ : Fin 1 => 0) 2

/-- **The native integral quotient charts identify the forward norm with doubling.**
On the original rank-one integer module and actual twofold zero-word refinement,
\[
 E_1^{-1}I_ZE_2=2\,1_Z.
\]
All three maps are the actual original module and quotient maps.

Source: identityZeroWordForward_norm and normMap_identity_two. -/
theorem integerForward_normalized :
    (identityZeroWordQuotientIso Z Z 1).inv ≫ integerForward ≫
        (identityZeroWordQuotientIso Z Z 2).hom = (2 : ℕ) • 𝟙 Z := by
  simpa only [normMap_identity_two] using
    identityZeroWordForward_norm Z Z 1 (by decide) 2

private theorem integerTwo_not_surjective : ¬ Function.Surjective
    (((2 : ℕ) • (𝟙 Z)).hom) := by
  intro h
  obtain ⟨x, hx⟩ := h (1 : ℤ)
  change (2 : ℕ) • (x : ℤ) = (1 : ℤ) at hx
  rw [nsmul_eq_mul] at hx
  omega

/-- **The actual integral forward refinement is nonsurjective.** For the
original integer zero-word models and actual twofold refinement,
\[
 I_Z\quad\text{is not surjective}.
\]
Its original quotient normalization is doubling; the element one has no
preimage. The native quotient isomorphisms transport this actual witness.

Source: original quotient charts and the explicit integral doubling equation. -/
theorem integerForward_not_surjective : ¬ Function.Surjective integerForward.hom := by
  intro h
  apply integerTwo_not_surjective
  intro y
  let e₁ := (identityZeroWordQuotientIso Z Z 1).toLinearEquiv
  let e₂ := (identityZeroWordQuotientIso Z Z 2).toLinearEquiv
  obtain ⟨x, hx⟩ := h (e₂.symm y)
  refine ⟨e₁ x, ?_⟩
  rw [← integerForward_normalized]
  change e₂ (integerForward.hom (e₁.symm (e₁ x))) = y
  rw [LinearEquiv.symm_apply_apply, hx, LinearEquiv.apply_symm_apply]

/-- **The same integral refinement has an invertible reverse projection.**
For `Z=ℤ`, identity endomorphisms and the positive zero word repeated twice,
\[
 \operatorname{IsIso}(P_Z).
\]
This reverse projection is obtained by the actual quotient charts, rather than
by asserting an inverse to the nonsurjective forward norm.

Source: identityZeroWordProjection_isIso. -/
theorem integerReverse_isIso :
    IsIso (refinementQuotientProjection Z Z (𝟙 Z) (𝟙 Z) 1 (by decide)
      (fun _ : Fin 1 => 0) (by intro i; simp) 2) := by
  exact identityZeroWordProjection_isIso Z Z (𝟙 Z) 1 (by decide) 2

/-- **The actual integral completion map is nonzero.** For the identity
endomorphisms and positive zero word on the original rank-one integer module,
\[
 \widehat\pi:\mathbb Z\longrightarrow\lim Q_\bullet\quad\text{is nonzero}.
\]
The original stage-zero quotient chart detects the identity at one.

Source: identityZeroWordCompletion_ne_zero and the actual nonzero integral module. -/
theorem integerCompletion_ne_zero :
    refinedWordCompletionMap Z Z (𝟙 Z) (𝟙 Z) 1 (by decide)
      (fun _ : Fin 1 => 0) (by intro i; simp) ≠ 0 := by
  have hZ : ¬ IsZero Z := by
    intro h
    have hx := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) (h.eq_of_src (𝟙 Z) 0)
    change (1 : ℤ) = 0 at hx
    norm_num at hx
  exact identityZeroWordCompletion_ne_zero Z Z (𝟙 Z) 1 (by decide) hZ

end MathlibExtTest.PeriodRefinementProjectionControls
