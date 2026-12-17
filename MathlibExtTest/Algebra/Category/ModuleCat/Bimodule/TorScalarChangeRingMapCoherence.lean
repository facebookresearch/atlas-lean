/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.Bimodule.TorScalarChangeHeight
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Module.Opposite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Tor composition and height under nonflat residue restriction

Restriction along ℤ → ℤ/5 sends a free right-ℤ/5 module to a nonflat,
nonprojective integer module. The ring-change map has zero positive-degree
target because the target input is projective over ℤ/5.
The factorization ℤ→ℤ/25→ℤ/5 gives composition and height comparisons
before the terminal projective target.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MulOpposite
open ModuleCat.BalancedTensorRight ModuleCat.Bimodule.Tensor
open scoped TensorProduct

namespace MathlibExtTest.Bimodule.TorScalarChangeRingMapCoherence

abbrev F5 := ZMod 5
def reduction : ℤ →+* F5 := Int.castRingHom F5

local instance : Module ℤ F5 := AddCommGroup.toIntModule F5
local instance : SMulCommClass F5ᵐᵒᵖ ℤ F5 := Module.intModule_smulCommClass
local instance : SMulCommClass ℤ F5ᵐᵒᵖ F5 := SMulCommClass.symm _ _ _

local instance sourceCoefficientEnveloping : Module (ℤ ⊗[ℤ] F5ᵐᵒᵖ) F5 :=
  ModuleCat.Bimodule.RingChange.moduleOfActions ℤ F5 F5

abbrev sourceCoefficient : coefficientCategory.{0, 0, 0} ℤ F5 :=
  letI := ModuleCat.Bimodule.RingChange.moduleOfActions ℤ F5 F5
  ModuleCat.of (ℤ ⊗[ℤ] F5ᵐᵒᵖ) F5

local instance targetCoefficientEnveloping : Module (F5 ⊗[ℤ] F5ᵐᵒᵖ) F5 :=
  ModuleCat.Bimodule.RingChange.moduleOfActions F5 F5 F5

abbrev targetCoefficient : coefficientCategory.{0, 0, 0} F5 F5 :=
  letI := ModuleCat.Bimodule.RingChange.moduleOfActions F5 F5 F5
  ModuleCat.of (F5 ⊗[ℤ] F5ᵐᵒᵖ) F5

/-- **The semilinear identity of the ring-change coefficient.**

Let \(R_0=\mathbb Z\), \(R_1=\mathbb Z/25\), \(R_2=\mathbb Z/5\), and let
\(\sigma_{01},\sigma_{12},\sigma_{02}\) be the actual reduction maps, with
\(\sigma_{02}=\sigma_{12}\circ\sigma_{01}\). The outer coefficient ring is \(R_2\). Let
\(A_2\) be its regular right module, and let \(A_0,A_1\) be its native restrictions to
\(R_0,R_1\). The corresponding coefficient bimodules \(B_i\) have underlying group \(R_2\).

Use the enveloping-ring homomorphism induced by \(\sigma_{02}:\mathbb Z\to R_2\) and the
identity of the outer ring.

\[
f:B_0\longrightarrow B_2,\qquad f(x)=x,\qquad f(ax)=\sigma_{\mathrm{env}}(a)f(x).
\]

The underlying identity is an actual semilinear coefficient map for these scalar actions.

Source: derived here. -/
def coefficientIdentity :
    sourceCoefficient →ₛₗ[ModuleCat.Bimodule.RingChange.envelopingRingHom reduction
      (RingHom.id F5)] targetCoefficient := by
  refine ModuleCat.Bimodule.RingChange.ofSemilinearMap reduction (RingHom.id F5)
    sourceCoefficient targetCoefficient (AddMonoidHom.id F5) ?_ ?_
  · intro z x
    change (ModuleCat.Bimodule.RingChange.leftModule ℤ F5
        (ModuleCat.Bimodule.RingChange.ofActions ℤ F5 F5)).smul z x =
      (ModuleCat.Bimodule.RingChange.leftModule F5 F5
        (ModuleCat.Bimodule.RingChange.ofActions F5 F5 F5)).smul (reduction z) x
    rw [ModuleCat.Bimodule.RingChange.ofActions_leftModule ℤ F5 F5,
      ModuleCat.Bimodule.RingChange.ofActions_leftModule F5 F5 F5]
    exact (Int.cast_smul_eq_zsmul F5 z x).symm
  · intro s x
    change (ModuleCat.Bimodule.RingChange.rightModule ℤ F5
        (ModuleCat.Bimodule.RingChange.ofActions ℤ F5 F5)).smul s x =
      (ModuleCat.Bimodule.RingChange.rightModule F5 F5
        (ModuleCat.Bimodule.RingChange.ofActions F5 F5 F5)).smul ((RingHom.id F5).op s) x
    rw [ModuleCat.Bimodule.RingChange.ofActions_rightModule ℤ F5 F5,
      ModuleCat.Bimodule.RingChange.ofActions_rightModule F5 F5 F5]
    rfl

def coefficientMap : sourceCoefficient ⟶
    (ModuleCat.Bimodule.RingChange.restrictFunctor reduction (RingHom.id F5)).obj
      targetCoefficient :=
  ModuleCat.semilinearMapAddEquiv
    (ModuleCat.Bimodule.RingChange.envelopingRingHom reduction (RingHom.id F5))
    sourceCoefficient targetCoefficient coefficientIdentity

abbrev targetInput : ModuleCat.{0} F5ᵐᵒᵖ := ModuleCat.of F5ᵐᵒᵖ F5ᵐᵒᵖ
local instance sourceInputRestrictedModule : Module ℤᵐᵒᵖ F5ᵐᵒᵖ :=
  Module.compHom F5ᵐᵒᵖ reduction.op
local instance sourceInputRestrictedSMul : SMul ℤᵐᵒᵖ F5ᵐᵒᵖ :=
  sourceInputRestrictedModule.toSMul

abbrev sourceInput : ModuleCat.{0} ℤᵐᵒᵖ :=
  letI := Module.compHom F5ᵐᵒᵖ reduction.op
  ModuleCat.of ℤᵐᵒᵖ F5ᵐᵒᵖ

/-- **The regular residue-field input is projective.**

Let \(R_0=\mathbb Z\), \(R_1=\mathbb Z/25\), \(R_2=\mathbb Z/5\), and let
\(\sigma_{01},\sigma_{12},\sigma_{02}\) be the actual reduction maps, with
\(\sigma_{02}=\sigma_{12}\circ\sigma_{01}\). The outer coefficient ring is \(R_2\). Let
\(A_2\) be its regular right module, and let \(A_0,A_1\) be its native restrictions to
\(R_0,R_1\). The corresponding coefficient bimodules \(B_i\) have underlying group \(R_2\).

\[
A_2=R_2^{\mathrm{op}}\in\mathsf{Mod}_{R_2^{\mathrm{op}}}\quad\text{is projective}.
\]

The target is the actual free rank-one right module.

Source: derived here. -/
theorem targetInput_projective : Projective targetInput := by infer_instance

/-- **The restricted integer input is not flat.**

Let \(R_0=\mathbb Z\), \(R_1=\mathbb Z/25\), \(R_2=\mathbb Z/5\), and let
\(\sigma_{01},\sigma_{12},\sigma_{02}\) be the actual reduction maps, with
\(\sigma_{02}=\sigma_{12}\circ\sigma_{01}\). The outer coefficient ring is \(R_2\). Let
\(A_2\) be its regular right module, and let \(A_0,A_1\) be its native restrictions to
\(R_0,R_1\). The corresponding coefficient bimodules \(B_i\) have underlying group \(R_2\).

\[
A_0\in\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}\quad\text{is not flat}.
\]

Its actual nonzero five-torsion coefficient obstructs flatness over the integer ring.

Source: derived here. -/
theorem sourceInput_not_flat : ¬ Module.Flat ℤᵐᵒᵖ sourceInput := by
  intro hFlat
  letI : Module.Flat ℤᵐᵒᵖ sourceInput := hFlat
  letI : Module.IsTorsionFree ℤᵐᵒᵖ sourceInput := inferInstance
  have hFive : (5 : ℤᵐᵒᵖ) • (1 : sourceInput) = 0 := by
    change (reduction.op (5 : ℤᵐᵒᵖ)) * (1 : F5ᵐᵒᵖ) = 0
    apply MulOpposite.unop_injective
    change (1 : F5) * (5 : F5) = 0
    decide
  rcases (Module.isTorsionFree_iff_smul_eq_zero.mp
    (inferInstance : Module.IsTorsionFree ℤᵐᵒᵖ sourceInput)) (5 : ℤᵐᵒᵖ)
      (1 : sourceInput) hFive with hScalar | hElement
  · have h := congrArg MulOpposite.unop hScalar
    norm_num at h
  · exact (by decide : (1 : F5ᵐᵒᵖ) ≠ 0) hElement

/-- **The restricted integer input is not projective.**

Let \(R_0=\mathbb Z\), \(R_1=\mathbb Z/25\), \(R_2=\mathbb Z/5\), and let
\(\sigma_{01},\sigma_{12},\sigma_{02}\) be the actual reduction maps, with
\(\sigma_{02}=\sigma_{12}\circ\sigma_{01}\). The outer coefficient ring is \(R_2\). Let
\(A_2\) be its regular right module, and let \(A_0,A_1\) be its native restrictions to
\(R_0,R_1\). The corresponding coefficient bimodules \(B_i\) have underlying group \(R_2\).

\[
A_0\in\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}\quad\text{is not projective}.
\]

The same actual restricted input is nonflat, whereas a projective module is flat.

Source: derived here. -/
theorem sourceInput_not_projective : ¬ Projective sourceInput := by
  intro h
  letI : Projective sourceInput := h
  letI : Module ℤᵐᵒᵖ sourceInput := sourceInput.isModule
  letI : Module.Projective ℤᵐᵒᵖ sourceInput :=
    ModuleCat.projective_of_module_projective (P := sourceInput)
  exact sourceInput_not_flat (inferInstance : Module.Flat ℤᵐᵒᵖ sourceInput)

/-- **Integer restriction does not preserve projective objects.**

Let \(R_0=\mathbb Z\), \(R_1=\mathbb Z/25\), \(R_2=\mathbb Z/5\), and let
\(\sigma_{01},\sigma_{12},\sigma_{02}\) be the actual reduction maps, with
\(\sigma_{02}=\sigma_{12}\circ\sigma_{01}\). The outer coefficient ring is \(R_2\). Let
\(A_2\) be its regular right module, and let \(A_0,A_1\) be its native restrictions to
\(R_0,R_1\). The corresponding coefficient bimodules \(B_i\) have underlying group \(R_2\).

\[
\operatorname{Res}_{\sigma_{02}^{\mathrm{op}}} : \mathsf{Mod}_{R_2^{\mathrm{op}}}
\longrightarrow \mathsf{Mod}_{\mathbb Z^{\mathrm{op}}} \quad \text{does not preserve
projectives}.
\]

It sends the displayed projective target input to the displayed nonprojective original
input.

Source: derived here. -/
theorem restriction_does_not_preserve_projectives :
    ¬ (ModuleCat.restrictScalars.{0} reduction.op).PreservesProjectiveObjects := by
  intro h
  letI : (ModuleCat.restrictScalars.{0} reduction.op).PreservesProjectiveObjects := h
  letI : Projective targetInput := targetInput_projective
  exact sourceInput_not_projective
    (Functor.PreservesProjectiveObjects.projective_obj
      (F := ModuleCat.restrictScalars reduction.op) targetInput_projective)

/-- **The canonical positive-degree ring-change map is zero.**

Let \(R_0=\mathbb Z\), \(R_1=\mathbb Z/25\), \(R_2=\mathbb Z/5\), and let
\(\sigma_{01},\sigma_{12},\sigma_{02}\) be the actual reduction maps, with
\(\sigma_{02}=\sigma_{12}\circ\sigma_{01}\). The outer coefficient ring is \(R_2\). Let
\(A_2\) be its regular right module, and let \(A_0,A_1\) be its native restrictions to
\(R_0,R_1\). The corresponding coefficient bimodules \(B_i\) have underlying group \(R_2\).

Let \(n\in\mathbb N\), and use the actual coefficient identity and the native identity map
of the restricted input.


Here \(T_{i,n}^{0}=\operatorname{Tor}_n^{R_i}(A_i,B_i)\) denotes the actual Tor object in
output carrier height zero, for \(i=0,1,2\).
\[
\tau_{02 , n+1} : T_{0 , n+1}^{0} \longrightarrow \operatorname{Res}_{1_{R_2}}(T_{2 , n+1}^{0})
,  \qquad  \tau_{02 , n+1} = 0.
\]

The target Tor object is zero because its own input is projective; the ring restriction is
not assumed to preserve projectives.

Source: derived here. -/
theorem canonical_positive_ring_change_zero (n : ℕ) :
    torRingChangeMap ℤ F5 reduction (RingHom.id F5) sourceCoefficient targetCoefficient
      coefficientMap (n + 1) (A := sourceInput) (A' := targetInput) (𝟙 sourceInput) = 0 := by
  letI : Projective targetInput := targetInput_projective
  let G := (coefficientTensorObj F5 F5 targetCoefficient).obj
  have hZero : IsZero (((coefficientTorFunctor F5 F5 (n + 1)).obj targetCoefficient).obj
      targetInput) := Functor.isZero_leftDerived_obj_projective_succ G n targetInput
  have hTarget := (ModuleCat.restrictScalars (RingHom.id F5).op).map_isZero hZero
  exact hTarget.eq_of_tgt _ _

section IndependentWorlds

universe r r' s s' a a' b b' z

variable (R : Type r) (S : Type s) (R' : Type r') (S' : Type s')
  [Ring R] [Ring S] [Ring R'] [Ring S']

-- The exact output annotation admits scalar worlds unrelated to either carrier world.
example (φ : R →+* R') (ψ : S →+* S')
    (B : coefficientCategory.{r, s, b} R S)
    (B' : coefficientCategory.{r', s', b'} R' S')
    (f : B →ₛₗ[ModuleCat.Bimodule.RingChange.envelopingRingHom φ ψ] B')
    (A : ModuleCat.{a} Rᵐᵒᵖ) (A' : ModuleCat.{a'} R'ᵐᵒᵖ) (g : A →ₛₗ[φ.op] A') (n : ℕ) :
    (((torCoefficientFunctorAt.{max r' a' b' z, r, s, a, b} R S n).obj B).obj A).carrier
      →ₛₗ[ψ.op]
        (((torCoefficientFunctorAt.{max r a b z, r', s', a', b'} R' S' n).obj B').obj A').carrier :=
  torRingChangeSemilinearMapAt.{z, r, r', s, s', a, a', b, b'} R S φ ψ B B' f A A' g n

end IndependentWorlds


section ThreeRings

abbrev F25 := ZMod 25
def firstReduction : ℤ →+* F25 := Int.castRingHom F25
def secondReduction : F25 →+* F5 := ZMod.castHom (by norm_num : 5 ∣ 25) F5

theorem reduction_comp : secondReduction.comp firstReduction = reduction :=
  Subsingleton.elim _ _

local instance : Module F25 F5 := Module.compHom F5 secondReduction
local instance : SMulCommClass F25 F5ᵐᵒᵖ F5 := by
  refine ⟨?_⟩
  intro r s x
  change secondReduction r * (x * s.unop) = (secondReduction r * x) * s.unop
  exact (mul_assoc _ _ _).symm

local instance intermediateCoefficientEnveloping : Module (F25 ⊗[ℤ] F5ᵐᵒᵖ) F5 :=
  ModuleCat.Bimodule.RingChange.moduleOfActions F25 F5 F5

abbrev intermediateCoefficient : coefficientCategory.{0, 0, 0} F25 F5 :=
  letI := ModuleCat.Bimodule.RingChange.moduleOfActions F25 F5 F5
  ModuleCat.of (F25 ⊗[ℤ] F5ᵐᵒᵖ) F5

def firstCoefficientIdentity :
    sourceCoefficient →ₛₗ[ModuleCat.Bimodule.RingChange.envelopingRingHom
      firstReduction (RingHom.id F5)] intermediateCoefficient := by
  refine ModuleCat.Bimodule.RingChange.ofSemilinearMap firstReduction (RingHom.id F5)
    sourceCoefficient intermediateCoefficient (AddMonoidHom.id F5) ?_ ?_
  · intro z x
    change (ModuleCat.Bimodule.RingChange.leftModule ℤ F5
        (ModuleCat.Bimodule.RingChange.ofActions ℤ F5 F5)).smul z x =
      (ModuleCat.Bimodule.RingChange.leftModule F25 F5
        (ModuleCat.Bimodule.RingChange.ofActions F25 F5 F5)).smul (firstReduction z) x
    rw [ModuleCat.Bimodule.RingChange.ofActions_leftModule ℤ F5 F5,
      ModuleCat.Bimodule.RingChange.ofActions_leftModule F25 F5 F5]
    change z • x = secondReduction (firstReduction z) • x
    have h := congrArg (fun f : ℤ →+* F5 => f z) reduction_comp
    change secondReduction (firstReduction z) = reduction z at h
    rw [h]
    exact (Int.cast_smul_eq_zsmul F5 z x).symm
  · intro s x
    change (ModuleCat.Bimodule.RingChange.rightModule ℤ F5
        (ModuleCat.Bimodule.RingChange.ofActions ℤ F5 F5)).smul s x =
      (ModuleCat.Bimodule.RingChange.rightModule F25 F5
        (ModuleCat.Bimodule.RingChange.ofActions F25 F5 F5)).smul ((RingHom.id F5).op s) x
    rw [ModuleCat.Bimodule.RingChange.ofActions_rightModule ℤ F5 F5,
      ModuleCat.Bimodule.RingChange.ofActions_rightModule F25 F5 F5]
    rfl

def secondCoefficientIdentity :
    intermediateCoefficient →ₛₗ[ModuleCat.Bimodule.RingChange.envelopingRingHom
      secondReduction (RingHom.id F5)] targetCoefficient := by
  refine ModuleCat.Bimodule.RingChange.ofSemilinearMap secondReduction (RingHom.id F5)
    intermediateCoefficient targetCoefficient (AddMonoidHom.id F5) ?_ ?_
  · intro r x
    change (ModuleCat.Bimodule.RingChange.leftModule F25 F5
        (ModuleCat.Bimodule.RingChange.ofActions F25 F5 F5)).smul r x =
      (ModuleCat.Bimodule.RingChange.leftModule F5 F5
        (ModuleCat.Bimodule.RingChange.ofActions F5 F5 F5)).smul (secondReduction r) x
    rw [ModuleCat.Bimodule.RingChange.ofActions_leftModule F25 F5 F5,
      ModuleCat.Bimodule.RingChange.ofActions_leftModule F5 F5 F5]
    rfl
  · intro s x
    change (ModuleCat.Bimodule.RingChange.rightModule F25 F5
        (ModuleCat.Bimodule.RingChange.ofActions F25 F5 F5)).smul s x =
      (ModuleCat.Bimodule.RingChange.rightModule F5 F5
        (ModuleCat.Bimodule.RingChange.ofActions F5 F5 F5)).smul ((RingHom.id F5).op s) x
    rw [ModuleCat.Bimodule.RingChange.ofActions_rightModule F25 F5 F5,
      ModuleCat.Bimodule.RingChange.ofActions_rightModule F5 F5 F5]
    rfl

local instance intermediateInputRestrictedModule : Module F25ᵐᵒᵖ F5ᵐᵒᵖ :=
  Module.compHom F5ᵐᵒᵖ secondReduction.op
local instance intermediateInputRestrictedSMul : SMul F25ᵐᵒᵖ F5ᵐᵒᵖ :=
  intermediateInputRestrictedModule.toSMul

abbrev intermediateInput : ModuleCat.{0} F25ᵐᵒᵖ :=
  letI := Module.compHom F5ᵐᵒᵖ secondReduction.op
  ModuleCat.of F25ᵐᵒᵖ F5ᵐᵒᵖ

def firstInputIdentity : sourceInput →ₛₗ[firstReduction.op] intermediateInput where
  toFun := id
  map_add' _ _ := rfl
  map_smul' r x := by
    change reduction.op r * x = secondReduction.op (firstReduction.op r) * x
    have h := congrArg (fun f : ℤ →+* F5 => f.op r) reduction_comp
    change secondReduction.op (firstReduction.op r) = reduction.op r at h
    rw [h]

def secondInputIdentity : intermediateInput →ₛₗ[secondReduction.op] targetInput where
  toFun := id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def compositeCoefficientIdentity :=
  composeCoefficientSemilinear ℤ F5 firstReduction (RingHom.id F5)
    secondReduction (RingHom.id F5) sourceCoefficient intermediateCoefficient targetCoefficient
    firstCoefficientIdentity secondCoefficientIdentity

def compositeInputIdentity :=
  composeInputSemilinear ℤ firstReduction secondReduction sourceInput intermediateInput
    targetInput firstInputIdentity secondInputIdentity

end ThreeRings

section WorkingWorlds


abbrev sourceTorAt.{h} (n : ℕ) : ModuleCat.{h} F5ᵐᵒᵖ :=
  ((torCoefficientFunctorAt.{h, 0, 0, 0, 0} ℤ F5 n).obj sourceCoefficient).obj sourceInput
abbrev intermediateTorAt.{h} (n : ℕ) : ModuleCat.{h} F5ᵐᵒᵖ :=
  ((torCoefficientFunctorAt.{h, 0, 0, 0, 0} F25 F5 n).obj intermediateCoefficient).obj
    intermediateInput
abbrev targetTorAt.{h} (n : ℕ) : ModuleCat.{h} F5ᵐᵒᵖ :=
  ((torCoefficientFunctorAt.{h, 0, 0, 0, 0} F5 F5 n).obj targetCoefficient).obj targetInput

def firstMapAt.{h} (n : ℕ) :=
  torRingChangeMapAt.{h, 0, 0, 0, 0, 0, 0, 0, 0} ℤ F5
    firstReduction (RingHom.id F5) sourceCoefficient intermediateCoefficient
    firstCoefficientIdentity sourceInput intermediateInput firstInputIdentity n

def secondMapAt.{h} (n : ℕ) :=
  torRingChangeMapAt.{h, 0, 0, 0, 0, 0, 0, 0, 0} F25 F5
    secondReduction (RingHom.id F5) intermediateCoefficient targetCoefficient
    secondCoefficientIdentity intermediateInput targetInput secondInputIdentity n

def compositeMapAt.{h} (n : ℕ) :=
  torRingChangeMapAt.{h, 0, 0, 0, 0, 0, 0, 0, 0} ℤ F5
    (secondReduction.comp firstReduction) ((RingHom.id F5).comp (RingHom.id F5))
    sourceCoefficient targetCoefficient compositeCoefficientIdentity sourceInput targetInput
    compositeInputIdentity n

def twoStepMapAt.{h} (n : ℕ) :
    sourceTorAt.{h} n ⟶
      (ModuleCat.restrictScalars ((RingHom.id F5).comp (RingHom.id F5)).op).obj
        (targetTorAt.{h} n) :=
  firstMapAt.{h} n ≫ (ModuleCat.restrictScalars (RingHom.id F5).op).map
    (secondMapAt.{h} n) ≫
    (ModuleCat.restrictScalarsComp' (RingHom.id F5).op (RingHom.id F5).op
      ((RingHom.id F5).comp (RingHom.id F5)).op (by ext s; rfl)).inv.app (targetTorAt.{h} n)

/-- **The actual two-step Tor map equals the composite ring-change map.**

Let \(R_0=\mathbb Z\), \(R_1=\mathbb Z/25\), \(R_2=\mathbb Z/5\), and let
\(\sigma_{01},\sigma_{12},\sigma_{02}\) be the actual reduction maps, with
\(\sigma_{02}=\sigma_{12}\circ\sigma_{01}\). The outer coefficient ring is \(R_2\). Let
\(A_2\) be its regular right module, and let \(A_0,A_1\) be its native restrictions to
\(R_0,R_1\). The corresponding coefficient bimodules \(B_i\) have underlying group \(R_2\).
Write \(T_{i,n}^h=\operatorname{Tor}_n^{R_i}(A_i,B_i)\) in the actual working carrier height
\(h\); all original module and coefficient carriers here are in universe zero.

Let \(n\in\mathbb N\). Use the actual maps through \(R_1\), with their native
restriction-of-scalars and coefficient-composition charts.

\[
\tau_{\mathrm{two} , n}^{h} = \tau_{\mathrm{comp} , n}^{h} : T_{0 , n}^{h} \longrightarrow
\operatorname{Res}_{1_{R_2} \circ 1_{R_2}}(T_{2 , n}^{h}).
\]

The identity compares the same nonprojective original integer input under the two genuine
ring-change constructions.

Source: derived here. -/
theorem two_step_equals_composite.{h} (n : ℕ) :
    twoStepMapAt.{h} n = compositeMapAt.{h} n := by
  exact torRingChangeMapAt_comp.{h, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    ℤ F5 firstReduction (RingHom.id F5) secondReduction (RingHom.id F5)
    sourceCoefficient intermediateCoefficient targetCoefficient firstCoefficientIdentity
    secondCoefficientIdentity sourceInput intermediateInput targetInput firstInputIdentity
    secondInputIdentity n

def sourceHeightIso.{h, q} (n : ℕ) :=
  coefficientTorHeightIsoAt.{q, h, 0, 0, 0, 0} ℤ F5 sourceCoefficient n
def intermediateHeightIso.{h, q} (n : ℕ) :=
  coefficientTorHeightIsoAt.{q, h, 0, 0, 0, 0} F25 F5 intermediateCoefficient n
def targetHeightIso.{h, q} (n : ℕ) :=
  coefficientTorHeightIsoAt.{q, h, 0, 0, 0, 0} F5 F5 targetCoefficient n

/-- **The first ring-change map commutes with carrier height.**

Let \(R_0=\mathbb Z\), \(R_1=\mathbb Z/25\), \(R_2=\mathbb Z/5\), and let
\(\sigma_{01},\sigma_{12},\sigma_{02}\) be the actual reduction maps, with
\(\sigma_{02}=\sigma_{12}\circ\sigma_{01}\). The outer coefficient ring is \(R_2\). Let
\(A_2\) be its regular right module, and let \(A_0,A_1\) be its native restrictions to
\(R_0,R_1\). The corresponding coefficient bimodules \(B_i\) have underlying group \(R_2\).
Write \(T_{i,n}^h=\operatorname{Tor}_n^{R_i}(A_i,B_i)\) in the actual working carrier height
\(h\); all original module and coefficient carriers here are in universe zero.

Let \(n\in\mathbb N\), \(H=\max(h,q)\), and
\(a_n^h:T_{0,n}^h\to\operatorname{Res}_{1_{R_2}}T_{1,n}^h\) be the first map. Let
\(H_0^{-1}\) be the source Tor height chart and \(\Gamma_1\) the actual restricted target
height chart followed by the native restriction/lift chart.


Here \(U_q:\mathsf{Mod}_{R_2^{\mathrm{op}}}^{h}\to\mathsf{Mod}_{R_2^{\mathrm{op}}}^{H}\),
with \(H=\max(h,q)\), is the native carrier lift. The inverse source height chart and the
target restriction/lift chart are the actual native comparisons.
\[
\Gamma_1\circ a_n^H=U_q(a_n^h)\circ H_0^{-1}.
\]

This checks height before the final projective-target vanishing, without
projective-preservation hypotheses on either ring restriction.

Source: derived here. -/
theorem first_map_height.{h, q} (n : ℕ) :
    firstMapAt.{max h q} n ≫
        (ModuleCat.restrictScalars (RingHom.id F5).op).map
          ((intermediateHeightIso.{h, q} n).inv.app intermediateInput) ≫
        (ModuleCat.uliftRestrictionIso.{q, h, 0, 0} (RingHom.id F5).op).inv.app
          (intermediateTorAt.{h} n) =
      (sourceHeightIso.{h, q} n).inv.app sourceInput ≫
        (ModuleCat.uliftFunctor.{max h q, h} F5ᵐᵒᵖ).map (firstMapAt.{h} n) := by
  exact torRingChangeMapAt_height_inverse.{q, h, 0, 0, 0, 0, 0, 0, 0, 0} ℤ F5
    firstReduction (RingHom.id F5) sourceCoefficient intermediateCoefficient
    firstCoefficientIdentity sourceInput intermediateInput firstInputIdentity n

/-- **The two-step Tor map commutes with carrier height.**

Let \(R_0=\mathbb Z\), \(R_1=\mathbb Z/25\), \(R_2=\mathbb Z/5\), and let
\(\sigma_{01},\sigma_{12},\sigma_{02}\) be the actual reduction maps, with
\(\sigma_{02}=\sigma_{12}\circ\sigma_{01}\). The outer coefficient ring is \(R_2\). Let
\(A_2\) be its regular right module, and let \(A_0,A_1\) be its native restrictions to
\(R_0,R_1\). The corresponding coefficient bimodules \(B_i\) have underlying group \(R_2\).
Write \(T_{i,n}^h=\operatorname{Tor}_n^{R_i}(A_i,B_i)\) in the actual working carrier height
\(h\); all original module and coefficient carriers here are in universe zero.

Let \(n\in\mathbb N\), \(H=\max(h,q)\), and let \(H_0^{-1}\) and \(\Gamma_2\) be the actual
source and composed-restriction target height charts.


Here \(U_q:\mathsf{Mod}_{R_2^{\mathrm{op}}}^{h}\to\mathsf{Mod}_{R_2^{\mathrm{op}}}^{H}\),
with \(H=\max(h,q)\), is the native carrier lift. The target uses the actual two-step
restriction chart.
\[
\Gamma_2\circ\tau_{\mathrm{two},n}^{H}=U_q(\tau_{\mathrm{two},n}^{h})\circ H_0^{-1}.
\]

The identity retains the original carriers and the native two-step ring-change map.

Source: derived here. -/
theorem two_step_height.{h, q} (n : ℕ) :
    twoStepMapAt.{max h q} n ≫
        (ModuleCat.restrictScalars ((RingHom.id F5).comp (RingHom.id F5)).op).map
          ((targetHeightIso.{h, q} n).inv.app targetInput) ≫
        (ModuleCat.uliftRestrictionIso.{q, h, 0, 0}
          ((RingHom.id F5).comp (RingHom.id F5)).op).inv.app (targetTorAt.{h} n) =
      (sourceHeightIso.{h, q} n).inv.app sourceInput ≫
        (ModuleCat.uliftFunctor.{max h q, h} F5ᵐᵒᵖ).map (twoStepMapAt.{h} n) := by
  rw [two_step_equals_composite, two_step_equals_composite]
  exact torRingChangeMapAt_height_inverse.{q, h, 0, 0, 0, 0, 0, 0, 0, 0} ℤ F5
    (secondReduction.comp firstReduction) ((RingHom.id F5).comp (RingHom.id F5))
    sourceCoefficient targetCoefficient compositeCoefficientIdentity sourceInput targetInput
    compositeInputIdentity n

/-- **The actual positive-degree two-step Tor map vanishes.**

Let \(R_0=\mathbb Z\), \(R_1=\mathbb Z/25\), \(R_2=\mathbb Z/5\), and let
\(\sigma_{01},\sigma_{12},\sigma_{02}\) be the actual reduction maps, with
\(\sigma_{02}=\sigma_{12}\circ\sigma_{01}\). The outer coefficient ring is \(R_2\). Let
\(A_2\) be its regular right module, and let \(A_0,A_1\) be its native restrictions to
\(R_0,R_1\). The corresponding coefficient bimodules \(B_i\) have underlying group \(R_2\).
Write \(T_{i,n}^h=\operatorname{Tor}_n^{R_i}(A_i,B_i)\) in the actual working carrier height
\(h\); all original module and coefficient carriers here are in universe zero.

Let \(n\in\mathbb N\); use the working output carrier at height \(h\).

\[
\tau_{\mathrm{two} , n+1}^{h} = 0 : T_{0 , n+1}^{h} \longrightarrow \operatorname{Res}_{1_{R_2}
\circ 1_{R_2}}(T_{2 , n+1}^{h}).
\]

The final input is genuinely free over its own ring, while the original integer input
remains nonflat and nonprojective.

Source: derived here. -/
theorem two_step_positive_zero.{h} (n : ℕ) :
    twoStepMapAt.{h} (n + 1) = 0 := by
  letI : Projective targetInput := targetInput_projective
  letI : (ModuleCat.uliftFunctor.{h, 0} F5ᵐᵒᵖ).PreservesProjectiveObjects := inferInstance
  let A := (ModuleCat.uliftFunctor.{h, 0} F5ᵐᵒᵖ).obj targetInput
  let B := (ModuleCat.uliftFunctor.{h, 0} (F5 ⊗[ℤ] F5ᵐᵒᵖ)).obj targetCoefficient
  letI : Projective A :=
    Functor.PreservesProjectiveObjects.projective_obj
      (F := ModuleCat.uliftFunctor.{h, 0} F5ᵐᵒᵖ) targetInput_projective
  let G := (coefficientTensorObj F5 F5 B).obj
  have hZero : IsZero (targetTorAt.{h} (n + 1)) :=
    Functor.isZero_leftDerived_obj_projective_succ G n A
  have hTarget :=
    (ModuleCat.restrictScalars ((RingHom.id F5).comp (RingHom.id F5)).op).map_isZero hZero
  rw [two_step_equals_composite]
  exact hTarget.eq_of_tgt _ _

end WorkingWorlds

end MathlibExtTest.Bimodule.TorScalarChangeRingMapCoherence
