/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceConstantReaders
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceCoefficientNaturality
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Data.ZMod.Basic

/-!
# Nonmonic mod-four coefficient on actual sparse Roos readers

The native constant mod-four tower gives the same degree-zero and finite-defect
readers as the integer client. Scalar two sends the finite-defect unit value to
zero, while the selected unit remains nonzero. The coefficient is genuinely
nonmonic, witnessed by the distinct original elements two and zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Limits.SequentialSubsequence

namespace MathlibExtTest.SequentialSubsequenceModFour

/-- **Original mod-four coefficient object.**
$M=\mathbb Z/4\mathbb Z$ is the native additive-group object.

Source: derived here.
-/
abbrev M : AddCommGrpCat := AddCommGrpCat.of (ZMod 4)

/-- **Original constant mod-four inverse tower.**
$T:\mathbb N^{\mathrm{op}}\to\operatorname{AddCommGrpCat}$ has object $M$
at every stage and identity bonding maps.

Source: derived here.
-/
abbrev T : ℕᵒᵖ ⥤ AddCommGrpCat := (Functor.const ℕᵒᵖ).obj M

/-- **Even stage selection.**
$r(n)=2n$ selects the even stages of the same original tower.

Source: derived here.
-/
def r (n : ℕ) : ℕ := 2 * n

/-- **Monotonicity of even stage selection.**
For $n\le m$, $r(n)\le r(m)$; repeated-stage assumptions are not introduced.

Source: derived here.
-/
theorem hr : Monotone r := by
  intro n m h
  exact Nat.mul_le_mul_left 2 h

/-- **Actual scalar-two endomorphism.**
$\tau_2:M\to M$ is $2\,\mathrm{id}_M$, so $\tau_2(x)=2x$.

Source: derived here.
-/
def scalarTwo : M ⟶ M := (2 : ℕ) • 𝟙 M

/-- **Scalar-two tower coefficient.**
$\alpha:T\Rightarrow T$ has original component $\tau_2$ at every stage.
Identity bonding maps give its naturality square.

Source: derived here.
-/
def coefficient : T ⟶ T where
  app _ := scalarTwo
  naturality _ _ _ := by
    simp only [T, Functor.const_obj_map, Category.id_comp, Category.comp_id]

/-- **Original selected mod-four unit reader.**
$u_R:M\to M$ is $\Delta_M;R_r;\pi_0$ for the original constant tower $T$.

Source: derived here.
-/
def selectedReader : M ⟶ M :=
  constantDiagonal M ≫ productRestriction hr.functor.op T ≫
    Pi.π (fun n : ℕ => (hr.functor.op ⋙ T).obj (op n)) 0

/-- **Original finite-defect mod-four unit reader.**
$u_Q:M\to M$ is $\Delta_M;Q_r;\pi_0$ for the same original tower and index.

Source: derived here.
-/
def defectReader : M ⟶ M :=
  constantDiagonal M ≫ defectRestriction r hr T ≫
    Pi.π (fun n : ℕ => (hr.functor.op ⋙ T).obj (op n)) 0

/-- **Selected mod-four unit reader is the identity.**
For $M,T,r$ as defined here, $u_R=\mathrm{id}_M$.

Source: derived here.
-/
theorem selectedReader_eq : selectedReader = 𝟙 M :=
  constantDiagonal_productRestriction r hr M 0

/-- **Finite-defect mod-four reader is scalar two.**
For the same actual maps, $u_Q=2\,\mathrm{id}_M=\tau_2$.

Source: derived here.
-/
theorem defectReader_eq : defectReader = scalarTwo := by
  simpa only [r, Nat.mul_zero, Nat.mul_one, Nat.sub_zero] using
    constantDiagonal_defectRestriction r hr M 0

/-- **Selected original unit remains one.**
$u_R(1)=1$ in $\mathbb Z/4\mathbb Z$.

Source: derived here.
-/
theorem selectedReader_value : selectedReader (1 : ZMod 4) = 1 := by
  simpa only [AddCommGrpCat.id_apply] using
    congrArg (fun f => f (1 : ZMod 4)) selectedReader_eq

/-- **Finite-defect original unit is two.**
$u_Q(1)=2$ in $\mathbb Z/4\mathbb Z$.

Source: derived here.
-/
theorem defectReader_value : defectReader (1 : ZMod 4) = 2 := by
  simpa only [defectReader_eq, scalarTwo] using (by decide : (2 : ℕ) • (1 : ZMod 4) = 2)

/-- **The actual mod-four sparse maps are distinct.**
$Q_r\ne R_r$ for $T$, since their actual original unit readers are $2$ and $1$.

Source: derived here.
-/
theorem defect_ne_selection : defectRestriction r hr T ≠ productRestriction hr.functor.op T := by
  intro h
  have hh := congrArg (fun f =>
    (constantDiagonal M ≫ f ≫ Pi.π (fun n : ℕ => (hr.functor.op ⋙ T).obj (op n)) 0)
      (1 : ZMod 4)) h
  change defectReader (1 : ZMod 4) = selectedReader (1 : ZMod 4) at hh
  rw [defectReader_value, selectedReader_value] at hh
  exact (by decide : (2 : ZMod 4) ≠ 1) hh

/-- **Scalar two kills the finite-defect unit.**
$(u_Q;\tau_2)(1)=0$ in $M$, because the actual defect reader has value $2$.

Source: derived here.
-/
theorem defect_scalarTwo_value : (defectReader ≫ scalarTwo) (1 : ZMod 4) = 0 := by
  simpa only [AddCommGrpCat.comp_apply, defectReader_value, scalarTwo] using
    (by decide : (2 : ℕ) • (2 : ZMod 4) = 0)

/-- **Scalar two preserves a nonzero selected unit.**
$(u_R;\tau_2)(1)=2\ne0$ in $M$; the selected reader is the actual identity.

Source: derived here.
-/
theorem selected_scalarTwo_nonzero : (selectedReader ≫ scalarTwo) (1 : ZMod 4) ≠ 0 := by
  simpa only [AddCommGrpCat.comp_apply, selectedReader_value, scalarTwo] using
    (by decide : (2 : ℕ) • (1 : ZMod 4) ≠ 0)

/-- **Scalar two is genuinely nonmonic.**
The original elements $2\ne0$ of $M$ satisfy $\tau_2(2)=\tau_2(0)=0$.
Native additive-group monicity therefore fails for the actual coefficient.

Source: derived here.
-/
theorem scalarTwo_not_mono : ¬ Mono scalarTwo := by
  intro h
  have hi := (AddCommGrpCat.mono_iff_injective scalarTwo).mp h
  have he : scalarTwo (2 : ZMod 4) = scalarTwo (0 : ZMod 4) := by
    change (2 : ℕ) • (2 : ZMod 4) = (2 : ℕ) • (0 : ZMod 4)
    decide
  exact (by decide : (2 : ZMod 4) ≠ 0) (hi he)

/-- **Nonmonic coefficient commutes with the finite-defect map.**
For the actual $\alpha:T\Rightarrow T$ with components $\tau_2$,
$P(\alpha);Q_r=Q_r;P(r\alpha)$ on the original products.
The theorem uses arbitrary coefficient naturality and does not add monicity.

Source: derived here.
-/
theorem coefficient_defect_square :
    sequentialProductMap coefficient ≫ defectRestriction r hr T =
      defectRestriction r hr T ≫
        sequentialProductMap (Functor.whiskerLeft hr.functor.op coefficient) :=
  defectRestriction_naturality r hr coefficient

end MathlibExtTest.SequentialSubsequenceModFour
