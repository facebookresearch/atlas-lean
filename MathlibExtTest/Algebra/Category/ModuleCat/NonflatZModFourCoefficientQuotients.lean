/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveCoefficientOperators
public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveCoefficientClassHom
public import MathlibExt.CategoryTheory.FunctorFamily.FiniteProjectiveCoefficientQuotientProfiles
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Actual nonflat ℤ/4 tensor coefficients and quotient-operator kernels

The coefficient module is ℤ/4 over ℤ. Its nonzero identity is killed by
four, so it is genuinely nonflat over the integers. The coefficient functor
is the native functor tensoring on the right by this module; native monoidal
preadditivity supplies its actual additivity.

Multiplication by two is an actual natural coefficient transformation. Its
finite-projective quotient class is nonzero, detected on the regular integer
module by the tensor unitor and the original element one of ℤ/4. Its square
vanishes on every source module. Postcomposition on the coefficient quotient
therefore has a nonzero actual kernel class and fails injectivity. The native
cokernel chart retains the real global operator range and vanishing kernel.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.FunctorFamily
open MathlibExt.FiniteProjectiveCoefficientQuotient

namespace MathlibExtTest.NonflatZModFourCoefficientQuotients

/-- **The original torsion coefficient module.**
The coefficient is \(A=\mathbb Z/4\), with its native integer module structure.

Source: derived here. -/
abbrev A := ZMod 4

/-- **The coefficient is genuinely nonflat over the integers.**
One has \(\neg\operatorname{Flat}_{\mathbb Z}(A)\).

**Context.** Four is nonzero in \(\mathbb Z\) and kills the actual
nonzero element one of \(A\). Native flat-to-torsion-free transport yields
the contradiction, rather than taking nonflatness as a premise.

Source: derived here. -/
theorem coefficient_not_flat : ¬ Module.Flat ℤ A := by
  intro hflat
  letI : Module.Flat ℤ A := hflat
  have hkill : (4 : ℤ) • (1 : A) = 0 := by decide
  rcases smul_eq_zero.mp hkill with h4 | h1
  · norm_num at h4
  · exact one_ne_zero h1

/-- **The actual native tensor coefficient functor.**
The functor is \(T(M)=M\otimes_{\mathbb Z}A\), tensoring on the right
by the original module \(A\).

**Context.** The functor and its additivity are the native module-category
monoidal ones, with no duplicate tensor factory or flatness premise.

Source: derived here. -/
abbrev T : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ := tensorRight (ModuleCat.of ℤ A)

/-- **The original coefficient scalar two.**
The natural transformation is \(\sigma_2=2\,1_T\), with native natural
scalar action on the preadditive coefficient hom group.

Source: derived here. -/
abbrev scalarTwo : T ⟶ T := (2 : ℕ) • 𝟙 T

/-- **The original coefficient scalar four.**
The natural transformation is \(\sigma_4=4\,1_T\) on the same native functor.

Source: derived here. -/
abbrev scalarFour : T ⟶ T := (4 : ℕ) • 𝟙 T

/-- **Four kills every original tensor coefficient object.**
For every integer module \(M\) and \(z\in M\otimes_{\mathbb Z}A\),
one has \(4z=0\).

**Context.** Native tensor induction uses the actual right factor
\(A=\mathbb Z/4\), with no finite-generation, projectivity, or flatness
restriction on the source module \(M\).

Source: derived here. -/
theorem four_nsmul_tensor (M : ModuleCat.{0} ℤ) (z : M ⊗[ℤ] A) :
    (4 : ℕ) • z = 0 := by
  refine TensorProduct.inductionOn z ?_ ?_
  · intro x y
    have hy : (4 : ℕ) • y = 0 := by norm_num [nsmul_eq_mul]
    have h := ((TensorProduct.mk ℤ M A x).map_nsmul 4 y).symm
    simpa only [hy, TensorProduct.tmul_zero] using h
  · intro x y hx hy
    rw [nsmul_add, hx, hy, add_zero]

/-- **Scalar four is zero as an actual natural coefficient transformation.**
The equation \(\sigma_4=0\) holds on all integer modules.

**Context.** The original native tensor coefficient components are
killed by four; native natural-transformation extensionality proves the equation.

Source: derived here. -/
theorem scalarFour_zero : scalarFour = 0 := by
  apply NatTrans.ext'
  funext M
  ext z
  change (4 : ℕ) • z = 0
  exact four_nsmul_tensor M z

/-- **The regular coefficient module detects actual scalar two.**
The component \((\sigma_2)_{\mathbb Z}\) is nonzero.

**Context.** The element \(1\otimes1\in\mathbb Z\otimes A\) is sent
to twice itself. The native tensor unitor reads this as the actual nonzero
element two of \(\mathbb Z/4\); no abstract nonzero witness is assumed.

Source: derived here. -/
theorem scalarTwo_regular_nonzero : scalarTwo.app (ModuleCat.of ℤ ℤ) ≠ 0 := by
  intro h
  let z : ℤ ⊗[ℤ] A := (1 : ℤ) ⊗ₜ[ℤ] (1 : A)
  have hz := congrArg (fun f : T.obj (ModuleCat.of ℤ ℤ) ⟶ T.obj (ModuleCat.of ℤ ℤ) => f z) h
  change (2 : ℕ) • z = 0 at hz
  have hi := congrArg (TensorProduct.lid ℤ A) hz
  have hn : (2 : ℕ) • (1 : A) = 0 := by
    simpa only [map_nsmul, TensorProduct.lid_tmul, one_smul,
      map_zero] using hi
  norm_num [nsmul_eq_mul] at hn

/-- **The actual finite-projective coefficient class of scalar two is nonzero.**
One has \([\sigma_2]\ne0\) in \(Q(T,T)\).

**Context.** The regular integer module is an actual finite projective
source witness. The quotient zero criterion recovers its original nonzero component.

Source: derived here. -/
theorem scalarTwo_class_nonzero : classProjection T T scalarTwo ≠ 0 := by
  intro h
  exact scalarTwo_regular_nonzero
    ((classProjection_eq_zero_iff T T scalarTwo).mp h (ModuleCat.of ℤ ℤ)
      inferInstance inferInstance)

/-- **The actual original coefficient square vanishes.**
The transformation satisfies \(\sigma_2\gg\sigma_2=0\).

**Context.** Native preadditive composition turns the two natural scalar
factors into scalar four, which is already proved zero on all source modules.

Source: derived here. -/
theorem scalarTwo_square_zero : scalarTwo ≫ scalarTwo = 0 := by
  change ((2 : ℕ) • 𝟙 T) ≫ ((2 : ℕ) • 𝟙 T) = 0
  rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, nsmul_smul]
  exact scalarFour_zero

/-- **The quotient coefficient endomorphism is the actual postcomposition map.**
The operator is \(P:Q(T,T)\to Q(T,T)\), \([\alpha]\mapsto[\alpha\sigma_2]\).

**Context.** The source class module is the native quotient by actual
finite-projective coefficient vanishing; no expected kernel or operator is assumed.

Source: derived here. -/
abbrev operator : Class T T →ₗ[ℤ] Class T T := postcomp scalarTwo

/-- **The original nonzero coefficient class lies in the actual operator kernel.**
The class \([\sigma_2]\) is nonzero and satisfies \(P([\sigma_2])=0\).

**Context.** The actual coefficient square is zero, and the quotient
postcomposition reader retains that original ordered composite.

Source: derived here. -/
theorem actual_nonzero_kernel_class :
    classProjection T T scalarTwo ≠ 0 ∧ operator (classProjection T T scalarTwo) = 0 := by
  refine ⟨scalarTwo_class_nonzero, ?_⟩
  rw [postcomp_classProjection, scalarTwo_square_zero, map_zero]

/-- **The actual quotient operator fails injectivity.**
The map \(P\) is not injective, witnessed by \([\sigma_2]\ne0\) in its kernel.

**Context.** Both elements and their operator images are actual native
quotient classes; no failure-profile premise is supplied.

Source: derived here. -/
theorem operator_not_injective : ¬ Function.Injective operator := by
  intro hinj
  apply actual_nonzero_kernel_class.1
  apply hinj
  rw [actual_nonzero_kernel_class.2, map_zero]

/-- **The actual quotient coefficient operator has zero square.**
For every \(q\in Q(T,T)\), one has \(P(P(q))=0\).

**Context.** The native quotient projection is surjective; the original
coefficient composition and square-zero equation prove the result on representatives.

Source: derived here. -/
theorem operator_square_zero (q : Class T T) : operator (operator q) = 0 := by
  obtain ⟨α, rfl⟩ := (vanishingKernel T T).mkQ_surjective q
  rw [postcomp_classProjection, postcomp_classProjection, Category.assoc,
    scalarTwo_square_zero, comp_zero, map_zero]

/-- **The actual operator cokernel retains its native sum-quotient chart.**
Its chart is
\(Q(T,T)/\operatorname{range}P\cong\operatorname{Nat}(T,T)/
(K(T,T)+\operatorname{range}(-\gg\sigma_2))\).

**Context.** The previously constructed native third-isomorphism chart
uses the actual global coefficient range, preserving all original source modules.

Source: derived here. -/
abbrev actual_cokernel_chart := postcompCokernelChart T T scalarTwo

/-- **The actual coefficient power family uses ordered composition.**
The family is \(p_0=1_T\), \(p_{n+1}=p_n\gg\sigma_2\).

**Context.** Each term is an actual natural transformation of the native
tensor coefficient functor, rather than a piecewise zero replacement family.

Source: derived here. -/
def coefficientPower : ℕ → (T ⟶ T)
  | 0 => 𝟙 T
  | n + 1 => coefficientPower n ≫ scalarTwo

/-- **The first actual power is the original scalar-two coefficient.**
The equality is \(p_1=\sigma_2\), with the original native coefficient map.

Source: derived here. -/
theorem coefficientPower_one : coefficientPower 1 = scalarTwo := Category.id_comp _

/-- **Every actual power above one is zero.**
For every \(n\), the original natural transformation satisfies \(p_{n+2}=0\).

**Context.** The actual square-zero coefficient equation and the native
composition recurrence prove all higher vanishings, with no upper-bound premise.

Source: derived here. -/
theorem coefficientPower_add_two_zero (n : ℕ) : coefficientPower (n + 2) = 0 := by
  induction n with
  | zero =>
      change (𝟙 T ≫ scalarTwo) ≫ scalarTwo = 0
      rw [Category.id_comp, scalarTwo_square_zero]
  | succ n ih =>
      change coefficientPower (n + 2) ≫ scalarTwo = 0
      rw [ih, zero_comp]

/-- **The actual power-zero class is nonzero.**
One has \([p_0]=[1_T]\ne0\), earned from the original nonzero class
\([\sigma_2]\) and integer-linear quotient projection.

**Context.** If the identity class were zero, its actual scalar-two
multiple would be zero; no additional nonzero witness is assumed.

Source: derived here. -/
theorem coefficientPower_zero_class_nonzero : classProjection T T (coefficientPower 0) ≠ 0 := by
  intro h
  apply scalarTwo_class_nonzero
  change classProjection T T ((2 : ℕ) • 𝟙 T) = 0
  rw [map_nsmul, h, nsmul_zero]

local instance constantFamilyAdditive : ∀ n : ℕ, ((fun _ : ℕ => T) n).Additive :=
  fun _ => inferInstance

/-- **The actual coefficient-power support has both earned boundary indices.**
The existing finite-projective support of \((p_n)\) is exactly \(\{0,1\}\).

**Context.** Identity and scalar-two classes are nonzero, while the
actual higher powers vanish by the composition recurrence. The existing
support retains its finite-projective module witnesses.

Source: derived here. -/
theorem actual_coefficientPower_support :
    CategoryTheory.FunctorFamily.finiteProjectiveCoefficientNonzeroSupport
      (fun _ : ℕ => T) (fun _ : ℕ => T) coefficientPower = {0, 1} := by
  rw [finiteProjectiveSupport_eq_nonzero_classes]
  apply Set.ext
  intro n
  cases n with
  | zero =>
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        coefficientPower_zero_class_nonzero, true_or, iff_true]
  | succ n =>
      cases n with
      | zero =>
          simp only [Set.mem_setOf_eq, coefficientPower_one, scalarTwo_class_nonzero,
            Set.mem_insert_iff, Set.mem_singleton_iff, Nat.one_ne_zero, or_true]
      | succ n =>
          change classProjection T T (coefficientPower (n + 2)) ≠ 0 ↔ n + 2 ∈ ({0, 1} : Set ℕ)
          rw [coefficientPower_add_two_zero, map_zero]
          simp only [ne_eq, not_true_eq_false, Set.mem_insert_iff, Set.mem_singleton_iff]
          have h0 : n + 2 ≠ 0 := Nat.succ_ne_zero (n + 1)
          have h1 : n + 2 ≠ 1 := by
            intro h
            exact Nat.succ_ne_zero n (Nat.succ.inj h)
          simp only [h0, h1, or_self]

/-- **The actual power family has exact finite-projective Arrow degree one.**
The original coefficient Arrow family satisfies \(\operatorname{HasDimensionAt}=1\)
at the actual small regular generator.

**Context.** Every class above one vanishes and the degree-one class is
the original nonzero scalar-two class. The existing exact-degree factory is
used; neither a desired bound nor an expected nonzero outcome is a premise.

Source: derived here. -/
theorem actual_coefficientPower_dimension_one :
    ArrowFailure.HasDimensionAt
      (fun {X Y : ModuleCat.{0} ℤ} (f : X ⟶ Y) => f = 0)
      (fun n => (coefficientPower n).coefficientArrowDiagram)
      (ModuleCat.of ℤ (Shrink.{0} ℤ)) 1 := by
  apply (hasDimensionAt_iff_zero_above_nonzero_class
    (fun _ : ℕ => T) (fun _ : ℕ => T) coefficientPower 1).mpr
  constructor
  · intro n hn
    cases n with
    | zero => exact False.elim ((Nat.not_lt_zero 1) hn)
    | succ n =>
        cases n with
        | zero => exact False.elim ((Nat.lt_irrefl 1) hn)
        | succ n =>
            change classProjection T T (coefficientPower (n + 2)) = 0
            rw [coefficientPower_add_two_zero, map_zero]
  · rw [coefficientPower_one]
    exact scalarTwo_class_nonzero

end MathlibExtTest.NonflatZModFourCoefficientQuotients
