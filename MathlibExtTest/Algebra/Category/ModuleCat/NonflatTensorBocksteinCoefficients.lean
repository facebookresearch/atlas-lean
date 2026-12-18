/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.EndHomTensorBocksteinNaturality
public import MathlibExtTest.Algebra.Category.ModuleCat.NonflatZ8LayerBocksteinData
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Actual nonflat tensor coefficients and an original reduction map

The regular integer target has the actual scalar-two End value. Tensoring
with the original coefficient Z/8 gives the intrinsic scalar-two operator
on Z tensor Z/8. The original reduction Z/8 → Z/2 is an actual coefficient
map, with its native tensor transformation retaining the same reduction
under the two original tensor-unit charts.

Both coefficients are genuinely nonflat over the integers. The second
intrinsic tensor operator is zero, by the actual scalar action on Z/2;
no preservation of an earlier kernel or short exact sequence is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped ModuleCat.UniverseTensor
open MathlibExt.EndHomTensorCoefficient

namespace MathlibExtTest.NonflatTensorBocksteinCoefficients

open NonflatZ8LayerBocksteinData

/-- **The actual second tensor coefficient is the integer module Z/2.**
The object is \(N_2=\operatorname{ModuleCat.of}_{\mathbb Z}(\mathbb Z/2)\)
in carrier universe zero, with its original integer action.

Source: derived here. -/
abbrev V2 : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)

/-- **The actual coefficient reduction is an integer-linear module map.**
The map \(u:N_8\to N_2\) sends the class of \(a\) modulo eight
to its class modulo two, using the native ring map for \(2\mid8\).

**Context.** The source is the published original \(N_8=V=\mathbb Z/8\);
the target is \(V2=\mathbb Z/2\), with no coefficient-flatness premise.

Source: derived here. -/
def reduction : V ⟶ V2 :=
  ModuleCat.ofHom
    (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)).toAddMonoidHom.toIntLinearMap

/-- **The actual coefficient reduction retains the nonzero class of one.**
The original coefficient map satisfies \(u(1)=1\) in \(\mathbb Z/2\).

Source: derived here. -/
@[simp] theorem reduction_one : reduction (1 : A) = (1 : ZMod 2) :=
  (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)).map_one

/-- **The actual reduction coefficient map is nonzero.**
The original integer-linear map \(u:\mathbb Z/8\to\mathbb Z/2\)
is nonzero because its value at one is the nonzero class of one.

Source: derived here. -/
theorem reduction_nonzero : reduction ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : V ⟶ V2 => f (1 : A)) h
  change reduction (1 : A) = 0 at h1
  rw [reduction_one] at h1
  exact one_ne_zero h1

/-- **The actual second coefficient is nonflat over the integers.**
One has \(\neg\operatorname{Flat}_{\mathbb Z}(\mathbb Z/2)\).

**Context.** The nonzero integer two kills the original nonzero class
of one. The native flat-to-torsion-free contract contradicts that equation.

Source: derived here. -/
theorem second_coefficient_not_flat : ¬ Module.Flat ℤ (ZMod 2) := by
  intro h
  letI : Module.Flat ℤ (ZMod 2) := h
  have hk : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
  rcases smul_eq_zero.mp hk with h2 | h1
  · norm_num at h2
  · exact one_ne_zero h1

/-- **Both actual tensor coefficients are genuinely nonflat.**
Neither \(\mathbb Z/8\) nor \(\mathbb Z/2\) is flat over \(\mathbb Z\).

**Context.** The first statement reuses the published coefficient
contract; the second uses the actual class of one just proved above.

Source: derived here. -/
theorem both_coefficients_nonflat :
    ¬ Module.Flat ℤ A ∧ ¬ Module.Flat ℤ (ZMod 2) :=
  ⟨coefficient_not_flat, second_coefficient_not_flat⟩

/-- **The original regular integer target carries the scalar-two End value.**
The native End element is \(e=\operatorname{End.of}(2\,1_U)\)
on the original \(U=\mathbb Z\).

Source: derived here. -/
def regularPrimary : End U := End.of ((2 : ℤ) • 𝟙 U)

/-- **The original regular tensor-unit chart retains the coefficient module.**
For an actual integer module \(N\), the isomorphism
\(t_N:\mathbb Z\otimes_{\mathbb Z}N\cong N\) sends \(r\otimes a\) to \(r a\).

**Context.** This is the native tensor-product left identity chart,
independent of the lifted monoidal unit used by the normalized tensor structure.

Source: derived here. -/
def regularTensorChart (N : ModuleCat.{0} ℤ) : (tensorRight N).obj U ≅ N :=
  (TensorProduct.lid ℤ N).toModuleIso

/-- **The actual tensor coefficient map is the original reduction under its charts.**
The equation is \(\tau_u(U)\gg t_{N_2}=t_{N_8}\gg u\).

**Context.** The original integer action and reduction map give
\(r\,u(a)=u(r a)\) on every actual pure tensor, without an expected comparison.

Source: derived here. -/
theorem reduction_tensor_chart :
    (((tensoringRight (ModuleCat.{0} ℤ)).map reduction).app U) ≫
        (regularTensorChart V2).hom =
      (regularTensorChart V).hom ≫ reduction := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply LinearMap.ext
  intro r
  apply LinearMap.ext
  intro a
  change r • reduction a = reduction (r • a)
  exact (reduction.hom.map_smul r a).symm

/-- **The first intrinsic tensor End value intertwines the published primary End.**
With \(e_8=(\operatorname{tensorRight}N_8)(e)\), one has
\(e_8\gg t_{N_8}=t_{N_8}\gg p\), where \(p\) is the published scalar-two End on \(V\).

**Context.** Native tensor-functor additivity preserves the actual
integer scalar map; the endpoint isomorphism is the original tensor-unit chart.

Source: derived here. -/
theorem first_tensor_primary_intertwines :
    (tensorTargetEnd V regularPrimary).asHom ≫ (regularTensorChart V).hom =
      (regularTensorChart V).hom ≫ primary.asHom := by
  change (tensorRight V).map ((2 : ℤ) • 𝟙 U) ≫ (regularTensorChart V).hom =
    (regularTensorChart V).hom ≫ ((2 : ℤ) • 𝟙 V)
  rw [Functor.map_zsmul, Functor.map_id, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, Category.id_comp, Category.comp_id]

/-- **The actual scalar-two map vanishes on the intrinsic second tensor target.**
The End value \(e_2=(\operatorname{tensorRight}N_2)(e)\) is zero
on \(\mathbb Z\otimes_{\mathbb Z}\mathbb Z/2\).

**Context.** Native tensor additivity identifies the map with scalar
two, and the injective original left identity chart reduces every value
to the actual scalar action on \(\mathbb Z/2\).

Source: derived here. -/
theorem second_tensor_primary_zero : tensorTargetEnd V2 regularPrimary = 0 := by
  apply End.ext
  change (tensorRight V2).map ((2 : ℤ) • 𝟙 U) = 0
  rw [Functor.map_zsmul, Functor.map_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : ℤ) • x = 0
  apply (TensorProduct.lid ℤ (ZMod 2)).injective
  rw [map_smul, map_zero]
  have hz : ∀ a : ZMod 2, (2 : ℤ) • a = 0 := by
    intro a
    fin_cases a <;> decide
  exact hz _

end MathlibExtTest.NonflatTensorBocksteinCoefficients
