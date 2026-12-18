/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExtTest.CategoryTheory.Abelian.ZModFourPositiveYonedaProducts
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
**The original nonflat tensor boundary of a nonzero positive Yoneda square.**

Let $R=\mathbb Z/4$ and $k=\mathbb Z/2$. The actual native tensor functor
$T=k\otimes_R-$ sends the original injection $i:k\to R$ to a nonmonic
map: its original nonzero tensor witness is killed. Hence $T$ does not
preserve the actual short exact self-extension $0\to k\to R\to k\to0$.

The original intrinsic degree-one Yoneda class nevertheless has a nonzero
square. These two statements use the same actual residue model and provide
no map on Ext induced by the nonexact tensor functor.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MonoidalCategory
open MathlibExtTest.ZModFourPeriodic

namespace MathlibExtTest.ZModFourPositiveYoneda

/-- **The native residue tensor functor on the original module category.**

For $R=\mathbb Z/4$ and its original residue module $k$, use
$T=k\otimes_R-$ with the native tensor product and original morphism action.

Source: derived here.
-/
abbrev residueTensor : ModuleCat.{0} R ⥤ ModuleCat.{0} R := tensorLeft residue

/-- **The original tensor image of the injection is not monic.**

The original nonzero tensor witness for $k\otimes_R k$ is killed by
$T(i)$, so the actual native morphism fails the concrete injectivity criterion.

Source: derived here.
-/
theorem residueTensor_injection_not_mono : ¬ Mono (residueTensor.map injection) := by
  intro h
  have hi : Function.Injective (residue ◁ injection) :=
    (ModuleCat.mono_iff_injective (residueTensor.map injection)).1 h
  exact tensor_injection_not_injective hi

/-- **The actual tensor functor does not preserve original monomorphisms.**

The original monic injection $i:k\to R$ has a nonmonic tensor image,
so the native functor $T$ cannot preserve all original monomorphisms.

Source: derived here.
-/
theorem residueTensor_not_preservesMonomorphisms : ¬ residueTensor.PreservesMonomorphisms := by
  intro h
  letI : residueTensor.PreservesMonomorphisms := h
  exact residueTensor_injection_not_mono (inferInstance : Mono (residueTensor.map injection))

/-- **The original self-extension has no short exact tensor image.**

The actual mapped short complex has first arrow $T(i)$, which is not
monic. Thus tensoring the original short exact sequence does not give
another short exact sequence in the same module category.

Source: derived here.
-/
theorem residueTensor_selfExtension_not_shortExact :
    ¬ (residueSelfExtension.map residueTensor).ShortExact := by
  intro h
  exact residueTensor_injection_not_mono h.mono_f

/-- **The actual residue object is nonprojective.**

If $k$ were native projective as an $R$-module, its degree-one Ext
class would vanish by native projective Ext vanishing, contradicting
the earned original self-extension class.

Source: derived here.
-/
theorem residue_not_projective : ¬ Projective residue := by
  intro h
  letI : Projective residue := h
  exact selfClass_ne_zero (Ext.eq_zero_of_projective selfClass)

/-- **A nonzero original positive square coexists with the actual nonexact tensor boundary.**

The original class $\chi_0(1)$ has nonzero square in degree two,
while the actual tensor image of its defining short exact self-extension
is not short exact. No exact-functor Ext transport is asserted for $T$.

Source: derived here.
-/
theorem positive_square_and_nonflat_boundary :
    (positiveClass 0 1).comp (positiveClass 0 1) rfl ≠ 0 ∧
      ¬ (residueSelfExtension.map residueTensor).ShortExact :=
  ⟨original_degree_one_square_nonzero, residueTensor_selfExtension_not_shortExact⟩

end MathlibExtTest.ZModFourPositiveYoneda
