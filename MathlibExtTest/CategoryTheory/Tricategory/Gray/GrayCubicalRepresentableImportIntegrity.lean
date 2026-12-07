/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.Gray.StrictFunctor
import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical
import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Swap
import MathlibExt.CategoryTheory.Tricategory.GrayMonoidal.Bundled
import MathlibExt.CategoryTheory.Tricategory.GrayMonoidal.Representable
import MathlibExtTest.CategoryTheory.Tricategory.Gray.StrictFunctorTests

/-!
# The cubical-functor API of bundled strict bicategories

The importing examples exercise binary and ternary cubical data, swap,
postcomposition, and the functor corepresented by a Gray tensor when one is
given. They do not assume or assert that this functor is corepresentable.
-/

namespace CategoryTheory.GrayMonoidal.Tests

open CategoryTheory.Gray

universe x w v

variable {A B C D : GrayMonoidal.Gray.{x, w, v}}

example (F : Cub A B C) (b : B) (a : A) : F.swap.obj b a = F.obj a b := rfl

example (F : Cub A B C) : F.swap.swap = F := F.swap_swap

example (F : Cub A B C) (G : GrayMonoidal.Gray.Hom C D) :
    (F.postcomp G).swap = F.swap.postcomp G := F.swap_postcomp G

example (F : Cub A B C) :
    (Cub.swapEquiv (A := A) (B := B) (D := C)).symm (F.swap) = F := F.swap_swap

example (G : C ⟶ D) (F : Cub A B C) :
    (cubFunctor A B).map G F = F.postcomp G := cubFunctor_map_apply G F

example (A B T : GrayMonoidal.Gray.{x, w, v}) :
    IsTensorOf A B T = (cubFunctor A B).CorepresentableBy T := rfl

example (A B : GrayMonoidal.Gray.{x, w, v}) :
    CubicalFunctor (A := A) (B := B) (C := A) (fun a _ => a) :=
  CubicalFunctor.fst

example (A B C : GrayMonoidal.Gray.{x, w, v}) :
    CubicalFunctor₃ (A₁ := A) (A₂ := B) (A₃ := C) (D := A) (fun a _ _ => a) :=
  CubicalFunctor₃.proj

#print axioms CategoryTheory.Gray.CubicalFunctor₃.proj
#print axioms CategoryTheory.GrayMonoidal.Cub.swap_postcomp
#print axioms CategoryTheory.GrayMonoidal.cubFunctor_map_apply

end CategoryTheory.GrayMonoidal.Tests
