/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module
public import MathlibExt.CategoryTheory.Functor.WholePresheafTransport
@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 512
noncomputable section
universe uC vC w uP
open CategoryTheory
namespace MathlibExtTest.WholePresheafTransport
open CategoryTheory.Functor.WholePresheafTransport
variable {C : Type uC} [Category.{vC} C] {F F' G G' : C ⥤ Type w}
  (eF : F' = F) (eG : G' = G)
example (a : F ⟶ G) : F' ⟶ G' := transport eF eG a
example (a : F ⟶ G) : HEq (transport eF eG a) a := transport_heq eF eG a
example {P : Type uP} (a : P → (F ⟶ G)) : HEq (fun p => transport eF eG (a p)) a :=
  transport_function_heq eF eG a
example (a : F ⟶ G) (c : C) : HEq ((transport eF eG a).app c) (a.app c) :=
  transport_app_heq eF eG a c
example (c : C) (h : F.obj c) : F'.obj c := transportElement eF c h
example (c : C) (h : F.obj c) : HEq (transportElement eF c h) h :=
  transportElement_heq eF c h
example (c : C) : HEq (transportElement eF c) (fun h : F.obj c => h) :=
  transportElement_function_heq eF c
example (c : C) : F'.obj c = F.obj c := by
  fail_if_success rfl
  exact congrArg (fun P : C ⥤ Type w => P.obj c) eF
end MathlibExtTest.WholePresheafTransport
