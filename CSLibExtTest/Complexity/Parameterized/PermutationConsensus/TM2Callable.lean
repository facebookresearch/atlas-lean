/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.TM2Callable
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.StackFrames

/-! # Cross-module visibility of exact TM2 helper reductions -/

namespace Cslib.Complexity.Internal.TM2CallableSmoke

open _root_.Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open TM2Callable PolynomialEncoding

set_option autoImplicit false

private def haltProg (_ : Unit) : TM2.Stmt (fun _ : Bool => Bool) Unit Bool := .halt

example : returnProg haltProg (some ()) = .goto (fun _ => none) := rfl

example : returnProg haltProg none = .halt := rfl

example : returning (some ()) (.halt : TM2.Stmt (fun _ : Bool => Bool) Unit Bool) =
    .goto (fun _ => some ()) := rfl

example (S : Bool → List Bool) :
    returnCfg none (⟨some (), true, S⟩ : TM2.Cfg (fun _ : Bool => Bool) Unit Bool) =
      ⟨some (some ()), true, S⟩ := rfl

example (S : Bool → List Bool) :
    returnCfg none (⟨none, true, S⟩ : TM2.Cfg (fun _ : Bool => Bool) Unit Bool) =
      ⟨some none, true, S⟩ := rfl

example (S : Bool → List Bool) :
    RunLe (returnProg haltProg) 1 ⟨some (some ()), true, S⟩ ⟨some none, true, S⟩ := by
  have hr : Run haltProg 1 ⟨some (), true, S⟩ ⟨none, true, S⟩ := Run.single rfl
  exact return_runLe (hr.le le_rfl)

private def frameProg : Bool → TM2.Stmt (fun _ : Bool => Bool) Bool Bool
  | false => emitFrame false true some id false true
  | true => .halt

example (S : Bool → List Bool) :
    RunLe frameProg ((S false).length + 1) ⟨some false, true, S⟩
      ⟨some true, false,
        update (update S false []) true ((delimit (S false)).reverse ++ S true)⟩ :=
  StackFrames.emit_word (M := frameProg) (a := false) (b := true)
    (self := false) (next := true) rfl (by decide) S true

end Cslib.Complexity.Internal.TM2CallableSmoke
