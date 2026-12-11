/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.LocalTerminalLift

/-! # Repeated terminals share only inside a single right-hand side -/

namespace CSLibExtTest.LocalTerminalCases

open LocalTerminalLift Cslib.Language

private abbrev ff : ContextFreeRule Bool Bool := ⟨false,[.terminal false,.terminal false]⟩
private abbrev ft : ContextFreeRule Bool Bool := ⟨true,[.terminal false,.terminal true]⟩
private abbrev vf : ContextFreeRule Bool Bool := ⟨false,[.nonterminal true,.terminal false]⟩
private abbrev fv : ContextFreeRule Bool Bool := ⟨false,[.terminal false,.nonterminal true]⟩
private abbrev one : ContextFreeRule Bool Bool := ⟨true,[.terminal false]⟩
private abbrev G : ContextFreeGrammar Bool := ⟨Bool,false,{ff,ft,vf,fv,one}⟩
private abbrev H := compile G

-- Five heads and five distinct emission rules: ff needs only one, ft needs two, the two
-- mixed rules each need one and the unary terminal rule remains direct.
example : H.rules.card = 10 ∧
    (⟨.inl false,[.nonterminal (.inr (ff,false)),.nonterminal (.inr (ff,false))]⟩ :
      ContextFreeRule Bool H.NT) ∈ H.rules ∧
    (⟨.inl true,[.terminal false]⟩ : ContextFreeRule Bool H.NT) ∈ H.rules := by decide

-- The same old letter from a different rule is not an interchangeable variable in a head.
example : (⟨.inl false,[.nonterminal (.inr (ff,false)),.nonterminal (.inr (ft,false))]⟩ :
    ContextFreeRule Bool H.NT) ∉ H.rules ∧
    (⟨.inr (one,false),[.terminal false]⟩ : ContextFreeRule Bool H.NT) ∉ H.rules := by decide

example : [false,false] ∈ H.language :=
  (binary_expansion G (r := ff) (by decide) _ _ rfl).2.2

example : H.language = G.language := language_eq G

end CSLibExtTest.LocalTerminalCases
