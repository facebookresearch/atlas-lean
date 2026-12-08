/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Register.SingleEdge

namespace Cslib.Automata.Register.SingleEdge.Tests

example : [((), 0)] ∈ sourceLanguage := rfl

example : [((), 1)] ∉ sourceLanguage := by
  change [((), (1 : ℕ))] ≠ [((), 0)]
  decide

-- The relation detects the directed edge with a stored atom, but not with empty registers.
private def edgeGuard : QFFormula EdgeSig 1 :=
  .rel .edge (fun i => if i = 0 then some 0 else none)

example : QFFormula.evalPartial atoms (fun _ => some 0) 1 edgeGuard := by
  exact ⟨fun _ _ => rfl, rfl, rfl⟩

example : ¬QFFormula.evalPartial atoms (fun _ => some 1) 0 edgeGuard := by
  rintro ⟨_, h, _⟩
  exact Nat.one_ne_zero h

example : Oligomorphic atoms ∧ AdmitsWQO atoms := ⟨oligomorphic, admitsWQO⟩

-- Finite residuals suffice for the semantic automaton; the syntactic class is different here.
example :
    (∃ (Q : Type) (_ : MulAction (RelAut atoms) Q) (D : OrbitFiniteDA (RelAut atoms) ℕ Unit Q),
      D.accepts = sourceLanguage) ∧ ¬IsNRARecognizable atoms sourceLanguage :=
  ⟨(orbitFinite_nerodeClass_iff_orbitFiniteDA sourceLanguage_equivariant).mp
    orbitFinite_nerodeClass_not_draRecognizable.1, not_nraRecognizable⟩

end Cslib.Automata.Register.SingleEdge.Tests
