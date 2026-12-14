/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BoundedLagWalkCertificate
import Mathlib.Tactic

/-! # Bounded walks certify every universally forced lag

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan treats finite walk transition powers. The bounded time-graph criterion and separating finite update pair are local. -/

namespace BoundedLagWalkCertificateTest
open Relation MathlibExt.Probability.BoundedLagWalkCertificate

-- Five and seven force nine by a backward step: 0 → 7 → 2 → 9.
example {M : Type*} [Monoid M] (a b : M) (h₅ : a^5=b^5) (h₇ : a^7=b^7) : a^9=b^9 := by
  let e := fun i j : Fin 10 ↦ ∃ s ∈ ({5,7} : Finset ℕ), j.val = i.val+s
  have h₁ : EqvGen e 0 7 := EqvGen.rel _ _ ⟨7,by decide,by decide⟩
  have h₂ : EqvGen e 2 7 := EqvGen.rel _ _ ⟨5,by decide,by decide⟩
  have h₃ : EqvGen e 2 (Fin.last 9) := EqvGen.rel _ _ ⟨7,by decide,by decide⟩
  have path := EqvGen.trans _ _ _ h₁ (EqvGen.trans _ _ _ (EqvGen.symm _ _ h₂) h₃)
  apply (certificate (M := M) 9 {5,7}).1 path a b
  intro s hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl|rfl
  · exact h₅
  · exact h₇

end BoundedLagWalkCertificateTest
