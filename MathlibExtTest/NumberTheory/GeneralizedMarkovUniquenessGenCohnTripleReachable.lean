/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessGenCohnTripleReachable

/-!
# Tests for reachability by generalized Cohn steps

The nonzero parameter $k=1$ and asymmetric triple $(1,13,3)$ exercise the matrix lift
and both Vieta directions. The root also checks a tied middle maximum.

## References

* Yasuaki Gyoda and Shuhei Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
  Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 1.10.
-/

namespace MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessGenCohnTripleReachable

open MetaMathlibExt

example : ∃ P Q R w, IsGenCohnTriple 1 P Q R 1 1 1 ∧
    (let T := genCohnPath 1 (P, Q, R) w
     IsGenCohnTriple 1 T.1 T.2.1 T.2.2 1 1 1) :=
  (genCohnTriple_reachable 1).1 1 1 1 (isGenMarkovTriple_one_one_one 1) le_rfl le_rfl

example : ∃ P Q R w, IsGenCohnTriple 1 P Q R 1 1 1 ∧
    (let T := genCohnPath 1 (P, Q, R) w
     IsGenCohnTriple 1 T.1 T.2.1 T.2.2 1 13 3 ∧
       ((genCohnStep 1 false T).1 0 1, (genCohnStep 1 false T).2.1 0 1,
         (genCohnStep 1 false T).2.2 0 1) = (1, 61, 13) ∧
       ((genCohnStep 1 true T).1 0 1, (genCohnStep 1 true T).2.1 0 1,
         (genCohnStep 1 true T).2.2 0 1) = (13, 217, 3)) := by
  have hMarkov : IsGenMarkovTriple 1 1 13 3 := by
    unfold IsGenMarkovTriple
    decide
  obtain ⟨P, Q, R, w, hRoot, hLift⟩ :=
    (genCohnTriple_reachable 1).1 1 13 3 hMarkov (by decide) (by decide)
  let T := genCohnPath 1 (P, Q, R) w
  have hEntries (d : Bool) :
      ((genCohnStep 1 d T).1 0 1, (genCohnStep 1 d T).2.1 0 1,
        (genCohnStep 1 d T).2.2 0 1) =
      (↑(genMarkovVieta 1 d (1, 13, 3)).1, ↑(genMarkovVieta 1 d (1, 13, 3)).2.1,
        ↑(genMarkovVieta 1 d (1, 13, 3)).2.2) := by
    obtain ⟨h₁, h₂, h₃⟩ :=
      (genCohnTriple_reachable 1).2 T.1 T.2.1 T.2.2 1 13 3 d hLift
    exact Prod.ext h₁ (Prod.ext h₂ h₃)
  refine ⟨P, Q, R, w, hRoot, hLift, ?_, ?_⟩
  · rw [hEntries false]
    decide
  · rw [hEntries true]
    decide

end MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessGenCohnTripleReachable
