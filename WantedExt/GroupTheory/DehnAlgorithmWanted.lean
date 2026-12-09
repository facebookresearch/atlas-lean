/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.DehnPresentation
public import MathlibExt.GroupTheory.WordProblemSolvableShared

/-!
# Dehn's algorithm solves the word problem of a Dehn presentation

For a Dehn presentation, Dehn's algorithm — repeatedly replacing a subword `u j` by the
shorter word `v j` — decides whether a word represents the identity: it reaches the empty word
if and only if the input represents `1`, after at most `|w|` replacements (Löh, Proposition
6.4.6).
-/

@[expose] public section

open MathlibExt.GroupTheory.WordProblemSolvableShared

namespace MathlibExt.GroupTheory.DehnAlgorithmWanted

/-- **One-step Dehn rewriting.** `DehnStep u v w w'` holds when the word `w'` is obtained from
the word `w` by replacing one occurrence of some left side `u j` by the corresponding right side
`v j`. -/
def DehnStep {n : ℕ} {ι : Type*} (u v : ι → List (Fin n × Bool))
    (w w' : List (Fin n × Bool)) : Prop :=
  ∃ j l r, w = l ++ u j ++ r ∧ w' = l ++ v j ++ r

/-- **Dehn's algorithm solves the word problem of a Dehn presentation.** Let $(u_j, v_j)$,
indexed by a finite nonempty type `ι`, be a Dehn presentation
(`MetaMathlibExt.IsDehnPresentation`) on the finite generator type `Fin n`. Then the word problem
for the presented group $\langle g_1, \dots, g_n \mid u_j v_j^{-1} \rangle$, with respect to these
generators, is solvable (`WordProblemSolvable`); moreover Dehn's algorithm, which repeatedly
replaces a subword $u_j$ by the strictly shorter word $v_j$, reaches the empty word if and only if
the input word represents the identity, and it stops after at most $|w|$ replacements.

Source: Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer
semester 2022 (version of July 29, 2022), Definition 6.4.1 and Proposition 6.4.6,
https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf. -/
public theorem_wanted wordProblemSolvable_of_isDehnPresentation
    {n : ℕ} {ι : Type*} [Finite ι] (u v : ι → List (Fin n × Bool))
    (h : MetaMathlibExt.IsDehnPresentation u v) :
    WordProblemSolvable (PresentedGroup.mk
      (Set.range fun j ↦ FreeGroup.mk (u j) * (FreeGroup.mk (v j))⁻¹))
    ∧ (∀ w w', Relation.ReflTransGen (DehnStep u v) w w' →
        (∀ w'', ¬ DehnStep u v w' w'') →
        (PresentedGroup.mk
          (Set.range fun j ↦ FreeGroup.mk (u j) * (FreeGroup.mk (v j))⁻¹)
          (FreeGroup.mk w) = 1 ↔ w' = []))
    ∧ (∀ w k (c : Fin (k + 1) → List (Fin n × Bool)), c 0 = w →
        (∀ i : Fin k, DehnStep u v (c i.castSucc) (c i.succ)) → k ≤ w.length)

end MathlibExt.GroupTheory.DehnAlgorithmWanted
