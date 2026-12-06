/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.WordProblemSolvableShared

@[expose] public section

namespace MathlibExt.GroupTheory.FreeGroupWordProblemSolvableWanted

open MathlibExt.GroupTheory.WordProblemSolvableShared (WordProblemSolvable)

/-- For every natural number `n`, the word problem is solvable for the identity homomorphism of
`FreeGroup (Fin n)`: an algorithm decides whether a signed word represents the identity.

Source: Clara Löh, *Geometric Group Theory*, Universität Regensburg lecture notes, summer semester
2022, version of July 29, 2022, Corollary 2.3.7,
https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf. -/
public theorem_wanted freeGroupWordProblemSolvable (n : ℕ) :
    WordProblemSolvable (MonoidHom.id (FreeGroup (Fin n)))

end MathlibExt.GroupTheory.FreeGroupWordProblemSolvableWanted
