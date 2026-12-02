/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WordProblemSolvableShared
import Mathlib.Computability.Primrec.List
import MathlibExt.GroupTheory.FreeGroup.ComputableReduction

/-!
# The word problem for free groups of finite rank

Use Mathlib's reduced-word algorithm on signed words over `Fin n`. For every natural
number `n`, reduction is primitive recursive in the word encoding, and the input word
represents the identity precisely when its reduced form is empty.

## References

* Clara Löh, [*Geometric Group Theory*][loeh], Universität Regensburg lecture notes,
  summer semester 2022, version of July 29, 2022, Corollary 2.3.7 (pp. 49–50).

[loeh]: https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf
-/

namespace MetaMathlibExt

open FreeGroup MathlibExt.GroupTheory.WordProblemSolvableShared

/-- **Free groups of finite rank have solvable word problem.** For every natural number `n`,
including zero, the identity homomorphism of the free group on `Fin n` has solvable word
problem: on finite lists of generators paired with Boolean signs, the predicate that the
word represents the identity is computable. The decision algorithm checks whether
Mathlib's maximal reduction is empty.

Source: Clara Löh, *Geometric Group Theory* (July 29, 2022), Corollary 2.3.7 (pp. 49–50). -/
public theorem word_problem_solvable_id (n : ℕ) :
    WordProblemSolvable (MonoidHom.id (FreeGroup (Fin n))) := by
  have hempty : PrimrecPred (fun w : List (Fin n × Bool) => (reduce w).length = 0) :=
    Primrec.eq.comp (Primrec.list_length.comp primrec_free_group_reduce) (Primrec.const 0)
  unfold WordProblemSolvable
  exact hempty.computablePred.of_eq fun w => by
    rw [List.length_eq_zero_iff, MonoidHom.id_apply, ← toWord_eq_nil_iff, toWord_mk]

end MetaMathlibExt
