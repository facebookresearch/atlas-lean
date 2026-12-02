/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WordProblemSolvableShared
import Mathlib.Computability.Primrec.List
import Mathlib.GroupTheory.FreeGroup.Reduce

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

private abbrev Letter (n : ℕ) := Fin n × Bool

-- Process the next letter against the front of the already reduced suffix.
private def reduceStep {n : ℕ} (a : Letter n) (w : List (Letter n)) : List (Letter n) :=
  List.casesOn w [a] fun b bs =>
    if a.1 = b.1 ∧ a.2 = !b.2 then bs else a :: b :: bs

private theorem primrec_reduceStep (n : ℕ) : Primrec₂ (@reduceStep n) := by
  open Primrec in
  let Stack := Letter n × List (Letter n)
  have ha : Primrec (fun p : Stack × Stack => p.1.1) := fst.comp fst
  have hb : Primrec (fun p : Stack × Stack => p.2.1) := fst.comp snd
  refine Primrec₂.mk (list_casesOn (h := fun (p q : Stack) =>
    if p.1.1 = q.1.1 ∧ p.1.2 = !q.1.2 then q.2 else p.1 :: q.1 :: q.2)
    snd (list_cons.comp fst (const [])) (Primrec₂.mk ?_))
  exact ite ((Primrec.eq.comp (fst.comp ha) (fst.comp hb)).and
      (Primrec.eq.comp (snd.comp ha) (Primrec.not.comp (snd.comp hb))))
    (snd.comp snd) (list_cons.comp ha (list_cons.comp hb (snd.comp snd)))

private theorem primrec_reduce_fin (n : ℕ) : Primrec (@reduce (Fin n) _) := by
  open Primrec in
  refine (list_foldr .id (const []) (h := fun _ x => reduceStep x.1 x.2)
    ((primrec_reduceStep n).comp (fst.comp snd) (snd.comp snd)).to₂).of_eq ?_
  intro w
  change w.foldr reduceStep [] = reduce w
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.foldr_cons, ih, reduce.cons]
    rfl

/-- **Free groups of finite rank have solvable word problem.** For every natural number `n`,
including zero, the identity homomorphism of the free group on `Fin n` has solvable word
problem: on finite lists of generators paired with Boolean signs, the predicate that the
word represents the identity is computable. The decision algorithm checks whether
Mathlib's maximal reduction is empty.

Source: Clara Löh, *Geometric Group Theory* (July 29, 2022), Corollary 2.3.7 (pp. 49–50). -/
public theorem word_problem_solvable_id (n : ℕ) :
    WordProblemSolvable (MonoidHom.id (FreeGroup (Fin n))) := by
  have hempty : PrimrecPred (fun w : List (Letter n) => (reduce w).length = 0) :=
    Primrec.eq.comp (Primrec.list_length.comp (primrec_reduce_fin n)) (Primrec.const 0)
  unfold WordProblemSolvable
  exact hempty.computablePred.of_eq fun w => by
    rw [List.length_eq_zero_iff, MonoidHom.id_apply, ← toWord_eq_nil_iff, toWord_mk]

end MetaMathlibExt
