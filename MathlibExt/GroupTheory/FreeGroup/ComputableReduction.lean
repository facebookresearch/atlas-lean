/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Primrec.List
public import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Computable reduction of signed words

Mathlib's maximal reduction of a signed word on finitely many generators is primitive
recursive in the standard encoding of lists of signed letters. This fact is shared by the
Boone–Higman embedding proof and the decision procedure for the free-group word problem.

## References

* Vivien Cabannes, [the ATLAS proof of `primrec_reduce`][boone-higman], previously a private
  lemma in `MathlibExt.GroupTheory.BooneHigmanEmbedding`.

[boone-higman]: https://github.com/facebookresearch/atlas-lean/blob/11b10f1177f8716626092ca11c270eb546ee35d2/MathlibExt/GroupTheory/BooneHigmanEmbedding.lean#L73-L94
-/

namespace MetaMathlibExt

open FreeGroup

private abbrev Word (n : ℕ) := List (Fin n × Bool)

/-- **Primitive recursiveness of free-group word reduction.** For every natural number `n`,
the maximal reduction of a finite list of generators from `Fin n` paired with Boolean signs
is primitive recursive in Mathlib's standard encoding. -/
public theorem primrec_free_group_reduce {n : ℕ} :
    Primrec (reduce : List (Fin n × Bool) → List (Fin n × Bool)) := by
  open Primrec in
  have step : Primrec (fun p : (Fin n × Bool) × Word n =>
      List.casesOn (motive := fun _ => Word n) p.2 [p.1] fun hd tl =>
        if p.1.1 = hd.1 ∧ p.1.2 = !hd.2 then tl else p.1 :: hd :: tl) := by
    refine list_casesOn (α := (Fin n × Bool) × Word n) (β := Fin n × Bool) (σ := Word n)
      (h := fun p q => if p.1.1 = q.1.1 ∧ p.1.2 = !q.1.2 then q.2 else p.1 :: q.1 :: q.2)
      snd (list_cons.comp fst (const ([] : Word n))) ?_
    have hfirst : Primrec (fun p : ((Fin n × Bool) × Word n) × ((Fin n × Bool) × Word n) =>
        p.1.1) := fst.comp fst
    have hnext : Primrec (fun p : ((Fin n × Bool) × Word n) × ((Fin n × Bool) × Word n) =>
        p.2.1) := fst.comp snd
    have hgen := Primrec.eq.comp (fst.comp hfirst) (fst.comp hnext)
    have hsign := Primrec.eq.comp (snd.comp hfirst) (Primrec.not.comp (snd.comp hnext))
    exact (Primrec.ite (hgen.and hsign) (snd.comp snd)
      (list_cons.comp (fst.comp fst) (list_cons.comp (fst.comp snd) (snd.comp snd)))).to₂
  refine (Primrec.list_foldr Primrec.id (Primrec.const []) (step.comp₂ Primrec₂.right)).of_eq ?_
  intro w
  simp only [id_eq]
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.foldr_cons, ih, reduce.cons]

end MetaMathlibExt
