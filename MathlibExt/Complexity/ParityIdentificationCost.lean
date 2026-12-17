/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace MathlibExt.Complexity.ParityLearning

open Finset
open scoped BigOperators

/-- **Answer history of a parity learner.** A deterministic learner chooses its next query
vector from the answers already seen. For a hidden binary vector $a$, the oracle's answer to
$q$ is their inner product modulo two. After $d$ steps the transcript consists of $d$ bits.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 1.27, p. 38, asks for the number of queries needed to determine a
binary linear function. The adaptive answer-history representation is defined here. -/
def parityAnswers {n : ℕ} (ask : List (ZMod 2) → Fin n → ZMod 2) (a : Fin n → ZMod 2) :
    (d : ℕ) → Fin d → ZMod 2
  | 0 => Fin.elim0
  | d+1 =>
    let prev := parityAnswers ask a d
    Fin.snoc prev (dotProduct (ask (List.ofFn prev)) a)

/-- **Exact identification of a hidden parity.** To recover the coefficient vector of an
unknown binary linear function on $n$ bits from its values, $n$ deterministic queries suffice
and fewer cannot suffice in the worst case, even when queries depend on earlier answers.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 1.27, p. 38, asks for necessity and sufficiency of $n$ queries for
exact identification of a linear function. The construction and the lower bound for
deterministic adaptive learners are proved here. -/
theorem exact_parity_query_count (n d : ℕ) :
    (∃ (ask : List (ZMod 2) → Fin n → ZMod 2) (decode : (Fin d → ZMod 2) → Fin n → ZMod 2),
      ∀ a, decode (parityAnswers ask a d) = a) ↔ n ≤ d := by
  classical
  constructor
  · rintro ⟨ask,decode,correct⟩
    have inj : Function.Injective (fun a => parityAnswers ask a d) := fun a b h =>
      (correct a).symm.trans ((congrArg decode h).trans (correct b))
    have le := Fintype.card_le_of_injective _ inj
    simpa [Fintype.card_fun,ZMod.card,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] using le
  · intro enough
    let ask (hist : List (ZMod 2)) : Fin n → ZMod 2 :=
      if h : hist.length < n then Pi.single ⟨hist.length,h⟩ 1 else 0
    have atIndex (a : Fin n → ZMod 2) (m : ℕ) (i : Fin m) (h : i.val < n) :
        parityAnswers ask a m i = a ⟨i.val,h⟩ := by
      induction m with
      | zero => exact i.elim0
      | succ m ih =>
        refine Fin.lastCases ?_ (fun j hj => ?_) i h
        · intro hm
          simp [parityAnswers,Fin.snoc_last,ask,show m < n from hm]
        · rw [parityAnswers,Fin.snoc_castSucc]; exact ih j hj
    exact ⟨ask,fun v j => v (j.castLE enough),fun a => funext fun j => atIndex a d _ j.isLt⟩

end MathlibExt.Complexity.ParityLearning
