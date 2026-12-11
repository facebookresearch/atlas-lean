/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Deterministic
import Mathlib.Tactic.FinCases

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Protocol

private def tile (x y : Fin 3) : Fin 5 :=
  if x=0 then (if y=2 then 1 else 0) else if x=2 then (if y=0 then 2 else 3)
  else if y=0 then 2 else if y=2 then 1 else 4

private lemma rigid (p : Protocol (Fin 3) (Fin 3))
    (same : ∀ x y u v, tile x y = tile u v → p.transcript x y = p.transcript u v) :
    ∀ x y, p.transcript x y = p.transcript 0 0 := by
  induction p with
  | output b => simp [transcript]
  | alice a l r hl hr =>
    have h01 := (List.cons.inj (same 0 2 1 2 (by decide))).1
    have h12 := (List.cons.inj (same 1 0 2 0 (by decide))).1
    have eq (x : Fin 3) : a x=a 0 := by fin_cases x <;> grind
    cases b : a 0
    · have e := hl fun x y u v h => by
        simpa [transcript,eq,b] using (same x y u v h)
      intro x y; simp [transcript,eq,b,e x y]
    · have e := hr fun x y u v h => by
        simpa [transcript,eq,b] using (same x y u v h)
      intro x y; simp [transcript,eq,b,e x y]
  | bob a l r hl hr =>
    have h01 := (List.cons.inj (same 0 0 0 1 (by decide))).1
    have h12 := (List.cons.inj (same 2 1 2 2 (by decide))).1
    have eq (y : Fin 3) : a y=a 0 := by fin_cases y <;> grind
    cases b : a 0
    · have e := hl fun x y u v h => by
        simpa [transcript,eq,b] using (same x y u v h)
      intro x y; simp [transcript,eq,b,e x y]
    · have e := hr fun x y u v h => by
        simpa [transcript,eq,b] using (same x y u v h)
      intro x y; simp [transcript,eq,b,e x y]

/-- **A rectangular partition that no protocol induces.**
There is a partition of a three-by-three input grid into five nonempty rectangles such that
any deterministic two-party binary protocol with constant transcript on each rectangle
has constant transcript on the whole grid. In particular its transcript classes cannot be
those five rectangles. A rectangle means a product of a row set and a column set; a
transcript records all the bits exchanged, not merely the output bit.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 1, Figure 1.5 and the discussion following Theorem 1.7,
pp. 19–20.
The explicit five-tile partition witnesses the nonconverse discussed in the source. -/
theorem nonslicing_protocol_partition :
    ∃ label : Fin 3 → Fin 3 → Fin 5,
      (∀ c, ∃ (A B : Finset (Fin 3)), A.Nonempty ∧ B.Nonempty ∧
        ∀ x y, label x y = c ↔ x ∈ A ∧ y ∈ B) ∧
      ∀ p : Protocol (Fin 3) (Fin 3),
        (∀ x y u v, label x y = label u v → p.transcript x y = p.transcript u v) →
        ∀ x y, p.transcript x y = p.transcript 0 0 := by
  refine ⟨tile,?_,rigid⟩
  intro c
  refine ⟨univ.filter (fun x => ∃ y, tile x y=c),univ.filter (fun y => ∃ x, tile x y=c),?_⟩
  fin_cases c <;> decide

end MathlibExt.Computability.CommunicationComplexity
