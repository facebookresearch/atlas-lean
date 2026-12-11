/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Partrec

/-!
# Bit and range queries for computable binary strings
-/

@[expose] public section

namespace Cslib.Computability

/-- **Output bit or range flag.** For a function $F$ on finite binary strings, the query on
$(x,i,\sigma)$ looks at index $i$ of the string $F(x)$: with $\sigma$ false (data mode) it returns
the bit there, and with $\sigma$ true (range mode) it returns true. Outside the string both modes
return false. Indices start at zero.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>, Solved Exercise 6.1, p. 220, and
Exercise 7.9, p. 277, for the query. The list and product types are its Lean representation. -/
def outputBitQuery (F : List Bool → List Bool) (q : List Bool × ℕ × Bool) : Bool :=
  bif q.2.2 then decide (q.2.1 < (F q.1).length) else (F q.1)[q.2.1]?.getD false

/-- **Computability through output-bit queries.** A binary string function is computable if and only
if its Boolean output query is computable. For every total function $F$ on finite binary strings,
the single query on $(x,i,\sigma)$ returns bit $i$ of $F(x)$ in false mode and its in-range flag in
true mode, with indices starting at zero and both modes returning false out of range.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>, Exercise 7.9, p. 277 (equivalence), and
Solved Exercise 6.1, p. 220 (construction). The formulation using Mathlib's `Computable` on
lists and encoded triples is the formalization here. -/
theorem computable_iff_outputBitQuery (F : List Bool → List Bool) :
    Computable F ↔ Computable (outputBitQuery F) := by
  constructor
  · intro hF
    have hword := hF.comp (Computable.fst (β := ℕ × Bool))
    have hindex := Computable.fst.comp (Computable.snd (α := List Bool) (β := ℕ × Bool))
    exact Computable.cond (Computable.snd.comp Computable.snd)
      (Primrec.nat_lt.decide.to_comp.comp hindex (Computable.list_length.comp hword))
      (Computable.option_getD (Computable.list_getElem?.comp hword hindex) (Computable.const false))
  · intro hQ
    have mode (σ : Bool) : Computable₂ fun x i ↦ outputBitQuery F (x, i, σ) :=
      (hQ.comp (Computable.fst.pair (Computable.snd.pair (Computable.const σ)))).to₂
    -- The first false range flag occurs exactly at the output length, including length zero.
    have hstop : Computable₂ fun x i ↦ !(outputBitQuery F (x, i, true)) :=
      Primrec.not.to_comp.comp₂ (mode true)
    have hlen : Computable fun x ↦ (F x).length := by
      refine (Partrec.rfind hstop.partrec₂).of_eq_tot fun x ↦ Nat.mem_rfind.mpr ⟨?_, ?_⟩
      · simp [outputBitQuery]
      · intro i hi
        simp [outputBitQuery, hi]
    -- Tabulate exactly that many data bits, independently of their values.
    have hstep : Computable₂ fun (x : List Bool) (p : ℕ × List Bool) ↦
        p.2 ++ [outputBitQuery F (x, p.1, false)] :=
      (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
        ((mode false).comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
    have htab : Computable fun x ↦ (List.range (F x).length).map
        (fun i ↦ outputBitQuery F (x, i, false)) := by
      refine (Computable.nat_rec hlen (Computable.const []) hstep).of_eq fun x ↦ ?_
      induction (F x).length with
      | zero => rfl
      | succ n ih => simp [List.range_succ, ih]
    refine htab.of_eq fun x ↦ List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp_all [outputBitQuery]

end Cslib.Computability
