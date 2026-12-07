/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.AutomatedReasoning.StringConstraints.Levi
public import MathlibExt.Combinatorics.Words.PrimitiveWord

/-!
# Commuting words are powers of a common word

Two words commute exactly when both are powers of one common word. A word is a list, and the
`p`-th power of a word `w` is the concatenation `(List.replicate p w).flatten` of `p` copies of
`w`, the power that `MetaMathlibExt.IsPrimitiveWord` uses.

## Main results

- `append_comm_iff_exists_flatten_replicate`: `u ++ v = v ++ u` if and only if `u` and `v` are
  powers of one word. The proof is the standard induction on the total length, splitting the
  longer word with the length-directed Levi lemma `levi_of_le`.

The other results are consequences: a word that commutes with a primitive word `u` is a power
of `u`, a word that commutes with a letter `a` is a power of `a`, and a letter and the words
`List.replicate i a ++ [b]` with `b ≠ a` are primitive.

## References

* J. D. Day, V. Ganesh, P. He, F. Manea and D. Nowotka, *The Satisfiability of Word Equations:
  Decidable and Undecidable Theories*, Reachability Problems (RP 2018), LNCS 11123, Lemma 1.
-/

public section

namespace Cslib.AutomatedReasoning.StringConstraints

variable {α : Type*}

/-- **Commuting words are powers of a common word.** Two words `u` and `v` over an alphabet
`α` (any type) commute, `u ++ v = v ++ u`, if and only if there are a word `w` over `α` and
natural numbers `p` and `q` with $u = w^p$ and $v = w^q$, where $w^p$ is the concatenation
`(List.replicate p w).flatten` of `p` copies of `w`. The word `w` may be empty, and `p` and `q`
may be zero.

This is Lemma 1 (Commutativity Equation) of J. D. Day, V. Ganesh, P. He, F. Manea and
D. Nowotka, *The Satisfiability of Word Equations: Decidable and Undecidable Theories*,
RP 2018, LNCS 11123. -/
theorem append_comm_iff_exists_flatten_replicate {u v : List α} :
    u ++ v = v ++ u ↔
      ∃ (w : List α) (p q : ℕ),
        u = (List.replicate p w).flatten ∧ v = (List.replicate q w).flatten := by
  refine ⟨fun h => ?_, ?_⟩
  · induction hn : u.length + v.length using Nat.strongRecOn generalizing u v with
    | _ n ih =>
      wlog hle : u.length ≤ v.length generalizing u v
      · obtain ⟨w, q, p, hv, hu⟩ := this h.symm (by omega) (by omega)
        exact ⟨w, p, q, hu, hv⟩
      by_cases hu : u = []
      · exact ⟨v, 0, 1, by simp [hu], by simp⟩
      -- The shorter word `u` is a prefix and a suffix of `v`: `v = u ++ t = t ++ u`.
      obtain ⟨t, hvu, hvt⟩ := levi_of_le h hle
      have hlt : u.length + t.length < n := by
        have hlen := congrArg List.length hvu
        have hpos := List.length_pos_iff.mpr hu
        simp only [List.length_append] at hlen
        omega
      obtain ⟨w, p, s, hpu, hst⟩ := ih _ hlt (hvu.symm.trans hvt) rfl
      exact ⟨w, p, p + s, hpu, by rw [hvu, hpu, hst, List.replicate_add, List.flatten_append]⟩
  · rintro ⟨w, p, q, rfl, rfl⟩
    rw [← List.flatten_append, ← List.replicate_add, ← List.flatten_append, ← List.replicate_add,
      Nat.add_comm]

/-! ### Consequences -/

-- A word that commutes with a primitive word `u` is a power of `u`.
theorem exists_eq_flatten_replicate_of_isPrimitiveWord_of_append_comm {u v : List α}
    (hu : MetaMathlibExt.IsPrimitiveWord u) (h : u ++ v = v ++ u) :
    ∃ q : ℕ, v = (List.replicate q u).flatten := by
  obtain ⟨w, p, q, rfl, rfl⟩ := append_comm_iff_exists_flatten_replicate.mp h
  obtain rfl : p = 1 := hu.2 w p rfl
  exact ⟨q, by simp⟩

-- A letter is a primitive word.
theorem isPrimitiveWord_singleton (a : α) : MetaMathlibExt.IsPrimitiveWord [a] := by
  refine ⟨List.cons_ne_nil a [], fun v n h => ?_⟩
  have hlen := congrArg List.length h
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate_nat, List.length_cons,
    List.length_nil, Nat.zero_add] at hlen
  exact Nat.eq_one_of_mul_eq_one_right hlen

-- The word `List.replicate i a ++ [b]` with `b ≠ a` is primitive: `b` occurs in it once.
theorem isPrimitiveWord_replicate_append_singleton {a b : α} (hab : b ≠ a) (i : ℕ) :
    MetaMathlibExt.IsPrimitiveWord (List.replicate i a ++ [b]) := by
  classical
  refine ⟨by simp, fun v n h => ?_⟩
  have hcount := congrArg (List.count b) h
  simp only [List.count_flatten, List.map_replicate, List.sum_replicate_nat, List.count_append,
    List.count_replicate, beq_iff_eq, hab.symm, ↓reduceIte, List.count_cons_self, List.count_nil,
    Nat.zero_add] at hcount
  exact Nat.eq_one_of_mul_eq_one_right hcount

-- A word that commutes with a letter `a` is a power of `a`.
theorem exists_eq_replicate_of_append_comm_singleton {a : α} {v : List α}
    (h : [a] ++ v = v ++ [a]) : ∃ n : ℕ, v = List.replicate n a := by
  obtain ⟨n, hn⟩ :=
    exists_eq_flatten_replicate_of_isPrimitiveWord_of_append_comm (isPrimitiveWord_singleton a) h
  exact ⟨n, by rw [hn, List.flatten_replicate_singleton]⟩

end Cslib.AutomatedReasoning.StringConstraints
