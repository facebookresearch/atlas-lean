/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.TheoryOfComputation.ChomskySchutzenberger
public import Mathlib.Computability.RegularExpressions
import Mathlib.Computability.MyhillNerode
import Cslib.Computability.Languages.RegularLanguage

/-!
# Balanced parentheses are not regular

After $m$ opening parentheses, a suffix of $n$ closing parentheses completes a Dyck word
exactly when $m=n$. Thus no two all-opening prefixes have the same set of accepting suffixes.
-/

public section

namespace Cslib.ChomskySchutzenbergerWanted

private theorem count_open_eq_count_close {k : ℕ} {w : List (Fin k × Bool)} (h : IsDyckWord w) :
    w.countP (·.2) = w.countP (fun a => !a.2) := by
  induction h with
  | nil => rfl
  | append _ _ ihu ihv => simp [List.countP_append, ihu, ihv]
  | wrap _ ih => simp [ih]

private theorem nested_mem_iff (m n : ℕ) :
    List.replicate m (0, true) ++ List.replicate n (0, false) ∈ dyckLanguage 1 ↔ m = n := by
  constructor
  · intro h
    simpa [List.countP_replicate] using count_open_eq_count_close h
  · rintro rfl
    induction m with
    | zero => exact IsDyckWord.nil
    | succ m ih =>
      rw [List.replicate_succ, List.replicate_add m 1, List.cons_append, ← List.append_assoc]
      exact IsDyckWord.wrap ih

/-- **Nonregularity of balanced parentheses.** No deterministic finite automaton recognizes
$D_1$, the language over one opening and one closing parenthesis in which every close matches
an earlier unmatched open and no open remains unmatched at the end.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The nonregularity proof for one kind of
balanced parenthesis is given here. -/
theorem not_isRegular_dyckLanguage_one : ¬ (dyckLanguage 1).IsRegular := by
  intro hreg
  let q (n : ℕ) := (dyckLanguage 1).leftQuotient (List.replicate n (0, true))
  have hinj : Function.Injective q := by
    intro m n h
    have hn : List.replicate n (0, false) ∈ q n := (nested_mem_iff n n).2 rfl
    rw [← h] at hn
    exact (nested_mem_iff m n).1 hn
  apply Set.infinite_of_injective_forall_mem hinj _ hreg.finite_range_leftQuotient
  exact fun n => ⟨_, rfl⟩

/-- **No regular expression for balanced parentheses.** No regular expression over the two symbols
$\langle$ and $\rangle$ matches exactly the balanced strings: every closing parenthesis must
match an earlier unmatched opening parenthesis, and none may remain open at the end.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. A. Maheshwari and M. Smid, *Introduction
to Theory of Computation* (29 August 2024), Theorem 2.8.1, p. 57,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The theorem
characterizes regular languages by regular expressions. The exclusion of every regular
expression for this particular language is proved here. -/
theorem not_exists_regex_dyckLanguage_one :
    ¬ ∃ r : RegularExpression (Fin 1 × Bool), r.matches' = dyckLanguage 1 := by
  rintro ⟨r, hr⟩
  exact not_isRegular_dyckLanguage_one (hr ▸ Cslib.Language.IsRegular.regex r)

end Cslib.ChomskySchutzenbergerWanted
