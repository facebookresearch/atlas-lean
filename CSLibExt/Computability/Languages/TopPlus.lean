/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumInferredRegularExpressionUnionFreeDefs

/-!
# Top-plus normal form for regular expressions

Every regular expression denotes a finite union of languages of union-free expressions.
Equivalence here means equality of the languages matched, not equality of syntax trees.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 2, Exercise 7(a–c), pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for
top-plus normalization over a finite alphabet and supplies three identities for use without proof.
The arbitrary-alphabet arguments here include finite-list extraction.
-/

@[expose] public section

namespace RegularExpression

open MetaMathlibExt.Complexity.NPComplete.MinimumInferredRegularExpressionUnionFree (UnionFree)
open scoped Computability

variable {α : Type*} {r s : RegularExpression α}

/-- **Top-level unions.**
A top-plus expression is a union-free expression or a binary union of top-plus expressions.

Source: J. Erickson, *Models of Computation*, Spring 2018, Lecture 2,
Exercise 7, p. 11 (definition), <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>,
for finite alphabets; the arbitrary-alphabet form is defined here. -/
inductive TopPlus : RegularExpression α → Prop
  | of_unionFree {r : RegularExpression α} : UnionFree r → TopPlus r
  | plus {r s : RegularExpression α} : TopPlus r → TopPlus s → TopPlus (r + s)

/-- **Concatenation of top-plus expressions.**
The concatenation of two top-plus expressions is equivalent to a top-plus expression.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 2, Exercise 7(a), p. 11,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for a
top-plus expression equivalent to the concatenation of two top-plus expressions. The
arbitrary-alphabet result is proved here. -/
theorem TopPlus.exists_topPlus_mul (hr : TopPlus r) (hs : TopPlus s) :
    ∃ t, TopPlus t ∧ (r * s).matches' = t.matches' := by
  induction hr with
  | @of_unionFree a hr =>
    induction hs with
    | @of_unionFree b hs => exact ⟨a * b, .of_unionFree ⟨hr, hs⟩, rfl⟩
    | plus _ _ ih₁ ih₂ =>
      obtain ⟨p, hp, ep⟩ := ih₁
      obtain ⟨q, hq, eq⟩ := ih₂
      exact ⟨p + q, hp.plus hq, (mul_add ..).trans (congrArg₂ (· + ·) ep eq)⟩
  | plus _ _ ih₁ ih₂ =>
    obtain ⟨p, hp, ep⟩ := ih₁
    obtain ⟨q, hq, eq⟩ := ih₂
    exact ⟨p + q, hp.plus hq, (add_mul ..).trans (congrArg₂ (· + ·) ep eq)⟩

/-- **Star of a union.**
Starring a union is equivalent to starring the concatenation of the two starred operands.

Source: J. Erickson, *Models of Computation*, Spring 2018, Lecture 2,
Exercise 7, p. 12 (identity after (c)), <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>,
for finite alphabets; the arbitrary-alphabet form is proved here. -/
theorem matches'_star_add (r s : RegularExpression α) :
    (r + s).star.matches' = (r.star * s.star).star.matches' := by
  let A := r.matches'
  let B := s.matches'
  change (A + B)∗ = (A∗ * B∗)∗
  apply le_antisymm
  · apply kstar_mono
    exact add_le (le_kstar.trans (le_mul_of_one_le_right' one_le_kstar))
      (le_kstar.trans (le_mul_of_one_le_left' one_le_kstar))
  · calc
      (A∗ * B∗)∗ ≤ ((A + B)∗ * (A + B)∗)∗ := by
        apply kstar_mono
        exact mul_le_mul' (kstar_mono (le_self_add ..)) (kstar_mono (le_add_self ..))
      _ = (A + B)∗ := by rw [kstar_mul_kstar, kstar_idem]

/-- **Union-free operand under a star.**
For a top-plus expression $r$, there is a union-free $s$ whose star is equivalent to $r^*$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 2, Exercise 7(b), p. 11,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for a
plus-free operand yielding an equivalent star when the given expression is top-plus. The
arbitrary-alphabet result is proved here. -/
theorem TopPlus.exists_unionFree_star (hr : TopPlus r) :
    ∃ s, UnionFree s ∧ r.star.matches' = s.star.matches' := by
  induction hr with
  | of_unionFree h => exact ⟨_, h, rfl⟩
  | plus _ _ ih₁ ih₂ =>
    obtain ⟨p, hp, ep⟩ := ih₁
    obtain ⟨q, hq, eq⟩ := ih₂
    exact ⟨p.star * q.star, ⟨hp, hq⟩, (matches'_star_add ..).trans
      (congrArg₂ (fun x y : Language α ↦ (x * y)∗) ep eq)⟩

/-- **Top-plus normal form.**
Every regular expression is equivalent to a top-plus expression over the same alphabet.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 2, Exercise 7(c), p. 12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for
an equivalent top-plus expression for every regular expression. The arbitrary-alphabet proof is
given here. -/
theorem exists_topPlus (r : RegularExpression α) : ∃ s, TopPlus s ∧ r.matches' = s.matches' := by
  induction r with
  | zero => exact ⟨0, .of_unionFree trivial, rfl⟩
  | epsilon => exact ⟨1, .of_unionFree trivial, rfl⟩
  | char a => exact ⟨char a, .of_unionFree trivial, rfl⟩
  | plus _ _ ih₁ ih₂ =>
    obtain ⟨p, hp, ep⟩ := ih₁
    obtain ⟨q, hq, eq⟩ := ih₂
    exact ⟨p + q, hp.plus hq, congrArg₂ (· + ·) ep eq⟩
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨p, hp, ep⟩ := ih₁
    obtain ⟨q, hq, eq⟩ := ih₂
    obtain ⟨t, ht, et⟩ := hp.exists_topPlus_mul hq
    exact ⟨t, ht, (congrArg₂ (· * ·) ep eq).trans et⟩
  | star _ ih =>
    obtain ⟨p, hp, ep⟩ := ih
    obtain ⟨s, hs, es⟩ := hp.exists_unionFree_star
    exact ⟨s.star, .of_unionFree hs, (congrArg KStar.kstar ep).trans es⟩

/-- **Finite union of union-free languages.**
The language of any regular expression is a finite union of languages of union-free expressions.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 2, Exercise 7(c), p. 12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The question asks for
an equivalent top-plus expression. Its formulation as a finite list of union-free expressions over
an arbitrary alphabet is derived here. -/
theorem exists_list_unionFree (r : RegularExpression α) :
    ∃ rs : List (RegularExpression α), (∀ s ∈ rs, UnionFree s) ∧
      r.matches' = (rs.map matches').sum := by
  obtain ⟨t, ht, e⟩ := r.exists_topPlus
  rw [e]
  clear e r
  induction ht with
  | @of_unionFree t h => exact ⟨[t], by simpa using h, by simp⟩
  | plus _ _ ih₁ ih₂ =>
    obtain ⟨ps, hp, ep⟩ := ih₁
    obtain ⟨qs, hq, eq⟩ := ih₂
    refine ⟨ps ++ qs, ?_, ?_⟩
    · intro u hu
      exact (List.mem_append.mp hu).elim (hp u) (hq u)
    · rw [matches'_add, ep, eq, List.map_append, List.sum_append]

end RegularExpression
