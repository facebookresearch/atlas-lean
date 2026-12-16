/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.PCPUnary
public import Mathlib.Computability.Language

/-!
# The reverse and the opposite direction Post correspondence problems

For a finite list `P` of dominoes, a solution of the **reverse** problem is a nonempty sequence of
dominoes of `P` whose top word is the reversal of its bottom word. In the **opposite direction**
problem the bottom words are placed from right to left: a solution is a nonempty sequence
`d₁, …, dₖ` with top word `t₁ ⋯ tₖ = bₖ ⋯ b₁`.

Replacing the bottom word of every domino by its reversal (`reverseBottoms`) turns solutions of
one problem into solutions of the other and keeps their top words, so the two problems are
equivalent, also when the top word of a solution must lie in a given language (a filter).

Over an alphabet with at most one letter a word equals its reversal, so the reverse problem is the
Post correspondence problem itself, which is decidable there.

## Main results

- `IsReverseSolution`, `ReversePCP`, `IsOppositeSolution`, `OppositePCP` : the two problems.
- `exists_isOppositeSolution_iff`, `exists_isReverseSolution_iff`,
  `oppositePCP_iff_reversePCP_reverseBottoms`, `reversePCP_iff_oppositePCP_reverseBottoms` :
  the equivalence, with and without a filter on the top word.
- `reversePCP_iff_pcp_of_subsingleton`, `tm2Decidable_reversePCP_of_subsingleton` : the reverse
  problem over an alphabet with at most one letter is the Post correspondence problem, hence
  decidable.

## References

* B. Nagy, "Reverse Post correspondence problem and undecidability of $5' \to 3'$ string assembly
  systems", *Electronic Proceedings in Theoretical Computer Science* 451, pp. 245–260, 2026,
  doi:10.4204/EPTCS.451.17; read in arXiv:2608.24257v1: Section 3 (the two problems and their
  equivalence, Theorem 4) and Proposition 2 (the unary case) in Section 5.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Decidability.Post

variable {α : Type*}

/-- **Reverse PCP solution.** Let $P$ be a finite list of dominoes. A solution of the reverse Post
correspondence problem for $P$ is a nonempty sequence $s$ of dominoes, each occurring in $P$
(repetitions allowed), whose top word is the reversal of its bottom word:
$\mathrm{top}(s) = \mathrm{bottom}(s)^R$, where $x^R$ is the word $x$ read backwards.

Source: B. Nagy, "Reverse Post correspondence problem and undecidability of $5' \to 3'$ string
assembly systems", *Electronic Proceedings in Theoretical Computer Science* 451, pp. 245–260,
2026, doi:10.4204/EPTCS.451.17; read in arXiv:2608.24257v1, Section 3. -/
def IsReverseSolution (P s : List (Domino α)) : Prop :=
  s ≠ [] ∧ (∀ d ∈ s, d ∈ P) ∧ top s = (bottom s).reverse

/-- **The reverse Post correspondence problem.** A finite list $P$ of dominoes is a solvable
instance of the reverse Post correspondence problem when it has a reverse PCP solution: a nonempty
sequence of dominoes of $P$, repetitions allowed, whose top word is the reversal of its bottom
word.

Source: B. Nagy, "Reverse Post correspondence problem and undecidability of $5' \to 3'$ string
assembly systems", *Electronic Proceedings in Theoretical Computer Science* 451, pp. 245–260,
2026, doi:10.4204/EPTCS.451.17; read in arXiv:2608.24257v1, Section 3. -/
def ReversePCP (P : List (Domino α)) : Prop := ∃ s, IsReverseSolution P s

/-- **Opposite direction PCP solution.** Let $P$ be a finite list of dominoes. A solution of the
opposite direction Post correspondence problem for $P$ is a nonempty sequence
$s = (t_1, b_1), \ldots, (t_k, b_k)$ of dominoes, each occurring in $P$ (repetitions allowed),
whose top word equals its bottom words placed from right to left:
$t_1 t_2 \cdots t_k = b_k \cdots b_2 b_1$.

Source: B. Nagy, "Reverse Post correspondence problem and undecidability of $5' \to 3'$ string
assembly systems", *Electronic Proceedings in Theoretical Computer Science* 451, pp. 245–260,
2026, doi:10.4204/EPTCS.451.17; read in arXiv:2608.24257v1, Section 3. -/
def IsOppositeSolution (P s : List (Domino α)) : Prop :=
  s ≠ [] ∧ (∀ d ∈ s, d ∈ P) ∧ top s = bottom s.reverse

/-- **The opposite direction Post correspondence problem.** A finite list $P$ of dominoes is a
solvable instance of the opposite direction Post correspondence problem when some nonempty
sequence $(t_1, b_1), \ldots, (t_k, b_k)$ of dominoes of $P$, repetitions allowed, has
$t_1 t_2 \cdots t_k = b_k \cdots b_2 b_1$.

Source: B. Nagy, "Reverse Post correspondence problem and undecidability of $5' \to 3'$ string
assembly systems", *Electronic Proceedings in Theoretical Computer Science* 451, pp. 245–260,
2026, doi:10.4204/EPTCS.451.17; read in arXiv:2608.24257v1, Section 3. -/
def OppositePCP (P : List (Domino α)) : Prop := ∃ s, IsOppositeSolution P s

/-- **Reversing the bottom words.** For a finite sequence $s$ of dominoes, this is the sequence
obtained from $s$ by replacing every domino $(t, b)$ with $(t, b^R)$, where $b^R$ is the word $b$
read backwards; the order of the dominoes is unchanged.

Source: derived here. -/
def reverseBottoms (s : List (Domino α)) : List (Domino α) := s.map fun d ↦ (d.1, d.2.reverse)

@[simp] theorem reverseBottoms_reverseBottoms (s : List (Domino α)) :
    reverseBottoms (reverseBottoms s) = s := by
  simp [reverseBottoms, Function.comp_def]

@[simp] theorem reverseBottoms_eq_nil_iff {s : List (Domino α)} :
    reverseBottoms s = [] ↔ s = [] :=
  List.map_eq_nil_iff

@[simp] theorem top_reverseBottoms (s : List (Domino α)) : top (reverseBottoms s) = top s := by
  induction s with
  | nil => rfl
  | cons d s ih =>
    simp only [reverseBottoms, List.map_cons, top_cons] at ih ⊢
    rw [ih]

theorem bottom_reverseBottoms (s : List (Domino α)) :
    bottom (reverseBottoms s) = (bottom s.reverse).reverse := by
  induction s with
  | nil => rfl
  | cons d s ih =>
    simp only [reverseBottoms, List.map_cons, bottom_cons, List.reverse_cons, bottom_append,
      bottom_nil, List.append_nil, List.reverse_append] at ih ⊢
    rw [ih]

theorem mem_reverseBottoms {P : List (Domino α)} {d : Domino α} :
    d ∈ reverseBottoms P ↔ (d.1, d.2.reverse) ∈ P := by
  simp only [reverseBottoms, List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    simpa using he
  · intro h
    exact ⟨_, h, by simp⟩

theorem isReverseSolution_reverseBottoms_iff {P s : List (Domino α)} :
    IsReverseSolution (reverseBottoms P) (reverseBottoms s) ↔ IsOppositeSolution P s := by
  have hmem : (∀ d ∈ reverseBottoms s, d ∈ reverseBottoms P) ↔ ∀ d ∈ s, d ∈ P := by
    simp only [reverseBottoms, List.forall_mem_map]
    exact forall₂_congr fun d _ ↦ by simp
  simp only [IsReverseSolution, IsOppositeSolution, ne_eq, reverseBottoms_eq_nil_iff, hmem,
    top_reverseBottoms, bottom_reverseBottoms, List.reverse_reverse]

theorem isOppositeSolution_reverseBottoms_iff {P s : List (Domino α)} :
    IsOppositeSolution (reverseBottoms P) (reverseBottoms s) ↔ IsReverseSolution P s := by
  simpa using
    (isReverseSolution_reverseBottoms_iff (P := reverseBottoms P) (s := reverseBottoms s)).symm

/-- **The opposite direction PCP with a filter reduces to the reverse PCP with that filter.** Let
$P$ be a finite list of dominoes over an alphabet $\alpha$ and $L$ a language over $\alpha$, and
let $P'$ be $P$ with every domino $(t, b)$ replaced by $(t, b^R)$, where $b^R$ is $b$ read
backwards. Then some opposite direction PCP solution of $P$ has its top word in $L$ if and only if
some reverse PCP solution of $P'$ has its top word in $L$.

Source: B. Nagy, "Reverse Post correspondence problem and undecidability of $5' \to 3'$ string
assembly systems", *Electronic Proceedings in Theoretical Computer Science* 451, pp. 245–260,
2026, doi:10.4204/EPTCS.451.17; read in arXiv:2608.24257v1, Theorem 4 (equivalence of the two
problems, Section 3), which is stated without a filter; the filter on the top word is derived
here. -/
theorem exists_isOppositeSolution_iff (P : List (Domino α)) (L : Language α) :
    (∃ s, IsOppositeSolution P s ∧ top s ∈ L) ↔
      ∃ s, IsReverseSolution (reverseBottoms P) s ∧ top s ∈ L := by
  constructor
  · rintro ⟨s, hs, hL⟩
    exact ⟨reverseBottoms s, isReverseSolution_reverseBottoms_iff.mpr hs, by simpa using hL⟩
  · rintro ⟨s, hs, hL⟩
    rw [← reverseBottoms_reverseBottoms s] at hs hL
    exact ⟨reverseBottoms s, isReverseSolution_reverseBottoms_iff.mp hs, by simpa using hL⟩

/-- **The reverse PCP with a filter reduces to the opposite direction PCP with that filter.** Let
$P$ be a finite list of dominoes over an alphabet $\alpha$ and $L$ a language over $\alpha$, and
let $P'$ be $P$ with every domino $(t, b)$ replaced by $(t, b^R)$, where $b^R$ is $b$ read
backwards. Then some reverse PCP solution of $P$ has its top word in $L$ if and only if some
opposite direction PCP solution of $P'$ has its top word in $L$.

Source: B. Nagy, "Reverse Post correspondence problem and undecidability of $5' \to 3'$ string
assembly systems", *Electronic Proceedings in Theoretical Computer Science* 451, pp. 245–260,
2026, doi:10.4204/EPTCS.451.17; read in arXiv:2608.24257v1, Theorem 4 (equivalence of the two
problems, Section 3), which is stated without a filter; the filter on the top word is derived
here. -/
theorem exists_isReverseSolution_iff (P : List (Domino α)) (L : Language α) :
    (∃ s, IsReverseSolution P s ∧ top s ∈ L) ↔
      ∃ s, IsOppositeSolution (reverseBottoms P) s ∧ top s ∈ L := by
  simpa using (exists_isOppositeSolution_iff (reverseBottoms P) L).symm

/-- **The opposite direction PCP reduces to the reverse PCP.** Let $P$ be a finite list of
dominoes, and let $P'$ be $P$ with every domino $(t, b)$ replaced by $(t, b^R)$, where $b^R$ is
$b$ read backwards. Then $P$ is a solvable instance of the opposite direction Post correspondence
problem if and only if $P'$ is a solvable instance of the reverse Post correspondence problem.

Source: B. Nagy, "Reverse Post correspondence problem and undecidability of $5' \to 3'$ string
assembly systems", *Electronic Proceedings in Theoretical Computer Science* 451, pp. 245–260,
2026, doi:10.4204/EPTCS.451.17; read in arXiv:2608.24257v1, Theorem 4 (equivalence of the two
problems, Section 3). -/
theorem oppositePCP_iff_reversePCP_reverseBottoms (P : List (Domino α)) :
    OppositePCP P ↔ ReversePCP (reverseBottoms P) := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨reverseBottoms s, isReverseSolution_reverseBottoms_iff.mpr hs⟩
  · rintro ⟨s, hs⟩
    rw [← reverseBottoms_reverseBottoms s] at hs
    exact ⟨reverseBottoms s, isReverseSolution_reverseBottoms_iff.mp hs⟩

/-- **The reverse PCP reduces to the opposite direction PCP.** Let $P$ be a finite list of
dominoes, and let $P'$ be $P$ with every domino $(t, b)$ replaced by $(t, b^R)$, where $b^R$ is
$b$ read backwards. Then $P$ is a solvable instance of the reverse Post correspondence problem if
and only if $P'$ is a solvable instance of the opposite direction Post correspondence problem.

Source: B. Nagy, "Reverse Post correspondence problem and undecidability of $5' \to 3'$ string
assembly systems", *Electronic Proceedings in Theoretical Computer Science* 451, pp. 245–260,
2026, doi:10.4204/EPTCS.451.17; read in arXiv:2608.24257v1, Theorem 4 (equivalence of the two
problems, Section 3). -/
theorem reversePCP_iff_oppositePCP_reverseBottoms (P : List (Domino α)) :
    ReversePCP P ↔ OppositePCP (reverseBottoms P) := by
  simpa using (oppositePCP_iff_reversePCP_reverseBottoms (reverseBottoms P)).symm

/-! ### Alphabets with at most one letter -/

section Subsingleton

variable [Subsingleton α]

/-- **The unary reverse PCP is the PCP.** Let $\alpha$ be an alphabet with at most one letter.
A finite list $P$ of dominoes over $\alpha$ is a solvable instance of the reverse Post
correspondence problem if and only if it is a solvable instance of the Post correspondence
problem.

Source: B. Nagy, "Reverse Post correspondence problem and undecidability of $5' \to 3'$ string
assembly systems", *Electronic Proceedings in Theoretical Computer Science* 451, pp. 245–260,
2026, doi:10.4204/EPTCS.451.17; read in arXiv:2608.24257v1: the proof of Proposition 2 (the unary
case) in Section 5, for the alphabet with one letter; the reduction to the Post correspondence
problem is derived here. -/
theorem reversePCP_iff_pcp_of_subsingleton (P : List (Domino α)) : ReversePCP P ↔ PCP P := by
  have h : ∀ s : List (Domino α), (bottom s).reverse = bottom s := fun s ↦
    eq_of_length_eq (List.length_reverse)
  simp [ReversePCP, PCP, IsReverseSolution, IsSolution, h]

/-- **The unary reverse PCP is decidable.** Let $\alpha$ be an alphabet with at most one letter,
with a primitive recursive coding of its letters by natural numbers. Then the reverse Post
correspondence problem over $\alpha$ is decidable by a multi-stack machine: some multi-stack
Turing machine decides, for every finite list $P$ of dominoes over $\alpha$, whether some nonempty
sequence of dominoes of $P$, repetitions allowed, has a top word that is the reversal of its
bottom word.

Source: B. Nagy, "Reverse Post correspondence problem and undecidability of $5' \to 3'$ string
assembly systems", *Electronic Proceedings in Theoretical Computer Science* 451, pp. 245–260,
2026, doi:10.4204/EPTCS.451.17; read in arXiv:2608.24257v1: Proposition 2 (the unary case) in
Section 5, for the alphabet with one letter. -/
theorem tm2Decidable_reversePCP_of_subsingleton [Primcodable α] :
    TM2Decidable (ReversePCP (α := α)) := by
  have h : ReversePCP (α := α) = PCP :=
    funext fun P ↦ propext (reversePCP_iff_pcp_of_subsingleton P)
  rw [h]
  exact tm2Decidable_pcp_of_subsingleton

end Subsingleton

end Cslib.Decidability.Post
