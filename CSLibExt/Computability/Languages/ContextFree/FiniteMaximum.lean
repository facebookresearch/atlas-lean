/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.CYK
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic

/-! # Maximum word length for finite languages in Chomsky normal form -/

@[expose] public section

namespace Cslib.Language

variable {T : Type*} {g : ContextFreeGrammar T}

private abbrev From (g : ContextFreeGrammar T) (A : g.NT) (w : List T) :=
  Yields g [.nonterminal A] w

private def Limits (g : ContextFreeGrammar T) (A : g.NT) (m : ℕ) :=
  ∀ w, From g A w → w.length ≤ m

private abbrev Bounded (g : ContextFreeGrammar T) (A : g.NT) := ∃ m, Limits g A m

-- Unbounded, unreachable nonterminals need not be removed. Their assigned value is immaterial.
private noncomputable def ceiling (g : ContextFreeGrammar T) (A : g.NT) : ℕ := by
  classical
  exact if h : Bounded g A then Nat.find h else 0

private theorem ceiling_spec {A : g.NT} (h : Bounded g A) : Limits g A (ceiling g A) := by
  classical
  simpa [ceiling, h] using Nat.find_spec h

private theorem child_ceiling {A B : g.NT} (ha : 0 < ceiling g A)
    (h : ∀ w, From g B w → w.length < ceiling g A) : Bounded g B ∧ ceiling g B < ceiling g A := by
  classical
  have hb : Limits g B (ceiling g A - 1) := fun w hw => by have := h w hw; omega
  have hex : Bounded g B := ⟨_, hb⟩
  refine ⟨hex, ?_⟩
  have hl : Nat.find hex ≤ ceiling g A - 1 := Nat.find_min' hex hb
  rw [ceiling, dite_eq_left hex]
  omega

private noncomputable def below [Fintype g.NT] (A : g.NT) : Finset g.NT :=
  Finset.univ.filter fun B => ceiling g B < ceiling g A

private theorem below_lt [Fintype g.NT] {A B : g.NT} (h : ceiling g B < ceiling g A) :
    (below B).card < (below A).card := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (show below B ⊆ below A from fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hx).2 h⟩)).mpr
  exact ⟨B, by simp [below, h], by simp [below]⟩

-- In a productive binary split each child has a nonempty sibling. Substituting any other
-- yield for that child gives another yield of the parent, so its ceiling is strictly smaller.
private theorem length_bound [Fintype g.NT] (hg : IsChomskyNormalForm g) (n : ℕ) :
    ∀ A : g.NT, (below A).card ≤ n → Bounded g A → ∀ w, From g A w → w.length ≤ 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hn hb w hw
    by_cases he : w = []
    · simp [he]
    obtain ⟨r, hr, hi, ⟨a, -, rfl⟩ | ⟨B, C, x, y, hout, rfl, hx, hy, hB, hC⟩⟩ :=
      (yields_nonterminal_iff_of_ne_nil hg he).mp hw
    · exact Nat.two_pow_pos n
    have combine {u v} (hu : From g B u) (hv : From g C v) : From g A (u ++ v) :=
      yields_nonterminal_singleton_iff.mpr ⟨r, hr, hi, hout ▸ hu.append hv⟩
    have hA := ceiling_spec hb
    have hp : 0 < ceiling g A := lt_of_lt_of_le (List.length_pos_iff.mpr he) (hA _ hw)
    have hxl := List.length_pos_iff.mpr hx
    have hyl := List.length_pos_iff.mpr hy
    have ⟨bb, hba⟩ := child_ceiling (B := B) hp fun u hu => by
      have h := hA _ (combine hu hC)
      rw [List.length_append] at h
      omega
    have ⟨bc, hca⟩ := child_ceiling (B := C) hp fun v hv => by
      have h := hA _ (combine hB hv)
      rw [List.length_append] at h
      omega
    have lb := below_lt hba
    have lc := below_lt hca
    cases n with
    | zero => omega
    | succ n =>
      have hxb := ih n (by omega) B (by omega) bb x hB
      have hyb := ih n (by omega) C (by omega) bc y hC
      rw [List.length_append, pow_succ]; omega

/-- **Maximum word length in a finite CNF language.**
Let a context-free grammar have $N$ nonterminals, with $N$ finite, and an arbitrary terminal
alphabet. Each production yields either two nonterminals or a single terminal, except that
the initial symbol $S$ may have an empty production if $S$ never occurs in a right-hand side.
If the generated language is finite, each of its words $w$ satisfies
$|w|\le 2^{\max\{N-1,0\}}$, where natural subtraction is truncated at zero. The bound includes
the empty word when generated; the language itself need not be nonempty.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, Exercise 3.11, first part, p. 136, and Lemma 3.8.2, p. 125,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
For a finite language of positive maximum length $k$, the exercise asks for more than $\log_2 k$
variables in CNF. The lemma bounds a nonempty yield by $2^{h-1}$ for tree height $h$ in edges.
The per-word bound in terms of the nonterminal count, including empty words when allowed, is
proved here. -/
theorem IsChomskyNormalForm.length_le_of_finite [Fintype g.NT] (hg : IsChomskyNormalForm g)
    (hfin : Set.Finite g.language) {w : List T} (hw : w ∈ g.language) :
    w.length ≤ 2 ^ (Fintype.card g.NT - 1) := by
  classical
  apply length_bound hg _ g.initial _ _ w (mem_language_iff_yields.mp hw)
  · have hs : below g.initial ⊂ (Finset.univ : Finset g.NT) :=
      (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
        ⟨g.initial, Finset.mem_univ _, by simp [below]⟩
    have hc := Finset.card_lt_card hs
    rw [Finset.card_univ] at hc
    omega
  · refine ⟨hfin.toFinset.sup List.length, fun v hv => Finset.le_sup ?_⟩
    exact hfin.mem_toFinset.mpr (mem_language_iff_yields.mpr hv)

/-- **One nonterminal suffices for any finite language.**
For a finite language $L$ over any terminal alphabet there exists an ordinary context-free
grammar generating exactly $L$, whose only nonterminal is the initial symbol $S$. Its rules
are exactly $S\to w$ for $w\in L$, regarding the letters of $w$ as terminal symbols. This
allows an empty production when $\varepsilon\in L$ and no productions when $L=\varnothing$.
The grammar is not required to be in Chomsky normal form.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, Exercise 3.11, second part, p. 136,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The exercise asks for a grammar with one variable for a finite language. The grammar with one
start production per word and its correctness, including the empty cases, are supplied here. -/
theorem exists_single_nonterminal_grammar_of_finite {L : Language T} (hL : Set.Finite L) :
    ∃ g : ContextFreeGrammar T, (∀ A : g.NT, A = g.initial) ∧ g.language = L ∧
      ∀ r, r ∈ g.rules ↔ ∃ w ∈ L, r = ⟨g.initial, w.map .terminal⟩ := by
  classical
  let rule (w : List T) : ContextFreeRule T Unit := ⟨(), w.map .terminal⟩
  let G : ContextFreeGrammar T := ⟨Unit, (), hL.toFinset.image rule⟩
  have rules (r : ContextFreeRule T G.NT) :
      r ∈ G.rules ↔ ∃ w ∈ L, r = ⟨G.initial, w.map .terminal⟩ := by
    change r ∈ hL.toFinset.image rule ↔ _
    rw [Finset.mem_image]
    simp only [hL.mem_toFinset, eq_comm (a := r)]
    rfl
  refine ⟨G, fun _ => rfl, le_antisymm ?_ ?_, rules⟩
  · apply language_le_of_valuation (V := fun _ => L)
    intro r hr
    obtain ⟨w, hw, rfl⟩ := (rules r).mp hr
    rw [evalForm_map_terminal]
    exact fun _ he => he ▸ hw
  · intro w hw
    have hr := (rules ⟨G.initial, w.map .terminal⟩).mpr ⟨w, hw, rfl⟩
    exact mem_language_iff_yields.mpr (yields_of_rule hr (yields_iff_derives.mpr (.refl _)))

end Cslib.Language
