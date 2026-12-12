/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Yields
public import CSLibExt.Computability.Languages.ContextFree.Ambiguity
public import Mathlib.Computability.MyhillNerode
import Mathlib.Data.Set.Finite.Basic

/-! # Two binary blocks with a half-open bound on their lengths -/

@[expose] public section

namespace Cslib.Language

private abbrev wrapRule (a : Bool) (k : ℕ) (b : Bool) : ContextFreeRule Bool Bool :=
  ⟨a, (List.replicate k false).map Symbol.terminal ++ [.nonterminal b, .terminal true]⟩

private abbrev three := wrapRule false 3 false
private abbrev switchRule := wrapRule false 2 true
private abbrev two := wrapRule true 2 true
private abbrev stopRule : ContextFreeRule Bool Bool := ⟨true, []⟩

/-- **Binary blocks with a half-open length constraint.** A word has an initial block of $n$
zeros followed by $m$ ones, where $2m\le n<3m$; `false` denotes zero.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 5, Exercise 1(k), p.
19 (PDF p. 100),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a grammar for the two-block language with $2m≤n<3m$. The binary-list
language is defined here. -/
def intervalBlockLanguage : Language Bool :=
  {w | ∃ n m : ℕ, 2 * m ≤ n ∧ n < 3 * m ∧ w = List.replicate n false ++ List.replicate m true}

/-- **Grammar with triple and double zero prefixes.** The start symbol $S$ has alternatives
$000S1$ and $00T1$; the alternatives for $T$ are $00T1$ and the empty word.

Source: Productions chosen here for Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 5, “Context-Free Languages and Grammars”, Exercise 1(k), p. 19 (PDF p. 100). -/
abbrev intervalBlockGrammar : ContextFreeGrammar Bool where
  NT := Bool
  initial := false
  rules := {⟨false, [.terminal false, .terminal false, .terminal false, .nonterminal false,
      .terminal true]⟩,
    ⟨false, [.terminal false, .terminal false, .nonterminal true, .terminal true]⟩,
    ⟨true, [.terminal false, .terminal false, .nonterminal true, .terminal true]⟩, ⟨true, []⟩}

private abbrev blocks (n m : ℕ) := List.replicate n false ++ List.replicate m true

private theorem blocks_step (k n m : ℕ) :
    blocks (k + n) (m + 1) = List.replicate k false ++ (blocks n m ++ [true]) := by
  simp only [blocks, List.replicate_add k n, List.replicate_succ' (a := true), List.append_assoc]

private def phaseLang : Bool → Language Bool
  | false => intervalBlockLanguage
  | true => {w | ∃ m : ℕ, w = blocks (2 * m) m}

private theorem wrap_sound (a b : Bool) (k : ℕ)
    (h : ∀ w ∈ phaseLang b, List.replicate k false ++ (w ++ [true]) ∈ phaseLang a) :
    evalForm phaseLang (wrapRule a k b).output ≤ phaseLang a := by
  change evalForm phaseLang (_ ++ _) ≤ _
  rw [evalForm_append, evalForm_map_terminal]
  simp only [evalForm_cons, evalSymbol_nonterminal, evalSymbol_terminal, evalForm_nil, mul_one]
  intro w hw
  obtain ⟨_, rfl, _, htail, rfl⟩ := Language.mem_mul.mp hw
  obtain ⟨u, hu, _, rfl, rfl⟩ := Language.mem_mul.mp htail
  exact h u hu

private theorem phase_sound : IsValuation intervalBlockGrammar phaseLang := by
  intro r hr
  simp only [intervalBlockGrammar, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · apply wrap_sound false false 3
    rintro _ ⟨n, m, hlo, hhi, rfl⟩
    exact ⟨3 + n, m + 1, by omega, by omega, (blocks_step ..).symm⟩
  · apply wrap_sound false true 2
    rintro _ ⟨m, rfl⟩
    exact ⟨2 + 2 * m, m + 1, by omega, by omega, (blocks_step ..).symm⟩
  · apply wrap_sound true true 2
    rintro _ ⟨m, rfl⟩
    exact ⟨m + 1, by rw [← blocks_step]; congr 1; omega⟩
  · rintro w (rfl : w = [])
    exact ⟨0, rfl⟩

private abbrev Gen (a : Bool) (w : List Bool) := Yields intervalBlockGrammar [.nonterminal a] w

private theorem wrap_gen {a b : Bool} {k n m : ℕ}
    (hr : wrapRule a k b ∈ intervalBlockGrammar.rules)
    (h : Gen b (blocks n m)) : Gen a (blocks (k + n) (m + 1)) := by
  have hz (l : List Bool) : Yields intervalBlockGrammar (l.map Symbol.terminal) l :=
    yields_iff_derives.mpr (ContextFreeGrammar.Derives.refl _)
  rw [blocks_step]
  exact yields_of_rule hr ((hz _).append (h.append (.terminal _ .nil)))

private theorem inner_gen (m : ℕ) : Gen true (blocks (2 * m) m) := by
  induction m with
  | zero => exact yields_of_rule (g := intervalBlockGrammar) (r := stopRule) (by decide) .nil
  | succ m ih =>
    convert wrap_gen (a := true) (k := 2) (by decide) ih using 2
    omega

private theorem outer_gen (r s : ℕ) : Gen false (blocks (3*r + 2*(s+1)) (r+s+1)) := by
  induction r with
  | zero =>
    convert wrap_gen (a := false) (k := 2) (by decide) (inner_gen s) using 2 <;> omega
  | succ r ih =>
    convert wrap_gen (a := false) (k := 3) (by decide) ih using 2 <;> omega

/-- **Exact language of the interval-block grammar.** Its terminal words are precisely
$0^n1^m$ with $2m\le n<3m$, including the lower endpoint but not the upper one.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 5, Exercise 1(k), p.
19 (PDF p. 100),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a grammar subject to the half-open length constraint. The displayed
productions and their soundness and completeness proof are supplied here. -/
theorem intervalBlockGrammar_language : intervalBlockGrammar.language = intervalBlockLanguage := by
  apply le_antisymm (language_le_of_valuation phase_sound)
  rintro _ ⟨n, m, hlo, hhi, rfl⟩
  let r := n - 2*m
  let s := m - r - 1
  apply mem_language_iff_yields.mpr
  have hn : 3*r + 2*(s+1) = n := by dsimp [s, r]; omega
  have hm : r+s+1 = m := by dsimp [s, r]; omega
  simpa only [hn, hm] using outer_gen r s

/-- **Two blocks in the specified length interval form a context-free language.** There is
an ordinary CFG generating exactly $0^n1^m$ for $2m\le n<3m$.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 5, Exercise 1(k), p.
19 (PDF p. 100),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a grammar for this interval of block lengths. Context-freeness is proved
here with the explicit grammar. -/
theorem intervalBlockLanguage_isContextFree : intervalBlockLanguage.IsContextFree :=
  ⟨intervalBlockGrammar, intervalBlockGrammar_language⟩

/-- **Endpoint test for ordered binary blocks.** The word $0^n1^m$ belongs to the interval-block
language exactly if $2m\le n$ and $n<3m$.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 5, Exercise 1(k), p.
19 (PDF p. 100),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise specifies the lower-inclusive, upper-exclusive length constraint and asks for a
grammar. The membership test for ordered blocks is proved here. -/
theorem mem_intervalBlockLanguage_iff (n m : ℕ) :
    List.replicate n false ++ List.replicate m true ∈ intervalBlockLanguage ↔
      2 * m ≤ n ∧ n < 3 * m := by
  constructor
  · rintro ⟨p, q, hlo, hhi, he⟩
    have hz := congrArg (List.count false) he
    have ho := congrArg (List.count true) he
    obtain rfl : n = p := by simpa [List.count_append, List.count_replicate] using hz
    obtain rfl : m = q := by simpa [List.count_append, List.count_replicate] using ho
    exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨n, m, hlo, hhi, rfl⟩

/-- **The interval-block language is not regular.** No deterministic finite automaton accepts
exactly the binary words $0^n1^m$ satisfying $2m\le n<3m$.

Source: Additional result for the language in Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 5, “Context-Free Languages and Grammars”, Exercise 1(k), p. 19 (PDF p. 100);
the exercise requests a grammar. -/
theorem intervalBlockLanguage_not_isRegular : ¬ intervalBlockLanguage.IsRegular := by
  let zeros (i : ℕ) := List.replicate (2 * (i+1)) false
  have bound {i j : ℕ} (h : intervalBlockLanguage.leftQuotient (zeros i) =
      intervalBlockLanguage.leftQuotient (zeros j)) : i ≤ j := by
    have hi := (mem_intervalBlockLanguage_iff (2*(i+1)) (i+1)).mpr ⟨by omega, by omega⟩
    change List.replicate (i+1) true ∈ intervalBlockLanguage.leftQuotient (zeros i) at hi
    rw [h] at hi
    have hle := ((mem_intervalBlockLanguage_iff (2*(j+1)) (i+1)).mp hi).1
    omega
  have hinj : Function.Injective (intervalBlockLanguage.leftQuotient ∘ zeros) :=
    fun _ _ h => le_antisymm (bound h) (bound h.symm)
  intro hreg
  exact hreg.finite_range_leftQuotient.not_infinite
    ((Set.infinite_range_of_injective hinj).mono (Set.range_comp_subset_range ..))

private def keepNT : Symbol Bool Bool → Option Bool
  | .terminal _ => none
  | .nonterminal a => some a

private theorem nt_projection (p : List Bool) : (p.map Symbol.terminal).filterMap keepNT = [] := by
  induction p with
  | nil => rfl
  | cons a p ih => exact ih

private abbrev Rule := ContextFreeRule Bool Bool

private def traceShape : List Bool → List Rule → Prop
  | [], rs => rs = []
  | [true], rs => ∃ j, rs = List.replicate j two ++ [stopRule]
  | [false], rs => ∃ i j, rs = List.replicate i three ++ switchRule ::
      (List.replicate j two ++ [stopRule])
  | _ :: _ :: _, _ => True

-- Project away terminals. What remains is the switch from the first phase to the second,
-- followed by termination. No choice of rewrite positions is assumed here.
private theorem trace_shape {u w rs} (h : LeftDerivation intervalBlockGrammar u w rs) :
    traceShape (u.filterMap keepNT) rs := by
  induction h with
  | done w => rw [nt_projection]; rfl
  | @step p v w r rs hr _ ih =>
    simp only [List.filterMap_append, nt_projection, List.nil_append] at ih ⊢
    change traceShape (r.input :: v.filterMap keepNT) (r :: rs)
    cases hv : v.filterMap keepNT with
    | cons b bs => cases r.input <;> trivial
    | nil =>
      rw [hv, List.append_nil] at ih
      have hr' : r = three ∨ r = switchRule ∨ r = two ∨ r = stopRule := by
        change r ∈ ({three, switchRule, two, stopRule} : Finset Rule) at hr
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hr
      rcases hr' with rfl | rfl | rfl | rfl
      · obtain ⟨i, j, rfl⟩ := ih
        exact ⟨i + 1, j, by rw [List.replicate_succ]; rfl⟩
      · obtain ⟨j, rfl⟩ := ih
        exact ⟨0, j, rfl⟩
      · obtain ⟨j, rfl⟩ := ih
        exact ⟨j + 1, by rw [List.replicate_succ]; rfl⟩
      · obtain rfl : rs = [] := ih
        exact ⟨0, rfl⟩

private def emitted (a : Bool) (r : Rule) : ℕ := r.output.count (.terminal a)

private theorem trace_count {u w rs} (h : LeftDerivation intervalBlockGrammar u w rs) (a : Bool) :
    w.count a = u.count (.terminal a) + (rs.map (emitted a)).sum := by
  induction h with
  | done w => simp [List.count_map_of_injective _ _ (fun _ _ h => Symbol.terminal.inj h)]
  | @step p v w r rs hr _ ih =>
    simp only [List.count_append, List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte,
      Nat.add_zero, List.map_cons, List.sum_cons] at ih ⊢
    unfold emitted at ih ⊢
    omega

private theorem canonical_counts {w : List Bool} {i j : ℕ}
    (h : LeftDerivation intervalBlockGrammar [.nonterminal false] w
      (List.replicate i three ++ switchRule :: (List.replicate j two ++ [stopRule]))) :
    w.count false = 3 * i + 2 * j + 2 ∧ w.count true = i + j + 1 := by
  have hz := trace_count h false
  have ho := trace_count h true
  simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, List.sum_append,
    List.sum_replicate_nat, List.sum_cons, List.sum_nil] at hz ho
  change w.count false = 0 + (i * 3 + (2 + (j * 2 + (0 + 0)))) at hz
  change w.count true = 0 + (i * 1 + (1 + (j * 1 + (0 + 0)))) at ho
  omega

/-- **Unique leftmost rule trace.** For this interval-block grammar, no terminal word has two
leftmost derivations from the start using different sequences of productions.

Source: Additional property of the grammar chosen here for Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 5, “Context-Free Languages and Grammars”, Exercise 1(k), p. 19 (PDF p. 100);
the exercise requests a grammar. -/
theorem intervalBlockGrammar_not_isAmbiguous : ¬ IsAmbiguous intervalBlockGrammar := by
  rintro ⟨w, rs, ss, hne, h, g⟩
  obtain ⟨i, j, rfl⟩ := trace_shape h
  obtain ⟨k, l, rfl⟩ := trace_shape g
  obtain ⟨hz, ho⟩ := canonical_counts h
  obtain ⟨gz, go⟩ := canonical_counts g
  obtain rfl : i = k := by omega
  obtain rfl : j = l := by omega
  exact hne rfl

end Cslib.Language
