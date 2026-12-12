/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.RAMMachines
public import CSLibExt.Computability.Languages.ContextFree.Ambiguity
public import CSLibExt.Computability.Languages.ContextFree.EarleyStateSets
public import CSLibExt.Computability.Languages.ContextFree.Reduced
public import CSLibExt.Computability.Languages.ContextFree.Useful

/-!
# Time bounds for Earley acceptance on a random-access machine

The statements below bound the number of steps of a random-access machine
(`Cslib.Decidability.ramExecN`) that decides acceptance by the Earley recognizer
(`Cslib.Language.earleyAccepts g`), which holds of a word exactly when the word is in the language
of `g` (`Cslib.Language.earleyAccepts_iff`). The Earley chart (`Cslib.Language.EarleyChart`) is an
inductive closure, not a program, so the statements assert that *some* program decides acceptance
within the stated number of steps (`Cslib.Decidability.RAMDecidesWithin`). They do not say which
program; in particular they do not state that Earley's own procedure runs within these bounds.
Bounds on the sizes of the state sets of the Earley recognizer and on their completer steps are
proved in `CSLibExt.Computability.Languages.ContextFree.EarleyStateSets`.

## Main statements

* `Cslib.Language.exists_ramDecidesWithin_earleyAccepts_cubic`: for every grammar, some program
  decides acceptance within `O(n³)` steps on inputs of length `n`.
* `Cslib.Language.exists_ramDecidesWithin_earleyAccepts_quadratic_of_not_isAmbiguous`: for every
  unambiguous grammar whose nonterminals are all useful, some program decides acceptance within
  `O(n²)` steps on inputs of length `n`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Language

open Cslib.Decidability

/-- **Earley acceptance in cubic time on a RAM.** Let $T$ be a set of letters, finite or infinite,
and $g$ a context-free grammar over $T$, with no normal form assumed. There is a constant
$C \in \mathbb{N}$ such that for every coding $e : T \to \mathbb{N}$ of letters that separates the
terminals of $g$ (`Cslib.Language.SeparatesTerminals`), some RAM program decides
`Cslib.Language.earleyAccepts g`, that is membership in the language of $g$
(`Cslib.Language.earleyAccepts_iff`), for the coding $e$ (`Cslib.Decidability.RAMDecidesWithin`)
within $C (n + 1)^3$ steps on every input word of length $n$. The program is only asserted to
exist, and may depend on $g$ and $e$; the constant depends only on $g$.

Source: D. Grune and C. J. H. Jacobs, *Parsing Techniques: A Practical Guide*, Ellis Horwood,
Chichester, 1990; the authors' posting at
<https://dickgrune.com/Books/PTAPG_1st_Edition/BookBody.pdf>. Section 7.2.1.3 ("Space and time
requirements", p. 155) concludes that "the total amount of work involved in parsing a sentence of
length $n$ with the Earley algorithm is $O(n^3)$", for the parser of Section 7.2.1, which has no
empty productions; the annotation of Earley's paper in Section 13.4 (p. 276; also entry 46, in
Section 18.1.2, of the authors' complete annotated bibliography for the second edition,
<https://dickgrune.com/Books/PTAPG_2nd_Edition/CompleteList.pdf>) gives Earley's algorithm the
worst-case efficiency of the CYK algorithm, $O(n^3)$. The book counts work as actions of the
Scanner, Completer and Predictor (Section 7.2.1.1), not as steps of the machine of
`Cslib.Decidability.ramExecN`. -/
theorem_wanted exists_ramDecidesWithin_earleyAccepts_cubic {T : Type*} (g : ContextFreeGrammar T) :
    ∃ C : ℕ, ∀ e : T → ℕ, SeparatesTerminals g e → ∃ P : List RAMInstr,
      RAMDecidesWithin e P (earleyAccepts g) fun w ↦ C * (w.length + 1) ^ 3

/-- **Earley acceptance in quadratic time on a RAM, for reduced unambiguous grammars.** Let $T$ be
a set of letters, finite or infinite, and $g$ a context-free grammar over $T$ that is not
ambiguous (`Cslib.Language.IsAmbiguous`) and is reduced: every nonterminal that $g$ mentions,
that is its initial nonterminal and the left-hand side and every nonterminal of the right-hand side
of each of its productions (`Cslib.Language.grammarNTs g`), is useful
(`Cslib.Language.IsUseful`): it appears in some derivation of some sentence. Elements of the type
of nonterminals that $g$ does not mention are not constrained. There is a constant
$C \in \mathbb{N}$ such that for every coding $e : T \to \mathbb{N}$ of letters that separates the
terminals of $g$ (`Cslib.Language.SeparatesTerminals`), some RAM program decides
`Cslib.Language.earleyAccepts g`, that is membership in the language of $g$
(`Cslib.Language.earleyAccepts_iff`), for the coding $e$ (`Cslib.Decidability.RAMDecidesWithin`)
within $C (n + 1)^2$ steps on every input word of length $n$. The program is only asserted to
exist, and may depend on $g$ and $e$; the constant depends only on $g$.

Source: D. Grune and C. J. H. Jacobs, *Parsing Techniques: A Practical Guide*, Ellis Horwood,
Chichester, 1990; the authors' posting at
<https://dickgrune.com/Books/PTAPG_1st_Edition/BookBody.pdf>. Section 7.2.1.3 ("Space and time
requirements", p. 155) says of the Earley algorithm that "on any unambiguous grammar it will work
in $O(n^2)$", for the parser of Section 7.2.1, which has no empty productions; the annotation of
Earley's paper in Section 13.4 (p. 276; also entry 46, in Section 18.1.2, of the authors' complete
annotated bibliography for the second edition,
<https://dickgrune.com/Books/PTAPG_2nd_Edition/CompleteList.pdf>) says that "Earley's requires
$O(n^2)$ on unambiguous grammars". The source states this bound without proof. This statement
reads it on the book's "proper" grammars, which have neither non-productive nor non-reachable
non-terminals (Sections 4.2.3.3 and 4.2.3.4, p. 97), through the hypothesis that every
nonterminal is useful. The book counts work as actions of the Scanner, Completer and Predictor
(Section 7.2.1.1), not as steps of the machine of `Cslib.Decidability.ramExecN`. -/
theorem_wanted exists_ramDecidesWithin_earleyAccepts_quadratic_of_not_isAmbiguous {T : Type*}
    (g : ContextFreeGrammar T) (hamb : ¬ IsAmbiguous g)
    (hred : ∀ A ∈ grammarNTs g, IsUseful g A) :
    ∃ C : ℕ, ∀ e : T → ℕ, SeparatesTerminals g e → ∃ P : List RAMInstr,
      RAMDecidesWithin e P (earleyAccepts g) fun w ↦ C * (w.length + 1) ^ 2

end Cslib.Language
