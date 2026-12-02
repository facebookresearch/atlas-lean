# The cover construction and disjunctive formulas of the modal μ-calculus

Disjunctive formulas are a normal form for the modal μ-calculus in which conjunction is used only in a tightly controlled way, through a construction that says exactly which formulas the successors of a state cover.

Formulas of the multimodal μ-calculus over propositional letters $p$, variables $X$ and actions $a$ are built from $p$, $\neg p$ and $X$ by $\vee$, $\wedge$, $\langle a\rangle$, $[a]$, $\mu X$ and $\nu X$, with negation only on propositional letters; they are interpreted on transition systems with one accessibility relation for each action, as in the [one-relation case](../sat.md). Variables, propositional letters and their negations are *literals*.

For an action $a$ and a finite set $A$ of formulas, the *cover construction* $a \to A$ abbreviates

$$\bigwedge_{\alpha \in A} \langle a\rangle\alpha \;\wedge\; [a]\bigvee A ,$$

with the empty conjunction read as $\top$ and the empty disjunction as $\bot$: a state satisfies $a \to A$ when every formula of $A$ holds at some $a$-successor and every $a$-successor satisfies some formula of $A$. Ordinary modalities are expressible: $\langle a\rangle\alpha$ is equivalent to $a \to \{\alpha, \top\}$ and $[a]\alpha$ to $(a \to \{\alpha\}) \vee (a \to \emptyset)$.

The set of *disjunctive formulas* is the smallest set such that

1. every variable is disjunctive;
2. if $\alpha$ and $\beta$ are disjunctive, so is $\alpha \vee \beta$; if moreover $X$ occurs only positively in $\alpha$ and never in a context $X \wedge \gamma$, then $\mu X.\alpha$ and $\nu X.\alpha$ are disjunctive;
3. a conjunction $\alpha_1 \wedge \dots \wedge \alpha_n$ is disjunctive when each $\alpha_i$ is a literal or a formula $a \to A$ with $A$ a finite set of disjunctive formulas, and for each action $a$ at most one conjunct has the form $a \to A$.

For example, "$q$ holds almost always" along $a$-paths is the disjunctive formula $\mu X.\big((a \to \{X\}) \vee \nu Y.(q \wedge a \to \{Y\})\big)$. In the handbook account of Bradfield and Stirling the same normal form appears as automaton normal form, written with the abbreviation $(a)\Gamma$ for $a \to \Gamma$, with the remark that Walukiewicz calls these formulas disjunctive; formulas in automaton normal form are weakly aconjunctive.

## Depends on

- [Formulas of the modal μ-calculus](../mu-formula.md)
- [Satisfaction in the modal μ-calculus](../sat.md)

## Proof depends on

None.

## Expansion

The existing μ-calculus pages use a single modality and de Bruijn variables; a multimodal version of the syntax and satisfaction pages would make the action-indexed construction a direct dependency. The two expressibility equivalences of Remark 2.6 are small lemmas for their own pages.

## Sources

- D. Janin and I. Walukiewicz, "Automata for the modal μ-calculus and related results", MFCS 1995, LNCS 969, 552–562; read in the extended version, BRICS Report RS-95-27 ([doi:10.7146/brics.v2i27.19929](https://doi.org/10.7146/brics.v2i27.19929)), whose numbering is cited here: Section 2 (syntax and semantics of the multimodal μ-calculus), Definition 2.5 and Remark 2.6 (the construction $a \to A$ and the expressibility of $\langle a\rangle$ and $[a]$), Definition 4.1 and Remark 4.2 (disjunctive formulas and the examples).
- J. Bradfield and C. Stirling, "Modal mu-calculi", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Elsevier, 2007, 721–756, [doi:10.1016/S1570-2464(07)80015-2](https://doi.org/10.1016/S1570-2464%2807%2980015-2); read in the authors' copy ([open copy](https://www.pure.ed.ac.uk/ws/files/16483207/Modal_Mu_Calculi.pdf)), whose numbering is cited here: Section 5.4 (automaton normal form, the abbreviation $(a)\Gamma$, the sublogic of anf formulas, footnote 4 identifying them with Walukiewicz's disjunctive formulae, and weak aconjunctivity).
