# Recognizing axiomatizations and extensions is undecidable for every calculus that extends the intuitionistic calculus of implication and conjunction

Fix a finite signature $\Sigma \supseteq \{\to, \wedge\}$ and a [$\Sigma$-calculus](../propositional-calculi-with-modus-ponens-and.md) $P_0$, over the propositional variables $p_0, p_1, \dots$, with $\mathbf{Int}(\to, \wedge) \leq P_0$, where $\mathbf{Int}(\to, \wedge)$ is the calculus with the following five axioms, in three distinct variables $p$, $q$ and $r$: $(\to 1)$ $p \to (q \to p)$, $(\to 2)$ $[p \to (q \to r)] \to [(p \to q) \to (p \to r)]$, $(\wedge 1)$ $p \wedge q \to p$, $(\wedge 2)$ $p \wedge q \to q$ and $(\wedge 3)$ $p \to (q \to p \wedge q)$, in which $\wedge$ binds more tightly than $\to$. Then neither recognizing axiomatizations for $P_0$ nor recognizing extensions of $P_0$ is decidable: the set of $\Sigma$-calculi $P$ with $P \sim P_0$ is not decidable, and the set of $\Sigma$-calculi $P$ with $P_0 \leq P$ is not decidable.

The page assumes that a $\Sigma$-calculus is given by a finite list of its axioms, coded by a natural number through a coding computable in both directions: the code of a finite list of $\Sigma$-formulas is computable from the list, and from a number one can compute whether it codes such a list and, if it does, the list. A set $D$ of $\Sigma$-calculi is *decidable* when the set of codes of the lists whose members are exactly the axioms of a calculus in $D$ is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states: "**Theorem 2.3.** *Fix a signature $\mathfrak{S} \supseteq \{\to, \wedge\}$ and a calculus $S_0 \geqslant \mathbf{Int}(\to, \wedge)$ in the signature $\mathfrak{S}$. Then the following problems are undecidable: (1) given a calculus $T$ in the signature $\mathfrak{S}$, determine whether $T \sim S_0$; (2) given a calculus $T$ in the signature $\mathfrak{S}$, determine whether $T \geqslant S_0$.*" (p. 4), with "$\mathbf{I} := \mathbf{Int}(\to, \wedge) = \{(\to 1), (\to 2), (\wedge 1), (\wedge 2), (\wedge 3)\}$" (p. 4) for the axioms of its Table 1 (p. 3); "The language we consider has a denumerable set of propositional variables $\{p_0, p_1, \dots\}$" and "By a calculus we mean a finite set $T$ of formulas (referred to as axioms of $T$); the rules of inference are always assumed to be the same, viz., modus ponens and substitution" and "Throughout the paper, we omit the outermost parentheses in formulas, and assume the customary priority of connectives, which allows us to omit even more parentheses." (p. 2); and, of Gladstone's results, "Moreover, Gladstone obtained the same result for every signature (i.e., a finite set of Boolean connectives), provided that implication is expressible in it." (p. 6). The source fixes no coding of calculi; the page adds the coding above.

The source's claims beyond the statement above. Bokov, reporting the theorem, states: "**Theorem 2.6** (Zolin, 2013). *Fix a signature $\Sigma \supseteq \{\wedge, \to\}$ and a $\Sigma$-calculus $P_0 \geq \mathbf{Int}_{\{\wedge,\to\}}$, then the problems of recognizing axiomatizations, extensions, and completeness for $P_0$ are undecidable.*" (p. 4).

## Depends on

- [Propositional calculi with modus ponens and substitution](../propositional-calculi-with-modus-ponens-and.md)
- [Propositional Calculus](../../propositional-calculi-with-modus-ponens-and-subs/propositional-calculus.md)
- [Recognizes Axiomatizations](../../propositional-calculi-with-modus-ponens-and-subs/recognizes-axiomatizations.md)
- [Recognizes Extensions](../../propositional-calculi-with-modus-ponens-and-subs/recognizes-extensions.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting of a tag system](../../../../TheoryOfComputation/equivalence-of-models/tag-systems/halting-of-a-tag-system.md)
- [Some tag system with deletion number 2 and appendants of length 1 to 3 has an undecidable halting problem](../../../../TheoryOfComputation/equivalence-of-models/tag-systems/a-2-tag-system-with-undecidable-halting.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Le iff derives axioms](../../propositional-calculi-with-modus-ponens-and-subs/le-iff-derives-axioms.md)

## Sources

- E. Zolin, "Undecidability of the problem of recognizing axiomatizations of superintuitionistic propositional calculi", *Studia Logica* 102(5):1021–1039, 2014, [doi:10.1007/s11225-013-9520-5](https://doi.org/10.1007/s11225-013-9520-5); read in the author's final draft of 24 September 2013, linked from his list of publications, in the [Internet Archive](http://web.archive.org/web/20240621085408/http://www.cs.man.ac.uk/~ezolin/pub/zolin_2014_SL.pdf), whose page and theorem numbers are used here: Section 2, pp. 2–4 (the language, calculi, Table 1 and Theorem 2.3), Section 3, p. 6 (signatures), Section 4, pp. 7–8 (tag systems, Theorem 4.2 and Wang's tag system), and Section 5, pp. 8–15 (the proof).
- G. V. Bokov, "Undecidability of the problem of recognizing axiomatizations for propositional calculi with implication", *Logic Journal of the IGPL* 23(2):341–353, 2015, [doi:10.1093/jigpal/jzu047](https://doi.org/10.1093/jigpal/jzu047); read as [arXiv:1407.7010v1](https://arxiv.org/abs/1407.7010v1), the only arXiv version, titled there "Undecidability of the problem of recognizing axiomatizations for implicative propositional calculi", whose page and theorem numbers are used here: Section 2, Theorem 2.6, p. 4.
