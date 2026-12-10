# Recognizing completeness is undecidable for every calculus that extends the intuitionistic implicational calculus

Fix a finite signature $\Sigma \supseteq \{\to\}$ and a [$\Sigma$-calculus](../propositional-calculi-with-modus-ponens-and.md) $P_0$ with $\mathbf{Int}_{\{\to\}} \leq P_0$. Then recognizing completeness for $P_0$, which asks, given a $\Sigma$-calculus $P$ with $P \leq P_0$, whether $P_0 \leq P$, is undecidable: there is no decidable set $D$ of $\Sigma$-calculi such that, for every $\Sigma$-calculus $P$ with $P \leq P_0$, $P \in D$ if and only if $P_0 \leq P$.

The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number, and that a $\Sigma$-calculus is given by a finite list of its axioms, coded by a natural number through a coding computable in both directions: the code of a finite list of $\Sigma$-formulas is computable from the list, and from a number one can compute whether it codes such a list and, if it does, the list. A set $D$ of $\Sigma$-calculi is *decidable* when the set of codes of the lists whose members are exactly the axioms of a calculus in $D$ is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states: "**Theorem 2.7.** *Fix a signature $\Sigma \supseteq \{\to\}$ and a $\Sigma$-calculus $P_0 \geq \mathbf{Int}_{\{\to\}}$, then the problems of recognizing axiomatizations and completeness for $P_0$ are undecidable.*" (p. 4), where "**Problem** (Recognizing completeness). Given a propositional calculus $P$ such that $P \leq P_0$, determine whether $P_0 \leq P$." (p. 3), and "Let $\mathcal{V}$ be an infinite set of propositional variables." and "The signature $\Sigma$ is a finite set of connectives." (p. 2); its proof ends: "Since the halting problem of tag systems is undecidable by Theorem 3.2 and $P_{T,\omega,P_0} \leq P_0$ by Corollary 3.10, this completes the proof of undecidability of recognizing completeness." (p. 12). Bokov fixes an infinite set of propositional variables but specifies neither an enumeration nor a coding of finite axiom lists. This page uses the variables $p_0,p_1,\ldots$ and the coding stated above.

## Depends on

- [Propositional calculi with modus ponens and substitution](../propositional-calculi-with-modus-ponens-and.md)
- [Propositional Calculus](../../propositional-calculi-with-modus-ponens-and-subs/propositional-calculus.md)
- [Intuitionistic Implicational](../../propositional-calculi-with-modus-ponens-and-subs/intuitionistic-implicational.md)
- [Recognizes Completeness](../../propositional-calculi-with-modus-ponens-and-subs/recognizes-completeness.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The calculus of a tag system and a word](tag-system-calculus.md)
- [The calculus of a tag system and a word lies below P₀ and extends P₀ exactly when the tag system halts on the word](tag-system-calculus-and-halting.md)
- [Some tag system with deletion number 2 and appendants of length 1 to 3 has an undecidable halting problem](../../../../TheoryOfComputation/equivalence-of-models/tag-systems/a-2-tag-system-with-undecidable-halting.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- G. V. Bokov, "Undecidability of the problem of recognizing axiomatizations for propositional calculi with implication", *Logic Journal of the IGPL* 23(2):341–353, 2015, [doi:10.1093/jigpal/jzu047](https://doi.org/10.1093/jigpal/jzu047); read as [arXiv:1407.7010v1](https://arxiv.org/abs/1407.7010v1), the only arXiv version, titled there "Undecidability of the problem of recognizing axiomatizations for implicative propositional calculi", whose page, section and theorem numbers are used here: Section 2, pp. 2–4 (calculi, the problem of recognizing completeness and Theorem 2.7), the introduction to Section 3, p. 4, and Section 4, pp. 11–12.
