# The calculus of a tag system and a word lies below P₀ and extends P₀ exactly when the tag system halts on the word

Fix a finite signature $\Sigma \supseteq \{\to\}$ and a [$\Sigma$-calculus](../propositional-calculi-with-modus-ponens-and.md) $P_0$ with $\mathbf{Int}_{\{\to\}} \leq P_0$. Let $T$ be a [tag system](../../../../TheoryOfComputation/equivalence-of-models/tag-systems/tag-systems-and-cyclic-tag-systems.md) over the alphabet $\mathcal{A} = \{a_1, \dots, a_m\}$ that deletes $d$ letters at each step and whose appendants $\omega_1, \dots, \omega_m$ are nonempty words, let $\omega$ be a nonempty word over $\mathcal{A}$, and let $P_{T,\omega,P_0}$ be [the calculus of $T$ and $\omega$](tag-system-calculus.md), built as on that page with a variable $x^0$ that does not occur in the axioms of $P_0$ and variables $y$, $z$, $u$, which that page assumes distinct. The page assumes $d \geq 2$. Then:

1. $P_{T,\omega,P_0} \leq P_0$;
2. $T$ [halts](../../../../TheoryOfComputation/equivalence-of-models/tag-systems/halting-of-a-tag-system.md) on $\omega$ if and only if $P_0 \leq P_{T,\omega,P_0}$.

## Remarks

The source states: "More precisely, we fix any signature $\Sigma$ such that $\{\to\} \subseteq \Sigma$ and any $\Sigma$-calculus $P_0 \geq \mathbf{Int}_{\{\to\}}$. For a given tag system $T$ and a word $\omega$, we will construct a $\Sigma$-calculus $P = P_{T,\omega,P_0}$ such that $P \leq P_0$ and $T$ halts on the input word $\omega$ iff $P_0 \leq P$." (p. 4), and "**Corollary 3.10.** $P_{T,\omega,P_0} \leq P_0$." (p. 7). The step of the converse that uses the deletion number reads: "Now assume $P_0 \leq P_{T,\omega,P_0}$. Since $\mathbf{Int}_{\{\to\}} \leq P_0$, so by Lemma 3.6, we have $P_{T,\omega,P_0} \vdash \rhd \to \overrightarrow{\alpha}$ for every $\alpha$ such that $|\alpha| < d$. Hence $N_\omega < \infty$." (p. 12), where codes $\overrightarrow{\alpha}$ are defined for "a word $\alpha = a_{i_1} \dots a_{i_k} \in \mathcal{A}^+$" (p. 5). The source states its construction for every tag system; the page adds $d \geq 2$.

## Depends on

- [Propositional calculi with modus ponens and substitution](../propositional-calculi-with-modus-ponens-and.md)
- [Propositional Calculus](../../propositional-calculi-with-modus-ponens-and-subs/propositional-calculus.md)
- [Intuitionistic Implicational](../../propositional-calculi-with-modus-ponens-and-subs/intuitionistic-implicational.md)
- [The calculus of a tag system and a word](tag-system-calculus.md)
- [Tag systems and cyclic tag systems](../../../../TheoryOfComputation/equivalence-of-models/tag-systems/tag-systems-and-cyclic-tag-systems.md)
- [Halting of a tag system](../../../../TheoryOfComputation/equivalence-of-models/tag-systems/halting-of-a-tag-system.md)

## Proof depends on

- [Le iff derives axioms](../../propositional-calculi-with-modus-ponens-and-subs/le-iff-derives-axioms.md)

## Sources

- G. V. Bokov, "Undecidability of the problem of recognizing axiomatizations for propositional calculi with implication", *Logic Journal of the IGPL* 23(2):341–353, 2015, [doi:10.1093/jigpal/jzu047](https://doi.org/10.1093/jigpal/jzu047); read as [arXiv:1407.7010v1](https://arxiv.org/abs/1407.7010v1), the only arXiv version, titled there "Undecidability of the problem of recognizing axiomatizations for implicative propositional calculi", whose page, section and theorem numbers are used here: the introduction to Section 3, p. 4; Sections 3.2 to 3.5, pp. 5–11 (Lemmas 3.3 to 3.9, Corollary 3.10, Lemmas 3.11 to 3.17 and Corollaries 3.12 to 3.18); and Section 4, pp. 11–12.
