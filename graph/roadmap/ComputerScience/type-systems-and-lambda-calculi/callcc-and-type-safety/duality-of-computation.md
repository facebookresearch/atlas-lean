# Curien–Herbelin: the duality of computation

Terms, contexts and commands can be given equal status: in the symmetric calculus of the classical sequent calculus, call-by-name and call-by-value are mirror images of each other.

**Theorem (Curien and Herbelin, 2000).** Let $\overline{\lambda}\mu\tilde{\mu}$ be the calculus whose expressions are terms $v$, contexts $e$ and commands $\langle v \mid e \rangle$, with the binders $\mu \alpha. c$ on terms and $\tilde{\mu} x. c$ on contexts and the two critical reduction rules $\langle \mu \alpha. c \mid e \rangle \to c[e/\alpha]$ and $\langle v \mid \tilde{\mu} x. c \rangle \to c[v/x]$. The calculus types the classical sequent calculus, and the critical pair between the two rules is exactly the choice of evaluation order: giving priority to the first rule yields a confluent call-by-name subcalculus, giving priority to the second yields a confluent call-by-value subcalculus. The de Morgan involution exchanging terms with contexts, $\mu$ with $\tilde{\mu}$ and implication with subtraction is an isomorphism of the calculus that maps the call-by-name subcalculus onto the call-by-value subcalculus and conversely.

## Expansion

A formalization needs the three-sorted syntax, the typing rules in sequent-calculus form with two zones of hypotheses, and the two reduction relations obtained by orienting the critical pair. Confluence of each oriented subcalculus is proved separately, typically by a parallel-reduction argument.

The duality is then defined as a syntactic involution on expressions and types; the main lemma is that it preserves typing (exchanging the left and right zones) and transports one reduction relation to the other, which is checked rule by rule.

Key unstated prerequisites needed before this node is ready for formalization:

- The three-sorted syntax of terms, contexts and commands with its two substitution operations.
- Sequent-calculus typing with two zones, and subject reduction for both orientations.
- The de Morgan involution on expressions and types, with its preservation of typing and reduction.

## Depends on

- [Callcc has the type of Peirce's law](peirce.md)

## Proof depends on

- [Callcc has the type of Peirce's law](peirce.md)
- [Type safety of exceptions and continuations, and Griffin's correspondence](../type-soundness/type-safety-of-exceptions-and-continuations-and.md)
- [Plotkin's simulation theorem, big-step form](../../programming-language-semantics/continuation-passing-style-translation/cps-simulation.md)

## Sources

- P.-L. Curien and H. Herbelin, The duality of computation, Proceedings of the 5th ACM International Conference on Functional Programming (2000), 233–243, [https://doi.org/10.1145/351240.351262](https://doi.org/10.1145/351240.351262) (main theorems).
