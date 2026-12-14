# Sabry–Felleisen: equational correspondence for CPS

Continuation-passing style loses no equational information: with the A-reductions added to the source calculus, two terms are provably equal exactly when their translations are.

**Theorem (Sabry and Felleisen, 1993).** Let $\lambda_v$ be the call-by-value lambda calculus, let $\lambda_v \mathcal{A}$ be its extension by the administrative (A-) reduction rules, and let $\overline{(\cdot)}$ be the call-by-value CPS translation with its inverse $\underline{(\cdot)}$ on the image. Then $\overline{(\cdot)}$ and $\underline{(\cdot)}$ form an equational correspondence between $\lambda_v \mathcal{A}$ and the $\beta\eta$-theory of the image of the translation: for all source terms $M, N$ one has $M =_{\lambda_v \mathcal{A}} N$ if and only if $\overline{M} =_{\beta\eta} \overline{N}$, and for all terms $P, Q$ in the image, $P =_{\beta\eta} Q$ if and only if $\underline{P} =_{\lambda_v \mathcal{A}} \underline{Q}$, with $\underline{\overline{M}} =_{\lambda_v \mathcal{A}} M$ and $\overline{\underline{P}} =_{\beta\eta} P$.

## Expansion

A formalization needs the A-reductions as a confluent and terminating rewriting system on source terms, the un-CPS map defined on the image grammar, and the two round-trip lemmas. The forward direction is a simulation of each A-reduction and each $\beta_v$ step by $\beta\eta$ steps on translations; the backward direction uses the inverse translation and the fact that $\beta\eta$ steps on the image correspond to source-level A- or $\beta_v$-steps.

The result is an equational correspondence rather than a mere soundness statement, so both round trips must be proved up to the respective theories, and the image grammar must be shown closed under $\beta\eta$ reduction.

Key unstated prerequisites needed before this node is ready for formalization:

- The A-reduction rules and their confluence and termination on source terms.
- The inverse (un-CPS) translation defined on the image grammar.
- Closure of the image grammar under $\beta\eta$-reduction, so that the correspondence is well defined.

## Depends on

- [Plotkin's simulation theorem, big-step form](cps-simulation.md)
- [Denotational correctness of the CPS translation (Meyer–Wand)](cps-correct.md)

## Proof depends on

- [Plotkin's simulation theorem, big-step form](cps-simulation.md)
- [Denotational correctness of the CPS translation (Meyer–Wand)](cps-correct.md)
- [Plotkin's simulation theorem for the call-by-name CPS translation](cbn-simulation.md)

## Sources

- A. Sabry and M. Felleisen, Reasoning about programs in continuation-passing style, LISP and Symbolic Computation 6(3–4) (1993), 289–360, [https://doi.org/10.1007/bf01019462](https://doi.org/10.1007/bf01019462) (main theorems).
