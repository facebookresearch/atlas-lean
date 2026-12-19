# Accattoli–Dal Lago: leftmost-outermost beta is a reasonable cost model

Counting leftmost-outermost beta steps is a reasonable time measure: a machine can normalize a term in time polynomial in that count and in the term size, so the lambda calculus and Turing machines agree up to polynomials.

**Theorem (Accattoli and Dal Lago, 2016).** For a closed untyped lambda term $M$, let $n$ be the number of steps of the leftmost-outermost $\beta$-reduction of $M$ to its normal form (defined when that reduction terminates) and let $|M|$ be the size of $M$. There is an algorithm, implementable on a deterministic Turing machine, that given $M$ computes a compact (shared) representation of the normal form of $M$ in time polynomial in $n$ and $|M|$; conversely any Turing machine running in time $t$ can be simulated by a lambda term whose leftmost-outermost reduction takes a number of steps polynomial in $t$. Hence the leftmost-outermost step count is an invariant cost model for the lambda calculus in the sense of the invariance thesis.

## Expansion

A formalization proceeds through a linear substitution calculus with explicit sharing: the useful fragment of the leftmost-outermost strategy is simulated step by step by a machine on terms with explicit substitutions, and the number of machine transitions is shown to be bounded by a polynomial in the number of useful beta steps. Two lemmas carry the argument: a high-level implementation theorem relating the strategy to the sharing calculus, and a low-level complexity analysis bounding the size of intermediate terms.

The converse simulation is the standard encoding of Turing machines as lambda terms, with the leftmost-outermost strategy chosen so that each machine step costs a constant number of beta steps.

Key unstated prerequisites needed before this node is ready for formalization:

- The leftmost-outermost reduction strategy and its normalization property for normalizing terms.
- A linear substitution calculus with explicit sharing and its cost-preserving simulation of beta steps.
- The notion of an invariant (reasonable) cost model and the polynomial relation to Turing machine time.

## Depends on

- [The standardization theorem](../beta-reduction-and-confluence/standardization-theorem.md)
- [Church–Rosser theorem for β-reduction](../beta-reduction-and-confluence/church-rosser-theorem-for-beta-reduction.md)

## Proof depends on

- [The standardization theorem](../beta-reduction-and-confluence/standardization-theorem.md)
- [Church–Rosser theorem for β-reduction](../beta-reduction-and-confluence/church-rosser-theorem-for-beta-reduction.md)
- [Head normal forms and solvable terms](../solvability-and-bohm-s-theorem/head-normal-forms-and-solvable-terms.md)

## Sources

- B. Accattoli and U. Dal Lago, (Leftmost-outermost) beta reduction is invariant, indeed, Logical Methods in Computer Science 12(1) (2016), 4:1–4:46, [https://doi.org/10.2168/lmcs-12(1:4)2016](https://doi.org/10.2168/lmcs-12(1:4)2016) (main theorem).
