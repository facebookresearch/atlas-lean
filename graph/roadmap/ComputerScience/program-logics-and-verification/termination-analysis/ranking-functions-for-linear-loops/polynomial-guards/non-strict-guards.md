# Termination on integer inputs is undecidable for non-strict polynomial guards

No multi-stack Turing machine decides $T_{\ge}$ on loop codes. Given a rational $N\times N$ matrix $A$ and $m$ rational polynomials $P_i$ in $N$ variables, the question is whether

$$
\forall x\in\mathbb Z^N\quad \exists k\in\mathbb N\quad \exists i\in\{1,\ldots,m\}\quad P_i(A^k x)<0.
$$

The positive integers $N,m$ vary with the loop, and there is no bound on the degrees. Starting at $k=0$, the loop continues as long as all guard values are nonnegative. Only the initial state must be integral. The decision predicate rejects malformed codes.

## Depends on

- [Termination on integer inputs for a linear loop with polynomial guards](termination-on-integer-inputs.md)
- [Multivariate polynomials over a commutative semiring](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Hilbert's tenth problem over the integers is undecidable](../../../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-z.md)
- [The halving loop of a polynomial terminates on integer inputs exactly when the polynomial has no integer root](halving-reduction.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability by multi-stack machines is closed under complement](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The statement is Xia and Zhang's Theorem 2, read only in the arXiv version (§2, the $P'_2$ paragraph and Theorem 2, p. 3), where it follows from Lemma 1 for the loop $P'_2$ (the linked halving-loop page) and the undecidability of Hilbert's tenth problem over the integers. Its arXiv listing gives no journal reference, and the journal edition was not read, so the page stays planned until a published edition of Theorem 2 and of the $P'_2$ paragraph is read at an exact locator. The proof also needs a total computable map from codes of inputs of Hilbert's tenth problem to loop codes: on a valid input it lists the terms of $t-f(x)^2$ in the variables $(x,t)$ with the halving matrix, and on an invalid input it returns a fixed loop that stops at once. A good expansion links a page for that map.

## Sources

- Bican Xia and Zhihai Zhang, [*Termination of Linear Programs with Nonlinear Constraints*](https://arxiv.org/pdf/0904.3588v1), arXiv:0904.3588v1 (2009), §2, Definition 1, loops $P'_1$ and $P'_2$ and Theorem 2, pp. 2–3, with the code convention of the termination predicate. Journal version: [*Journal of Symbolic Computation* 45(11) (2010), 1234–1249](https://doi.org/10.1016/j.jsc.2010.06.006) (not read; unverified).
