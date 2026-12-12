# Definite summation and integration of a ∂-finite function

Chyzak's extension of Zeilberger's fast algorithm: search for a telescoper whose order is raised until one is found, each order being decided by the indefinite algorithm with undetermined coefficients.

**Setting.** Let $\mathbb{O} = F(x_1, \dots, x_s)\langle \partial; \sigma, \delta \rangle\langle \partial'; \sigma', \delta' \rangle$ be a rational Ore algebra in two operators, with $\partial$ the operator summed or integrated over and $\partial'$ the one the telescoper is written in, and let $f$ be [$\partial$-finite](partial-finite-ore-ideal-closure.md).

**Problem (definite case).** Find a nonzero $P = \sum_{i=0}^{L} \eta_i\, \partial'^i$, whose coefficients $\eta_i$ do not depend on $x$, and some $Q$, with

$$P \cdot f = \partial \cdot (Q \cdot f).$$

**Algorithm.** Compute a left Gröbner basis of the annihilator and the finite basis of the quotient it determines. For $L = 0, 1, 2, \dots$: introduce undetermined $\eta_i$ and undetermined coefficients for $Q$ in that basis, reduce the equation modulo the Gröbner basis, solve the resulting first-order linear system for both families of unknowns at once, and return the pair when it is solvable; otherwise raise $L$.

**Theorem.** Under the hypotheses of the [indefinite case](indefinite-partial-finite-summation.md) — $\sigma$ invertible, and a decision algorithm for the rational solutions of linear equations over $F(x)$ — whenever a pair $(P, Q)$ satisfying the equation above exists, this algorithm terminates and returns one.

## Depends on

- [Indefinite summation and integration of a ∂-finite function](indefinite-partial-finite-summation.md)
- [Effective closure of ∂-finite ideals in rational Ore algebras](partial-finite-ore-ideal-closure.md)

## Proof depends on

- [Indefinite summation and integration of a ∂-finite function](indefinite-partial-finite-summation.md)

## Remarks

The source's claims beyond the statement above. "The existence of a non-trivial pair $(P,Q)$ is not guaranteed in general, but it is owing to [33, Lemma 4.1] in the (classical) holonomic setting and mutatis mutandis in the $q$-holonomic case" (Section 3.1). Its theorem ends "This is guaranteed to happen when $f$ is holonomic $\partial$-finite." On bounds: "even in the holonomic case, no bound on $L$ is known except for the case of $(q$-)proper-hypergeometric terms designed by Wilf and Zeilberger" (Section 3.1).

## Expansion

The theorem above is conditional: it says the search terminates when a pair exists, not that one exists. Existence is what the holonomic case supplies, through the result of Zeilberger that a nonzero operator free of the integration variable lies in the annihilator; a page for that existence statement, for holonomic $\partial$-finite functions, is what this result needs to become an unconditional termination theorem. No bound on the order is known outside the proper-hypergeometric case, so the loop's termination is not effective in the sense of a computable bound.

## Sources

- F. Chyzak, "An extension of Zeilberger's fast algorithm to general holonomic functions", *Discrete Mathematics* 217 (2000), 115–134, doi:[10.1016/S0012-365X(99)00259-9](https://doi.org/10.1016/S0012-365X(99)00259-9); read in the author's own copy at [specfun.inria.fr](https://specfun.inria.fr/chyzak/Publications/Chyzak-2000-EZF.pdf), which carries the journal's pagination 115–134, the publisher's page being inaccessible: Section 3, Algorithm 2 and the theorem stating its correctness, with Section 3.1 for the existence of a pair in the holonomic case.
