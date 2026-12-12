# Definite summation and integration of a ∂-finite function

Chyzak's extension of Zeilberger's fast algorithm: search for a telescoper of increasing order, deciding each order by solving for the telescoper's coefficients and the certificate together.

**Setting.** Let $\mathbb{O} = F(x_1, \dots, x_s)[\partial; \sigma, \delta][\partial'; \sigma', \delta']$ be an Ore algebra in two operators over a field $F$, where $\partial$ is the operator summed or integrated over and $\partial'$ the one the telescoper is written in, and where $\partial$ commutes with the elements of $F$ but not with the $x_i$. Let $f$ be [$\partial$-finite](partial-finite-ore-ideal-closure.md).

**Problem.** Find a nonzero $P = \sum_{i=0}^{L} \eta_i\, \partial'^i$, whose coefficients $\eta_i \in F$ do not depend on $x$, together with $Q \in \mathbb{O}$, such that

$$P \cdot f = \partial \cdot (Q \cdot f).$$

**Algorithm.** Compute a left Gröbner basis of $\operatorname{Ann} f$ and the finite basis of the quotient it determines. For $L = 0, 1, 2, \dots$: introduce undetermined $\eta_i$ and undetermined coefficients for $Q$ in that basis, reduce the equation modulo the Gröbner basis, [solve the resulting system for both families at once](parametrized-indefinite-partial-finite-summation.md), and return the pair if it is solvable; otherwise raise $L$.

**Theorem.** Suppose $\sigma$ is invertible and $F(x)$ admits a decision algorithm giving all solutions in $F(x)$ of linear equations over $F(x)[\partial; \sigma, \delta]$. If a pair $(P, Q)$ satisfying the equation above exists, this algorithm terminates and returns one.

## Depends on

- [Antiderivatives with undetermined parameters](parametrized-indefinite-partial-finite-summation.md)
- [Effective closure of ∂-finite ideals in rational Ore algebras](partial-finite-ore-ideal-closure.md)

## Proof depends on

- [Antiderivatives with undetermined parameters](parametrized-indefinite-partial-finite-summation.md)

## Remarks

The source's claims beyond the statement above. "The existence of a non-trivial pair $(P,Q)$ is not guaranteed in general, but it is owing to [33, Lemma 4.1] in the (classical) holonomic setting and mutatis mutandis in the $q$-holonomic case" (Section 3.1, p. 126), its reference [33] being Zeilberger's 1990 paper. Its theorem ends "This is guaranteed to happen when $f$ is holonomic $\partial$-finite." On bounds: "even in the holonomic case, no bound on $L$ is known except for the case of $(q$-)proper-hypergeometric terms designed by Wilf and Zeilberger" (Section 3.1, p. 126).

## Expansion

The theorem is conditional: the search terminates when a pair exists, and existence is not part of it. For holonomic $\partial$-finite functions the source obtains existence from Zeilberger's Lemma 4.1, which it cites rather than proves; a page stating that existence is what would make termination unconditional in the holonomic case. No bound on the order is known outside the proper-hypergeometric case, so the loop terminates without a computable bound.

## Sources

- F. Chyzak, "An extension of Zeilberger's fast algorithm to general holonomic functions", *Discrete Mathematics* 217 (2000), 115–134, doi:[10.1016/S0012-365X(99)00259-9](https://doi.org/10.1016/S0012-365X(99)00259-9); the published article was read, in the author's copy of the publisher's typeset version at [specfun.inria.fr](https://specfun.inria.fr/chyzak/Publications/Chyzak-2000-EZF.pdf): Section 3, Algorithm 2 (p. 125) and the theorem of Section 3.1 (p. 126), with p. 126 for the simultaneous solution and for the quoted remarks.
- D. Zeilberger, "A holonomic systems approach to special functions identities", *Journal of Computational and Applied Mathematics* 32 (1990), 321–368, doi:[10.1016/0377-0427(90)90042-X](https://doi.org/10.1016/0377-0427(90)90042-X), Lemma 4.1, cited by the source for existence in the holonomic case; not read here
