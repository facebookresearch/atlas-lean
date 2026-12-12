# Indefinite summation and integration of a ∂-finite function

Given a $\partial$-finite function and an operator applied to it, decide whether that applied operator is an exact difference or derivative, and produce the antidifference inside the same module.

**Setting.** Let $\mathbb{O} = F(x)\langle \partial; \sigma, \delta \rangle$ be a rational Ore algebra over a field $F$ of characteristic $0$, acting on a left module of functions, and let $f$ be [$\partial$-finite](partial-finite-ore-ideal-closure.md): the quotient $\mathbb{O} / \operatorname{Ann} f$ is a finite-dimensional $F(x)$-vector space, with the basis $U$ that a left Gröbner basis $G$ of $\operatorname{Ann} f$ determines.

**Problem (indefinite case).** Given $H \in \mathbb{O}$, find $Q \in \mathbb{O}$ with $H \cdot f = \partial \cdot (Q \cdot f)$, or decide that none exists.

**Reduction.** Writing $Q \cdot f = \sum_i q_i\, u_i \cdot f$ in the basis $U$ with unknown $q_i \in F(x)$, and reducing $\partial \cdot (Q \cdot f)$ modulo $G$ into the same basis, the equation becomes a first-order linear system for the vector $\mathbf{q}$ of unknown coefficients, whose matrix is the matrix of $\partial$ on $\mathbb{O}/\operatorname{Ann} f$ in the basis $U$. The source's Algorithm 1 solves that system.

**Theorem.** Let $\mathbb{O} = F(x)\langle \partial; \sigma, \delta \rangle$ be an Ore algebra in which $\sigma$ is invertible, and suppose $F(x)$ admits a decision algorithm for the solutions in $F(x)$ of linear equations $L \cdot \eta = 0$ with $L \in F(x)\langle \partial; \sigma, \delta \rangle$. Then Algorithm 1 decides the problem above and returns such a $Q$ when one exists.

## Depends on

- [Multivariable Ore algebras](multivariable-ore-algebra.md)
- [Effective closure of ∂-finite ideals in rational Ore algebras](partial-finite-ore-ideal-closure.md)
- [Left Gröbner bases in Ore algebras](ore-noncommutative-groebner-basis-buchberger.md)

## Proof depends on

None.

## Expansion

The source states the reduction to a first-order linear system and defers the solving to algorithms for rational solutions of such systems, which it cites rather than develops; a page for that solving step would complete the breakdown.

## Sources

- F. Chyzak, "An extension of Zeilberger's fast algorithm to general holonomic functions", *Discrete Mathematics* 217 (2000), 115–134, doi:[10.1016/S0012-365X(99)00259-9](https://doi.org/10.1016/S0012-365X(99)00259-9); read in the author's own copy at [specfun.inria.fr](https://specfun.inria.fr/chyzak/Publications/Chyzak-2000-EZF.pdf), which carries the journal's pagination 115–134, the publisher's page being inaccessible: Section 2, Algorithm 1 and the theorem stating its correctness.
