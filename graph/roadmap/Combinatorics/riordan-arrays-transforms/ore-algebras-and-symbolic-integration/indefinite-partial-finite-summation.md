# Antiderivatives of a ∂-finite function inside its own module

Computing every antiderivative of a $\partial$-finite function that lies in the module the function generates, or deciding that there is none.

**Setting.** Let $\mathbb{O} = F[\partial; \sigma, \delta]$ be an Ore algebra over a field $F$, let $\partial$ be any of its operators, and let $\mathcal{F}$ be a left $\mathbb{O}$-module of functions. A function $G \in \mathcal{F}$ is an *antiderivative* of $f$ when $\partial \cdot G = f$. Let $f$ be [$\partial$-finite](partial-finite-ore-ideal-closure.md), so that $\mathbb{O} / \operatorname{Ann} f$ is a finite-dimensional $F$-vector space with the basis a left Gröbner basis of $\operatorname{Ann} f$ determines.

**Theorem.** Suppose $\sigma$ is invertible and $F$ admits a decision algorithm giving all solutions $\eta \in F$ of linear equations $L \cdot \eta = 0$ with $L \in F[\partial; \sigma, \delta]$. Then the source's Algorithm 1 is a decision algorithm computing a basis of all antiderivatives of $f$ lying in $\mathbb{O} \cdot f$, returning a distinguished symbol when there is none.

Neither $\partial$-finiteness nor holonomy guarantees that an antiderivative lies in $\mathbb{O} \cdot f$: the source gives $1/x$ and the sequence $1/n$ as holonomic functions with none.

## Depends on

- [Multivariable Ore algebras](multivariable-ore-algebra.md)
- [Effective closure of ∂-finite ideals in rational Ore algebras](partial-finite-ore-ideal-closure.md)
- [Left Gröbner bases in Ore algebras](ore-noncommutative-groebner-basis-buchberger.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. On a more general right-hand side: the algorithm computes $Q$ with $\partial \cdot (Q \cdot f) = H \cdot f$ for a given $H$, the theorem's case being $H = 1$ (Section 2, Eq. (4), p. 122). On weaker input: "the algorithm also terminates on any $\partial$-finite subideal of $\operatorname{Ann} f$; however, it may fail to find some anti-derivatives" (Section 2.1, p. 121).

## Expansion

The algorithm reduces the problem to a first-order linear system over $F$ for the coefficients of $Q$ in the basis of the quotient, and then solves that system; the uncoupling of the system, where the invertibility of $\sigma$ is used, is the step the source takes from Abramov and Zima (pp. 121–122) rather than developing, and a page for it would complete this breakdown. Rational solving of the resulting scalar equations is a hypothesis of the theorem, not a gap.

## Sources

- F. Chyzak, "An extension of Zeilberger's fast algorithm to general holonomic functions", *Discrete Mathematics* 217 (2000), 115–134, doi:[10.1016/S0012-365X(99)00259-9](https://doi.org/10.1016/S0012-365X(99)00259-9); the published article was read, in the author's copy of the publisher's typeset version at [specfun.inria.fr](https://specfun.inria.fr/chyzak/Publications/Chyzak-2000-EZF.pdf): Section 2, Algorithm 1 (p. 120) and the theorem of Section 2.1 (p. 121), with Eq. (4) (p. 122) for the general right-hand side and pp. 121–122 for the uncoupling.
- D. Zeilberger, "A holonomic systems approach to special functions identities", *Journal of Computational and Applied Mathematics* 32 (1990), 321–368, doi:[10.1016/0377-0427(90)90042-X](https://doi.org/10.1016/0377-0427(90)90042-X), Lemma 4.1, cited by the source for existence in the holonomic case; not read here
