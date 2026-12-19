# Antiderivatives with undetermined parameters

Deciding, for a family of right-hand sides depending linearly on parameters drawn from a subfield of constants, which parameter tuples admit an antiderivative in the module, and returning one for each.

**Setting.** Let $\mathbb{O} = F[\boldsymbol{\partial}; \sigma, \delta]$ be an Ore algebra over a field $F$, with $\boldsymbol{\partial} = (\partial_1, \dots, \partial_r)$, and let $\partial$ be one of the $\partial_i$. Let $K \subseteq F$ be a subfield on which $\partial$ acts as on constants, so that $\partial(c\,g) = c\,\partial(g)$ for every $c \in K$ and every $g$. Let $f$ be [$\partial$-finite](partial-finite-ore-ideal-closure.md), suppose $\sigma$ is invertible, and suppose $F$ admits a decision algorithm giving all solutions in $F$ of linear equations over $F[\partial; \sigma, \delta]$.

**Problem.** Given $H_0, \dots, H_L \in \mathbb{O}$, find the tuples $(\eta_0, \dots, \eta_L) \in K^{L+1}$ for which there is a $Q \in \mathbb{O}$, with coefficients in $F$, satisfying

$$\partial \cdot (Q \cdot f) = \Big(\sum_{i=0}^{L} \eta_i H_i\Big) \cdot f,$$

together with such a $Q$ for each.

**Claim.** Under those hypotheses there is an algorithm computing a basis of the $K$-vector space of parameter tuples admitting such a $Q$, together with a $Q$ for each basis tuple.

Reducing modulo a left Gröbner basis of $\operatorname{Ann} f$ turns the equation into a first-order linear system whose right-hand side depends linearly on the parameters, to be solved for the parameters and for the coefficients of $Q$ at once rather than for $Q$ with the parameters fixed. In the [definite case](definite-partial-finite-telescoping.md) the coefficient field is $F(x_1, \dots, x_s)$ and $K$ is the subfield $F$, whose elements do not depend on $x$.

## Depends on

- [Antiderivatives of a ∂-finite function inside its own module](indefinite-partial-finite-summation.md)
- [Effective closure of ∂-finite ideals in rational Ore algebras](partial-finite-ore-ideal-closure.md)

## Proof depends on

- [Antiderivatives of a ∂-finite function inside its own module](indefinite-partial-finite-summation.md)

## Expansion

The source asserts this in prose, as a variant of its Algorithm 1 solving the system "for $\mu$ and $M$ simultaneously", corresponding to refinements of Abramov's algorithms that mimic Zeilberger's extension of Gosper's algorithm (Section 3, p. 126); it states no separate theorem for it and gives no proof. A page stating and proving that the variant decides the problem above is what the definite algorithm rests on.

## Sources

- F. Chyzak, "An extension of Zeilberger's fast algorithm to general holonomic functions", *Discrete Mathematics* 217 (2000), 115–134, doi:[10.1016/S0012-365X(99)00259-9](https://doi.org/10.1016/S0012-365X(99)00259-9); the published article was read, in the author's copy of the publisher's typeset version at [specfun.inria.fr](https://specfun.inria.fr/chyzak/Publications/Chyzak-2000-EZF.pdf): Section 3, p. 126, the paragraph describing the simultaneous solution for the parameters and the antiderivative, with pp. 125–126 for the coefficient field and the independence of the $\eta_i$ from $x$.
- D. Zeilberger, "A holonomic systems approach to special functions identities", *Journal of Computational and Applied Mathematics* 32 (1990), 321–368, doi:[10.1016/0377-0427(90)90042-X](https://doi.org/10.1016/0377-0427(90)90042-X), Lemma 4.1, cited by the source for existence in the holonomic case; not read here
