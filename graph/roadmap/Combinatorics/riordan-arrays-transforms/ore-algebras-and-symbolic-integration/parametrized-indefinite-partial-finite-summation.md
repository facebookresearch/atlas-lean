# Antiderivatives with undetermined parameters

Deciding, for a family of right-hand sides depending linearly on parameters, which values of the parameters admit an antiderivative in the module, and returning it.

**Setting.** As for [antiderivatives of a $\partial$-finite function](indefinite-partial-finite-summation.md): an Ore algebra $\mathbb{O} = F[\partial; \sigma, \delta]$ over a field $F$ with $\sigma$ invertible, a $\partial$-finite $f$, and a decision algorithm for the solutions in $F$ of linear equations over $F[\partial; \sigma, \delta]$.

**Problem.** Given operators $H_0, \dots, H_L \in \mathbb{O}$, find all tuples $(\eta_0, \dots, \eta_L)$ of elements of $F$ and all $Q \in \mathbb{O}$ with

$$\partial \cdot (Q \cdot f) = \Big(\sum_{i=0}^{L} \eta_i H_i\Big) \cdot f.$$

Reducing modulo a left Gröbner basis of $\operatorname{Ann} f$ turns this into a first-order linear system whose right-hand side depends linearly on the parameters, to be solved for the parameters and for the coefficients of $Q$ at once rather than for $Q$ with the parameters fixed.

## Depends on

- [Antiderivatives of a ∂-finite function inside its own module](indefinite-partial-finite-summation.md)
- [Effective closure of ∂-finite ideals in rational Ore algebras](partial-finite-ore-ideal-closure.md)

## Proof depends on

- [Antiderivatives of a ∂-finite function inside its own module](indefinite-partial-finite-summation.md)

## Expansion

The source describes this as a variant of its Algorithm 1 solving the system "for $\mu$ and $M$ simultaneously", corresponding to refinements of Abramov's algorithms that mimic Zeilberger's extension of Gosper's algorithm (Section 3, p. 126); it states no separate theorem for it. A page stating and proving that the variant decides the problem above is what the definite algorithm rests on.

## Sources

- F. Chyzak, "An extension of Zeilberger's fast algorithm to general holonomic functions", *Discrete Mathematics* 217 (2000), 115–134, doi:[10.1016/S0012-365X(99)00259-9](https://doi.org/10.1016/S0012-365X(99)00259-9); the published article was read, in the author's copy of the publisher's typeset version at [specfun.inria.fr](https://specfun.inria.fr/chyzak/Publications/Chyzak-2000-EZF.pdf): Section 3, p. 126, the paragraph describing the simultaneous solution for the parameters and the antiderivative.
