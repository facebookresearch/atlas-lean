# Coefficient growth from the radius of disc continuation

Let $F$ be a holomorphic germ at $0$ with Taylor coefficients $a_n$. Define the continuation radius in $[0,\infty]$ by

$$d=\sup\{s>0:\text{a holomorphic function on }|z|<s\text{ represents }F\text{ near }0\}.$$

Then $d$ equals the Taylor radius of $F$, including when this radius is infinite, and $\limsup_{n\to\infty}|a_n|^{1/n}=d^{-1}$, with $d^{-1}=0$ if $d=\infty$.


## Expansion

Identify $d$ with the Taylor radius: the series represents the germ in its convergence disc, and Cauchy's formula on every smaller circle of a disc representative gives its Taylor coefficients by uniqueness, so the radius is at least the radius of that representative. Arbitrarily large disc representatives therefore give infinite Taylor radius. The remaining prerequisite is the scalar specialization of [`FormalMultilinearSeries.radius_inv_eq_limsup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/RadiusLiminf.lean#L66), using [`FormalMultilinearSeries.ofScalars_norm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/OfScalars.lean#L177); reuse that result for the coefficient-radius identity rather than making a second wanted theorem for it.

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IV.3.2, root limsup, p. 243; equation (17), Note IV.14 and the disc clause of Theorem IV.7, p. 244; entire case, §IV.3.1, p. 243](https://ac.cs.princeton.edu/home/AC.pdf).
- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded 2nd ed., Cambridge University Press, 2024, [§3.2, equation (3.5), p. 79, for finite radius](https://acsvproject.com/PemantleWilsonMelczer23.pdf).
