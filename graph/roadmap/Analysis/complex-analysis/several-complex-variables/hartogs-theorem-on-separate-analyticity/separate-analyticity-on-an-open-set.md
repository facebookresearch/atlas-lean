# Hartogs' theorem on separate analyticity on an open set

Let $m\ge1$, let $U\subseteq\mathbb C^m$ be open, and let $f:U\to\mathbb C$ be such that at every point of $U$ each of its partial complex derivatives $\partial f/\partial z_i$, $1\le i\le m$, exists. Then $f$ is complex differentiable at every point of $U$ as a function of the $m$ variables; equivalently, near each point of $U$ it is the sum of a convergent power series in $z_1,\ldots,z_m$.

No continuity or boundedness of $f$ is assumed.

The existing pages of this folder state other variants. [Hartogs' theorem on separate analyticity](hartogs-separate-analyticity.md) takes $f$ defined on all of $\mathbb C^n$ and holomorphic in each variable on all of $\mathbb C$; here $f$ is defined only on the open set $U$ and each partial derivative is required only at points of $U$. [Osgood's lemma at the origin](differentiable-at-uncurry-of-separately.md) and [Osgood's lemma for functions bounded on open sets](differentiable-at-uncurry-of-separately-2.md) take $f$ on all of $E\times\mathbb C$, differentiable in each of $z$ and $w$ everywhere, and add a bound on a neighborhood; here there is no bound.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Expansion

Localize the proof route of the [global statement](hartogs-separate-analyticity.md) on this page's folder (Baire category, [Osgood's lemma for functions bounded on open sets](differentiable-at-uncurry-of-separately-2.md), Hartogs' lemma on sub-mean-value functions) to an arbitrary open set. Teschl's remark cited below is where this statement was read; it gives no proof, and the source that settles it is a question for the breakdown.

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS GSM 140, author’s preliminary version, §4.1, the remark after (4.6), p. 112: a function of several complex variables whose partial complex derivatives exist can be expanded in a convergent power series (stated there without proof). The equivalence with complex differentiability is [Holomorphic maps of several complex variables are analytic](../holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md) together with the differentiability of a convergent power series.

## Related topics

- [Hartogs' theorem on separate analyticity](hartogs-separate-analyticity.md)
