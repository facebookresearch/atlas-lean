# Schwarz derivative bound at the origin

Let $D=\{z\in\mathbb C:|z|<1\}$. Suppose $f:D\to\mathbb C$ has a complex derivative at every point of $D$, satisfies $f(0)=0$, and takes values in $\{w:|w|\le1\}$. Then $|f'(0)|\le1$.

## Depends on

- [Open unit disc](../riemann-mapping-theorem/unit-disk.md)
- [Closed Disc](../../../not-yet-classified/amr22-problem7040/closed-disc.md): the range is contained in the closed disc of radius one about zero.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): take the scalar field to be $\mathbb C$.
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): on the complex line the norm is the modulus.

## Proof depends on

- [The divided differences of a holomorphic function are holomorphic](../../cauchy-theory/isolated-singularities/differentiable-on-iterate-dslope.md): the first divided difference at zero is $f(z)/z$ away from zero and $f'(0)$ at zero.
- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../../cauchy-theory/isolated-singularities/riemann-removable-singularity.md): the quotient tends to $f'(0)$ at zero; Ash and Novinger apply the continuous-extension form, Corollary 2.2.13, p. 14.

## Expansion

Attach the boundary maximum principle on each smaller closed disc (2.4.12(d), p. 24), used to bound the extended quotient before taking the radius to one in 2.4.16 (p. 26).

## Sources

- Robert B. Ash and W. P. Novinger, *Complex Variables*, second edition (authors’ 2004 electronic text), chapter 2, §2.4, Schwarz’s Lemma 2.4.16, part (b), p. 26. [Original chapter on Ash’s Illinois faculty site](https://faculty.math.illinois.edu/~r-ash/CV/CV2.pdf); [copy read: Internet Archive capture of 3 October 2022](https://web.archive.org/web/20221003080724id_/https://faculty.math.illinois.edu/~r-ash/CV/CV2.pdf).

## Related topics

- [Schwarz–Pick lemma, derivative form](norm-deriv-div-one-sub-sq-le-of-maps-to.md)
