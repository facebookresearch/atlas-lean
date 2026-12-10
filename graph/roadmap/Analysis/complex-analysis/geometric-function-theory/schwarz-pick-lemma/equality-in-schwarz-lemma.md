# Rigidity in the Schwarz lemma

Let $D=\{z\in\mathbb C:|z|<1\}$. Let $f:D\to\mathbb C$ have a complex derivative at every point, with $f(0)=0$ and $|f(z)|\le1$ throughout $D$. Suppose either that $|f'(0)|=1$ or that $|f(w)|=|w|$ for some $w\in D\setminus\{0\}$. Then there is a complex number $\lambda$ with $|\lambda|=1$ such that $f(z)=\lambda z$ for every $z\in D$.

## Depends on

- [Open unit disc](../riemann-mapping-theorem/unit-disk.md)
- [Closed Disc](../../../not-yet-classified/amr22-problem7040/closed-disc.md): the range is contained in the closed disc of radius one about zero.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): take the scalar field to be $\mathbb C$.
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): on the complex line the norm is the modulus.
- [Circle in the plane](../../../../Geometry/euclidean-geometry/circles-and-conics/apollonian-circle-packings/plane-circle.md): the multiplier lies on the circle of radius one about zero.

## Proof depends on

- [The divided differences of a holomorphic function are holomorphic](../../cauchy-theory/isolated-singularities/differentiable-on-iterate-dslope.md): the first divided difference at zero is $f(z)/z$ away from zero and $f'(0)$ at zero.
- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../../cauchy-theory/isolated-singularities/riemann-removable-singularity.md): the quotient tends to $f'(0)$ at zero; Ash and Novinger apply the continuous-extension form, Corollary 2.2.13, p. 14.
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../cauchy-theory/maximum-modulus-principle.md): applied to the extended quotient at a point where its modulus is one.

## Expansion

Attach the bound by one for the extended quotient, obtained on smaller circles using 2.4.12(d) (p. 24) in the proof of the equality clause of 2.4.16 (p. 26).

## Sources

- Robert B. Ash and W. P. Novinger, *Complex Variables*, second edition (authors’ 2004 electronic text), chapter 2, §2.4, Schwarz’s Lemma 2.4.16, equality clause following parts (a) and (b), p. 26. [Original chapter on Ash’s Illinois faculty site](https://faculty.math.illinois.edu/~r-ash/CV/CV2.pdf); [copy read: Internet Archive capture of 3 October 2022](https://web.archive.org/web/20221003080724id_/https://faculty.math.illinois.edu/~r-ash/CV/CV2.pdf).

## Related topics

- [Schwarz lemma: a holomorphic map f of the unit disc into itself with f(0) = 0 satisfies |f(z)| ≤ |z| for every z in the disc](schwarz-lemma.md)
