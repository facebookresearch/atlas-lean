# Equicontinuity of analytic families bounded on compact subsets

Suppose $U\subseteq\mathbb C$ is nonempty and open, and every $f$ in a family $\mathcal F$ of maps $U\to\mathbb C$ has a complex derivative at each point of $U$. If $\mathcal F$ is bounded on compact subsets of $U$, then it is equicontinuous at every point: for each $a\in U$ and $\varepsilon>0$ there is a $\delta>0$ such that for every $f\in\mathcal F$ and every $z\in U$ with $|z-a|<\delta$, one has $|f(z)-f(a)|<\varepsilon$.

## Depends on

- [Topological space](../../../../Topology/topological-spaces/topological-space.md): open subsets of the plane.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the scalar field is $\mathbb C$.
- [Boundedness of a function family on compact subsets](boundedness-on-compact-subsets.md)
- [Equicontinuous set of functions into a uniform space](../../../../Topology/uniform-spaces/equicontinuity.md)
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): the norm on the complex line is the modulus.

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): the integration circle inside $U$ is compact, so the family has a common bound there.
- [Taylor's theorem with Cauchy integral remainder](../contour-integrals-and-antiderivatives/exists-taylor-remainder-circle-integral.md): order zero gives Cauchy’s evaluation formula at each interior point of the circle.
- [ML estimate for contour integrals](../contour-integrals-and-antiderivatives/norm-contour-integral-le.md)

## Expansion

Attach the common estimate on the difference of the two Cauchy kernels for points in the inner half-disc used in Ash–Novinger’s proof of Theorem 5.1.8 (p. 4).

## Sources

- Robert B. Ash and W. P. Novinger, *Complex Variables*, second edition (authors’ 2004 electronic text), chapter 5, §5.1, Theorem 5.1.8, p. 4; Definition 5.1.7, p. 3, for equicontinuity at a point. [Original chapter on Ash’s Illinois faculty site](https://faculty.math.illinois.edu/~r-ash/CV/CV5.pdf); [copy read: Internet Archive capture of 3 October 2022](https://web.archive.org/web/20221003090304id_/https://faculty.math.illinois.edu/~r-ash/CV/CV5.pdf).
