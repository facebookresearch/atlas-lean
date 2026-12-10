# Transverse Cauchy data on a hypersurface

Let $k\ge 1$ and let $\Sigma\subset\mathbb R^n$ be a smooth hypersurface. Locally there are smooth coordinates $y=(y_1,\ldots,y_n)$, with smooth inverse, in which $\Sigma$ is given by $y_n=0$. Fix a smooth field $\nu:\Sigma\to\mathbb R^n$ transverse to $\Sigma$: $Dy_n(x)[\nu(x)]\ne0$ on this coordinate patch.

For an unknown $u$ with values in $\mathbb R^m$, transverse Cauchy data through order $k-1$ prescribe smooth functions $g_0,\ldots,g_{k-1}:\Sigma\to\mathbb R^m$ by requiring, at each $x\in\Sigma$,

$$
u(x)=g_0(x),\qquad
D^j u(x)[\nu(x),\ldots,\nu(x)]=g_j(x)\quad(1\le j<k).
$$

Here $D^j u$ is the $j$th differential in the ambient Euclidean space; all $j$ inputs are the same vector $\nu(x)$. The full jet through order $k-1$, in contrast, is the tuple $J^{k-1}u(x)=(u(x),Du(x),\ldots,D^{k-1}u(x))$ of the differentials themselves.

## Depends on

- [Model space $\mathbb{R}^d$ of the Cauchy–Kovalevskaya problem](e.md)
- [Charted Space](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/regular-level-sets/charted-space.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, §39.1, equations (39.11)–(39.13), printed p. 838 (transverse field and prescribed derivatives).
- Bruce K. Driver, [*Analysis Tools with Applications*, part I](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf), June 9, 2003, §23.1, Theorem 23.1(1)–(2), printed p. 551, and Definition 23.3, p. 552 (adapted coordinates for an embedded submanifold).
