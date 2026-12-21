# Reflection symmetry of the stimulus given a spike

Let $S\in\mathbb R^d$ and $Y\in\{0,1\}$ be the stimulus and spike indicator on a
probability space, with $d\ge 1$ and $E\|S\|<\infty$. Suppose the stimulus law
is **spherically symmetric** about zero: $OS$ has the law of $S$ for every
orthogonal matrix $O$. Let $w\in\mathbb R^d$ be nonzero and $N:\mathbb R\to[0,1]$
Borel. Assume $E[Y\mid\sigma(S)]=N(w\cdot S)$ almost surely and $E[N(w\cdot S)]>0$.

For $s\in\mathbb R^d$ write the orthogonal decomposition and reflection in the
filter line $\mathbb R w$ as

$$
s=\frac{w\cdot s}{\|w\|^2}w+s_\perp,\qquad w\cdot s_\perp=0,\qquad
R s=\frac{w\cdot s}{\|w\|^2}w-s_\perp.
$$

Then $w\cdot R s=w\cdot s$ and $(R s)_\perp=-s_\perp$. The vectors $R S$ and
$S$ have the same law both before and after conditioning on $Y=1$. The
orthogonal component $S_\perp$ has finite first moment and satisfies

$$
E[S_\perp\mid Y=1]=0,\qquad E[S_\perp N(w\cdot S)]=0.
$$

## Depends on

- [The stimulus law given a spike in a linear–nonlinear model](ln-spike-conditioned-stimulus-law.md)
- [Spherical symmetry of a law](../consistency-of-the-spike-triggered-average/is-spherical.md)
- [Orthogonal complement](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)
- [Reflection in a subspace](../../../Geometry/euclidean-geometry/distances-and-projections/reflections-in-affine-subspaces/the-affine-isometry-reflecting-in-a-subspace.md)

## Proof depends on

- [Orthogonal projection onto the line of a unit vector](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md)
- [Change of variables for expected values](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md)

## Sources

- E. J. Chichilnisky, A simple white noise analysis of neuronal light responses, Network: Comput. Neural Syst. 12 (2001), 199–213, equation (1) and the derivation that follows (not read; unverified). <https://doi.org/10.1080/713663221>
- The formulation in terms of the full conditional law is derived here.
