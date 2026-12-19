# Uncountably many linearly independent geometric sequences in $\ell^1$

In the separable complex Banach space $\ell^1(\mathbb N)$, let $v_r=(1,r,r^2,\ldots)$ for each real $0<r<1$. These vectors form an uncountable linearly independent family over $\mathbb C$. The claim is about finite linear relations, not about norm convergence of infinite series of these vectors.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): counting measure and $p=1$ give sequences with norm $\sum_j|x_j|$.
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md): linear independence means that every finite relation with distinct indices has only zero coefficients.
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): separability refers to a countable dense subset in the norm metric.

## Proof depends on

- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md): each sequence belongs to the space: $\|v_r\|_1=\sum_{k=0}^\infty r^k=(1-r)^{-1}$. Its second coordinate is $r$, so the uncountable interval $(0,1)$ indexes distinct vectors.
- [Pan's theorem on generalized factorial matrices](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-special-matrices/generalized-factorial-matrices/pan-vandermonde.md): suppose $\sum_{j=1}^m c_j v_{r_j}=0$ for distinct parameters. In coordinates of degrees $k=0,\ldots,m-1$ this is the square system $\sum_j r_j^k c_j=0$. The linked determinant formula for $G_0$, the ordinary Vandermonde matrix, gives $\prod_{1\le i<j\le m}(r_j-r_i)\ne0$. Hence every complex $c_j$ vanishes. This works for every nonempty finite subfamily.
- [The unit vectors form a Schauder basis of ℓᵖ](../../sequence-spaces/schauder-basis-of-p/lp-schauder-basis.md): for separability, finite coordinate truncations converge in $\ell^1$. Approximate their finitely many entries by numbers in $\mathbb Q+i\mathbb Q$ with arbitrarily small total error. Such finite lists form a countable dense set; no claim that they span the whole space by finite sums is needed.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=32), AMS Graduate Studies in Mathematics 157 (2014), §0.2. The geometric-sequence construction is posed as an exercise in Problem 0.11, printed p. 20, with the finite Vandermonde test as its hint. See (0.21), p. 14, for the complex sequence space, and the separability example on p. 18.
