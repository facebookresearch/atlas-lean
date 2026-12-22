# Substituting a bounded operator into a scalar power series

Let $X$ be a complex Banach space and $A:X\to X$ a bounded linear operator. Suppose the scalar power series $f(z)=\sum_{j=0}^{\infty}c_jz^j$ has radius of convergence $R>0$, possibly infinite. If $\|A\|<R$, the polynomials $\sum_{j=0}^N c_j A^j$ converge in operator norm to a bounded linear operator $f(A)$, where $A^0=I_X$ and the other powers are compositions. In particular, this defines $f(A)$ on all of $X$, without choosing eigenvectors or assuming $A$ is normal.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): the norm used for convergence is the supremum of the output norm on the closed unit ball.
- [Complete uniform space](../../../Topology/uniform-spaces/complete-space.md): completeness of the norm metric on $X$ supplies limits of Cauchy sequences of output vectors.

## Proof depends on

- [The operator norm is submultiplicative](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md): $\|A^j\|\le\|A\|^j$ for $j\ge1$ by induction, and $\|I_X\|\le1$. Choose a real $r$ with $\|A\|<r<R$. Since the scalar series at $r$ converges, its terms $c_jr^j$ are bounded, say by $M$ in modulus.
- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md): with $q=\|A\|/r<1$, the norm of each $c_j A^j$ is at most $Mq^j$ (the zeroth power is one). The scalar geometric tails go to zero. Consequently the partial sums applied to any $x$ are Cauchy, with tail bounded by $M\|x\|\sum_{j>N}q^j$. Their pointwise limit is linear, and the same bound on the whole sum gives $\|f(A)x\|\le M\|x\|/(1-q)$. Taking the supremum of the tail bound on the unit ball gives convergence in operator norm, not merely pointwise convergence.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=42), AMS Graduate Studies in Mathematics 157 (2014), §0.5. This substitution is posed as an exercise in Problem 0.32, printed p. 30; Theorem 0.30 and (0.64), p. 29, give the operator-space setting.
- The mathlib Community, [*mathlib4*, absolute summability for multilinear series](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/ConvergenceRadius.lean#L258-L263) and [multilinear coefficients obtained from scalars](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/OfScalars.lean#L122-L129). In a nonzero endomorphism algebra the norm of its identity is one, and [`ofScalars_norm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/OfScalars.lean#L168-L180) identifies coefficient norms with the scalar absolute values. Thus the general multilinear summability theorem applies inside the same radius; the zero space needs no convergence argument.
