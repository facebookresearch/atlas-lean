# Existence disc for a scalar analytic initial-value problem

Let $a,b\in\mathbb C$ and $r,s>0$. Suppose $f$ is scalar-valued, holomorphic and bounded on the bidisc $B=\{(z,w): |z-a|<r,\ |w-b|<s\}$, and put $M=\sup_{B}|f|$. On the disc

$$
|z-a|<\min\{r,s/M\}
$$

there is exactly one analytic solution of $w'(z)=f(z,w(z))$ with $w(a)=b$. The radius is read as $r$ when $M=0$.

## Depends on

- [Analytic initial-value problem in the complex domain](analytic-initial-value-problem.md)
- [Holomorphic maps of several complex variables are analytic](../../../complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md)

## Proof depends on

- [Cauchy's theorem for a curve minus small circles](../../../complex-analysis/cauchy-theory/residue-theorem/curve-integral-eq-sum-circle-integral.md)
- [Locally uniform limits of holomorphic functions are holomorphic](../../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md)

## Expansion

Attach the complex Picard iteration estimates for the bidisc used in §4.1, pp. 112–113.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS Graduate Studies in Mathematics 140, author-hosted version, §4.1, Theorem 4.1, p. 113, (4.9); integral formulation (4.7), p. 112.

## Related topics

- [Picard iterates converge](../../picard-iteration/picard-iterates-converge.md)
