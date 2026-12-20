# Logarithmic type of a generating function

Suppose $G$ is analytic at the origin, its Taylor coefficients there are nonnegative, and its radius of convergence is $\rho\in(0,\infty)$. Fix real constants $\kappa\ne0$ and $\lambda$. Write $L(w)=-\operatorname{Log}(1-w)$ using the principal logarithm.

The function $G$ has **logarithmic type** $(\kappa,\lambda)$ if and only if $\rho$ is its sole dominant singularity and there is a Delta domain $D$ at $\rho$ to which $G$ continues holomorphically and in which it satisfies

$$
G(z)=\kappa L(z/\rho)+\lambda+O\!\left(|L(z/\rho)|^{-2}\right)
\qquad (z\to\rho,\ z\in D).
$$

Without specified parameters, logarithmic type means that such a pair exists.

## Depends on

- [Wiman Taylor coefficient](../../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)
- [Dominant singularities of a Taylor series](../../../rational-and-meromorphic-asymptotics/poles-and-periodicity/dominant-singularity.md)
- [Delta domains](delta-domain.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)

## Proof depends on

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), Cambridge University Press, first edition, 2009: §VII.2, Definition VII.1, (11), and the parameter convention following Definition VII.2, p. 446; §VI.3, Definition VI.1, p. 389 (scaled domain); §IV.2.1, (6), p. 230 (logarithm branch).
