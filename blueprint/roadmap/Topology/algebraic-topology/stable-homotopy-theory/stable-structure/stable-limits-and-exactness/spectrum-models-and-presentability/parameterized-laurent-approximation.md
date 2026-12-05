# Uniform parameterized Laurent approximation

Let $X$ be compact Hausdorff and $f:X\times S^1\to\mathbb C$ continuous.
Define the continuous coefficient functions
$a_n(x)=\frac{1}{2\pi}\int_0^{2\pi} f(x,e^{it})e^{-int}\,dt$ for $n\in\mathbb Z$.
For $0\leq r<1$, the Abel series
$u_r(x,z)=\sum_{n\in\mathbb Z}a_n(x)r^{|n|}z^n$ (with zeroth-mode weight one)
converges absolutely and uniformly on $X\times S^1$. As $r\uparrow1$, $u_r$ converges uniformly
to $f$. Consequently, finite Laurent polynomials in $z$ with continuous
coefficients on $X$ approximate $f$ uniformly.

## Proof sketch

Continuity and compactness give a uniform bound on $f$ and hence on
the coefficients, and continuity of the integral in $x$ follows from
uniform control of the integrand in the circle variable locally in $x$.
For each $r<1$, the two geometric tails give uniform absolute convergence
and justify integration term by term. Summing them writes $u_r$ as
convolution with the Poisson kernel, which is positive, has integral one
and tends uniformly to zero away from the diagonal. Compactness gives
a common angular neighborhood on which $f(x,z)$ and $f(x,w)$ are close
for every $x$; split the integral on that neighborhood and its complement.
After choosing $r$ close to one, truncate its uniformly convergent series.

## Depends on

- [Compact spaces](../../../../../topological-spaces/compact-space.md)
- [Hausdorff spaces](../../../../../general-topology/hausdorff-separation/hausdorff-space.md)
- [Fourier coefficient on the circle](../../../../../../Analysis/harmonic-analysis/fourier-series/fourier-coefficient-on-the-circle.md)
- [Uniform convergence](../../../../../../Analysis/sequences-and-series/convergence/uniform-convergence.md)

## Proof depends on

- [Weierstrass M-test for uniform convergence](../../../../../../Analysis/sequences-and-series/convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md)

## Sources

- Allen Hatcher, Vector Bundles and K-Theory, version 2.2, 2017 — [source edition](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf), Chapter 2 convention on compact Hausdorff bases, p. 39; Lemma 2.5 with the preceding Laurent series construction and its Poisson-kernel proof, pp. 43–44.
