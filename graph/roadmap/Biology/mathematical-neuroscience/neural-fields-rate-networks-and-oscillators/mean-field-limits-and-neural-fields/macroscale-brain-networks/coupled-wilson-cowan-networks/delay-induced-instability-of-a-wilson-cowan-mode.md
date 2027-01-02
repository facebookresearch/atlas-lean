# Delay-induced instability of an eigenmode of the Wilson–Cowan connectome

Let $T, D, d, \beta$ be real numbers with $\beta \ne 0$, and for $\tau \ge 0$ let

$$
f_\tau(\lambda) = \lambda^2 - T\lambda + D - \beta e^{-\lambda \tau}(\lambda - d) \qquad (\lambda \in \mathbb{C}).
$$

With $T = a + d$, $D = ad - bc$ and $\beta = g\mu$, this is the factor for a real eigenvalue
$\mu$ of the coupling matrix in
[Characteristic equation of the delayed Wilson–Cowan connectome at a uniform equilibrium](characteristic-equation-of-the-delayed-wilson-cowan-connectome.md). Suppose
that the mode is stable without delay: $T + \beta < 0$ and $D + \beta d > 0$, which says that both roots of
$f_0$ have negative real part. Put

$$
F(y) = y^2 + (T^2 - 2D - \beta^2)\,y + D^2 - \beta^2 d^2 .
$$

1. If $F$ has no positive root, then for every $\tau \ge 0$ all roots of $f_\tau$ have negative real part.
2. Suppose that $F$ has a positive root and that its largest root $\omega^2$, with $\omega > 0$, is a simple
   root. Then there is a smallest $\tau_* > 0$ with $f_{\tau_*}(i\omega) = 0$, and it satisfies:
    - for $0 \le \tau < \tau_*$ all roots of $f_\tau$ have negative real part;
    - $\pm i\omega$ are simple roots of $f_{\tau_*}$, and $f_{\tau_*}$ has no other root with nonnegative real part;
    - there is $\varepsilon > 0$ such that for $\tau_* < \tau < \tau_* + \varepsilon$ the function $f_\tau$ has a
      pair of complex conjugate roots with positive real part.

## Expansion

A good expansion adds pages for:

- the continuity in $\tau$ of the roots of $f_\tau$ in the closed right half-plane, where they are bounded
  uniformly in $\tau$;
- the direction in which a root crosses the imaginary axis at $i\omega$, given by the sign of $F'(\omega^2)$;
- the Hopf bifurcation theorem for delay differential equations, which turns the crossing in 2 into
  periodic solutions near the equilibrium.

## Depends on

- [Characteristic equation of the delayed Wilson–Cowan connectome at a uniform equilibrium](characteristic-equation-of-the-delayed-wilson-cowan-connectome.md), for the
  meaning of the coefficients

## Proof depends on

- [Rouché's theorem on a disc](../../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md)

## Sources

- The result is derived here from the definition of $f_\tau$.
