# First three-cycle of the logistic family

For $0\le\mu\le4$, let $L_\mu(x)=\mu x(1-x)$ on $[0,1]$. Its first orbit of least period three appears at

$$\mu_*=1+2\sqrt2.$$

There is no such orbit for $0\le\mu<\mu_*$. At $\mu=\mu_*$ there is a point $x$ of least period three satisfying $L_{\mu_*}^3(x)=x$ and $(L_{\mu_*}^3)'(x)=1$. For every $\mu_*<\mu\le4$ there is again an orbit of least period three. The superscript $3$ means the third iterate, not the cube of the value.

## Depends on

- [Logistic Map](logistic-map.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Minimal Period](../../topological-symbolic-dynamics/minimal-period-eq-iff.md): a nonfixed point returning after three iterates has least period three, since its least return divides three.
- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): a simple root of the third-return equation continues locally with the parameter, so a local collision of roots must satisfy the unit-derivative condition.
- [Fixed points and multipliers of the logistic map](fixed-points.md): fixed points solve the third-return equation without being points of least period three.
- [An explicit logistic three-cycle at four](an-explicit-logistic-three-cycle-at-four.md): at the upper parameter endpoint the nonfixed third-return roots do exist.

## Expansion

Attach a verification of Teschl’s reported threshold on $0\le\mu\le4$: discard the fixed-point roots, identify the neutral three-cycle and show persistence up to four. The text after (11.7) reports a computer-algebra result, not the real-root elimination.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=306), AMS GSM 140, author’s preliminary version, §11.2, p. 295, discussion after (11.7): the simultaneous return and unit-derivative test, the reported Mathematica threshold, and existence at and above it. For local root continuation see §11.1, (11.1)–(11.2), p. 292; the interval family here is restricted as in §10.1 after (10.8), p. 280.
