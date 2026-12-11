# First three-cycle of the logistic family

For $0\le\mu\le4$, let $L_\mu(x)=\mu x(1-x)$ on $[0,1]$. Its first orbit of least period three appears at

$$\mu_*=1+2\sqrt2.$$

There is no such orbit for $0\le\mu<\mu_*$. At $\mu=\mu_*$ there is a point $x$ of least period three satisfying $L_{\mu_*}^3(x)=x$ and $(L_{\mu_*}^3)'(x)=1$. For every $\mu_*<\mu\le4$ there is again an orbit of least period three. The superscript $3$ means the third iterate, not the cube of the value.

## Depends on

- [Logistic Map](logistic-map.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Minimal Period](../../not-yet-classified/minimal-period-eq-iff.md): a nonfixed point returning after three iterates has least period three, since its least return divides three.
- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md): a simple root of the third-return equation continues locally with the parameter, so a local collision of roots must satisfy the unit-derivative condition.
- [Fixed points and multipliers of the logistic map](fixed-points.md): fixed points solve the third-return equation without being points of least period three.
- [An explicit logistic three-cycle at four](an-explicit-logistic-three-cycle-at-four.md): at the upper parameter endpoint the nonfixed third-return roots do exist.

## Expansion

Attach the real-parameter root calculation following (11.7), p. 295: exclude fixed roots of the third iterate, locate the neutral three-cycle, and track the existence of a three-cycle up to parameter four.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=306), AMS Graduate Studies in Mathematics 140, §11.2, p. 295, calculation following (11.7) of the first nonfixed solution of the simultaneous return and unit-derivative conditions, and the ensuing parameter range; §11.1, p. 292, local root continuation at (11.1)–(11.2). The interval self-map parameter convention is in §10.1, p. 280, after (10.8).
