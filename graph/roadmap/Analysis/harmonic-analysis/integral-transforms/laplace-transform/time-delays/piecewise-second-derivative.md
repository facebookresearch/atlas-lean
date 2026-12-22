# Laplace transform of a piecewise continuous second derivative

Let $x:[0,\infty)\to\mathbb R$ be continuously differentiable, using the right derivative at zero. Suppose $x$ is twice continuously differentiable on the open intervals cut out by a finite set of positive times, possibly empty. Assume $x''$ has finite one-sided limits at the ends of each piece whenever the endpoint is finite. Give $x''$ any finite values at zero and at the cuts.

Suppose $x$, $x'$ and $x''$ are bounded. For every real $s>0$ the one-sided transforms of all three functions converge, and with $X(s)=\int_0^\infty e^{-st}x(t)\,dt$ we have

$$
\mathcal L(x'')(s)=s^2 X(s)-s x(0)-x'(0).
$$

## Idea

Integrate $e^{-st}x''(t)$ by parts on each piece up to a finite time $T$ beyond the last cut. At a cut $a$ the two boundary terms combine to give $e^{-sa}(x'(a^-)-x'(a^+))$, which vanishes by continuity of the velocity. Boundedness makes the term at $T$ tend to zero. This leaves $s\mathcal L(x')(s)-x'(0)$, where the ordinary first-derivative rule applies to $x$.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [A derivative vector at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)
- [Piecewise continuity on nonnegative times](../../../../control-theory/optimal-robust-and-adaptive-control/adaptive-control/piecewise-continuous-on-nonneg.md)
- [Laplace transform with a given value](../has-laplace.md)

## Proof depends on

- [Convergence under an exponential bound](../laplace-convergent-of-norm-le-exp.md). Use growth exponent zero for each bounded signal.
- [Integration by parts with derivatives only in the interior](integration-by-parts-with-interior-derivatives.md). Take $u(t)=e^{-st}$ and $v(t)=x'(t)$ between successive cuts.
- [Laplace transform of a derivative](../laplace-transform-of-a-derivative.md). Apply this to $x$ with its continuous derivative.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., version 6.12 (11 December 2026), §6.2.1, p. 300, Table 6.2 and the preceding integration by parts argument for continuous functions with piecewise continuous derivatives. This is the bounded case with finitely many cuts.
