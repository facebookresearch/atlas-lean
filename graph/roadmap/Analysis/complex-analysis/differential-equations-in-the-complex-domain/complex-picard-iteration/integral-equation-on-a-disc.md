# Integral equation of an analytic initial-value problem on a disc

Let $a,b\in\mathbb C$ and $\rho>0$, and put $D=\{z\in\mathbb C: |z-a|<\rho\}$. Let $U\subseteq\mathbb C\times\mathbb C$ be open and let $f:U\to\mathbb C$ be complex differentiable at every point of $U$ as a function of the two variables $(z,w)$. Let $w:D\to\mathbb C$ be holomorphic with $(z,w(z))\in U$ for every $z\in D$. Then $w(a)=b$ and $w'(z)=f(z,w(z))$ for every $z\in D$ if and only if, for every $z\in D$,

$$
w(z)=b+\int_0^1 f\bigl(a+t(z-a),\,w(a+t(z-a))\bigr)\,(z-a)\,dt .
$$

The integral is the path integral of $\zeta\mapsto f(\zeta,w(\zeta))$ along the segment from $a$ to $z$, which lies in $D$.

In the pinned Mathlib, `DifferentiableOn.isExactOn_ball` gives a holomorphic function on a disc a primitive there, and `HasFDerivAt.comp_hasDerivAt` is the chain rule that makes $z\mapsto f(z,w(z))$ holomorphic.

## Depends on

- [Analytic initial-value problem in the complex domain](../analytic-initial-value-problem.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): complex differentiability in two variables.

## Proof depends on

- [Cauchy's theorem for a curve minus small circles](../../cauchy-theory/residue-theorem/curve-integral-eq-sum-circle-integral.md): path independence on a disc.

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS GSM 140, author’s preliminary version, §4.1, (4.7) and the paragraph after it, p. 112: the initial-value problem is rewritten as an integral equation along a path in a small disc around the initial point, and path independence there comes from the Cauchy integral theorem; the chain-rule remark after (4.6), p. 112, makes $f(z,w(z))$ analytic in $z$. The segment from $a$ to $z$ is one such path.
