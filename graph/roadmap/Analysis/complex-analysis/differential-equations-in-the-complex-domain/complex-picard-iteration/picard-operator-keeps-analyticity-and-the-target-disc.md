# The complex Picard operator keeps analyticity and the target disc

Let $a,b\in\mathbb C$, let $r,s>0$, and let $f$ be complex differentiable, as a function of the two variables $(z,w)$, at every point of the bidisc $B=\{(z,w): |z-a|<r,\ |w-b|<s\}$, with $|f|\le M$ on $B$. Let $0<s'<s$ and let $\rho>0$ satisfy $\rho\le r$ and $M\rho\le s'$. Let $v$ be holomorphic on $D_\rho=\{z: |z-a|<\rho\}$ with $|v(z)-b|\le s'$ for every $z\in D_\rho$, and let $K$ be the complex Picard operator of $f$. Then $K(v)$ is holomorphic on $D_\rho$, $K(v)(a)=b$, its derivative is $z\mapsto f(z,v(z))$, and

$$
|K(v)(z)-b|\le M\,|z-a|\le s'\qquad (z\in D_\rho).
$$

In particular every Picard iterate $v_m$ is defined and holomorphic on $D_\rho$ and takes its values in the closed disc $|w-b|\le s'$. The case $M=0$ is included.

In the pinned Mathlib, `DifferentiableAt.comp` makes $z\mapsto f(z,v(z))$ holomorphic and `DifferentiableOn.isExactOn_ball` gives it a primitive on $D_\rho$.

## Depends on

- [Complex Picard operator](complex-picard-operator.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): complex differentiability in two variables.

## Proof depends on

- [Integral equation of an analytic initial-value problem on a disc](integral-equation-on-a-disc.md)

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS GSM 140, author’s preliminary version, §2.2, (2.15)–(2.16), p. 37 (the bound by the time times $M$ and the choice of existence time, with the convention for $M=0$), carried to the complex domain by §4.1, p. 112, where the real-case argument is said to apply on a disc and the chain-rule remark after (4.6) keeps the composite analytic.
