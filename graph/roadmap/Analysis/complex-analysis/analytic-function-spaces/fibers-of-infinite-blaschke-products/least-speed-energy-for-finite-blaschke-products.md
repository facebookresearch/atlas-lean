# Least boundary-speed energy for finite Blaschke products

Fix $N\ge1$ and $a$ in the open unit disk. Let $B$ range over finite Blaschke products of degree $N$ with $B(0)=a$, that is, maps $B(z)=c\prod_{k=1}^N\frac{z-b_k}{1-\bar b_k z}$ with $|c|=1$ and $b_1,\dots,b_N$ in the open unit disk (repetitions allowed). Write $B(e^{it})=e^{i\beta(t)}$ with an increasing real lift, and call $v(t)=\beta'(t)$ its boundary angular speed. Use $dm(t)=dt/(2\pi)$ on any full period. Put

$$P(y)=\frac{1-|a|^2}{|e^{iy}-a|^2},\qquad \phi_a(z)=\frac{z-a}{1-\bar a z}.$$

Under uniform **input** angle, the speed has a sharp minimum in convex order: for each finite convex $F:(0,\infty)\to\mathbb R$,

$$ \int F(v(t))\,dm(t)\ \ge\ \int P(y)\,F\big(N/P(y)\big)\,dm(y).$$

The maps $B_\gamma(z)=\phi_a^{-1}(e^{i\gamma}z^N)$, $\gamma\in\mathbb R$, are finite Blaschke products of degree $N$ with $B_\gamma(0)=a$, and they attain equality for every such $F$. In particular the minimum quadratic energy and the common mean speed are

$$ E_*=N^2\frac{1+|a|^2}{1-|a|^2},\qquad \int v\,dm=N.$$

## Depends on

- [Blaschke factors](blaschke-factor.md): for $a\ne0$, $\phi_a$ differs from the Blaschke factor with zero $a$ by a unimodular constant; for $a=0$, $\phi_0(z)=z$. It appears in the extremal maps $B_\gamma$.

## Proof depends on

- [Dirichlet problem on a disc](../../../potential-theory/poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md): Poisson extension of a continuous boundary test function, used to show that $B$ carries uniform input angle to the law $P(y)\,dm(y)$.
- [Maximum modulus principle](../../cauchy-theory/maximum-modulus-principle.md): used to show that each $B_\gamma$ is a finite Blaschke product of degree $N$.
- [Jensen's inequality](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md): applied at each output angle to the conditional law of the speed over the $N$ inverse sheets.

## Expansion

- Pushforward of uniform input angle under a finite Blaschke product $B$ with $B(0)=a$: the law $P(y)\,dm(y)$ on output angles (harmonic measure of the disk at $a$).
- Boundary angular speed of a finite Blaschke product: the sum over its zeros $b$ of $(1-|b|^2)/|e^{it}-b|^2$, positive, with total increase $2\pi N$ over a period.
- Sheet identity: at each output angle the inverse derivatives of the $N$ sheets add up to $P(y)$.
- The finite Blaschke products $\phi_a^{-1}(e^{i\gamma}z^N)$: degree $N$, value $a$ at the origin, and constant inverse derivative $P/N$ on each sheet.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=238), University of Toronto APM346, PDF version dated 28 January 2026 (read 11 December 2026), §6.4.2, (6.4.13)–(6.4.14), printed pp. 228–229, for the disk Poisson formula, which gives the kernel $P$.

The main result is derived here.
