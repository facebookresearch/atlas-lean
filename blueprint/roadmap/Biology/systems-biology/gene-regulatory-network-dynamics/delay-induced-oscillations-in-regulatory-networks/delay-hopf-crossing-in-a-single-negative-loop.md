# Delay Hopf crossing in a single negative loop

This page is about regulatory systems whose interaction graph is one negative feedback loop through $n$ components, with one interaction delayed. It asks in which direction the eigenvalues of a fixed point cross the imaginary axis when the delay grows.

**Setting.** Consider an $n$-component regulatory system with state $x = (x_1, \dots, x_n)$. Its components are monotone in each regulator (each interaction is purely activating or purely inhibiting) and its solutions are bounded. Its interaction graph is a single negative feedback loop $x_1 \to x_2 \to \cdots \to x_n \to x_1$: each edge is activating or inhibiting, and the product of edge signs is negative. One interaction of the loop acts with a delay $\tau \ge 0$, e.g. $\dot x_1 = f_1(x_1, x_n(t-\tau))$ and $\dot x_i = f_i(x_i, x_{i-1})$ for $i = 2, \dots, n$.

At a fixed point $x^*$ (a constant solution), let $a_{ii} = \partial f_i / \partial x_i$ be the self-regulation entries of the Jacobian. Let $b_1 = \partial f_1 / \partial x_n$ (in the delayed argument) and $b_i = \partial f_i / \partial x_{i-1}$ for $i \ge 2$ be the loop-edge entries, all evaluated at $x^*$, so that $b_1 \cdots b_n < 0$. Linearizing about $x^*$ gives the characteristic equation

$$\Delta(\lambda, \tau) = \prod_{i=1}^{n} (\lambda - a_{ii}) - \Big(\prod_{i=1}^{n} b_i\Big) e^{-\lambda\tau} = 0.$$

The fixed point $x^*$ is stable for a delay $\tau$ when every root $\lambda$ of $\Delta(\cdot, \tau)$ has negative real part, and unstable when some root has positive real part. A Hopf bifurcation produced by increasing $\tau$ is a value of $\tau$ at which a pair of complex-conjugate roots $\lambda(\tau)$, depending continuously on $\tau$, crosses the imaginary axis at $\lambda = \pm i\omega$ with real $\omega \ne 0$. Here $\frac{d\lambda}{d\tau}$ is the derivative of that root with respect to $\tau$ at the crossing.

**Theorem.** For a single negative feedback loop $x_1 \to x_2 \to \cdots \to x_n \to x_1$ (product of edge signs negative) with one delayed interaction, every Hopf bifurcation produced by increasing $\tau$ is a loss of stability: at the crossing $\lambda = i\omega$, $\operatorname{Re}\,\frac{d\lambda}{d\tau} > 0$. Hence an unstable fixed point cannot be stabilized by a delay.

## Depends on

None.

## Proof depends on

None.

## Expansion

Eigenvalues depend continuously on $\tau$, and every delay-driven crossing is from left to right.

## Sources

- N. Radde, "The impact of time delays on the robustness of biological oscillators and the effect of bifurcations on the inverse problem", EURASIP Journal on Bioinformatics and Systems Biology 2009 (2009) 327503, Section 2.3, Theorem 2, <https://doi.org/10.1155/2009/327503>, PMCID PMC3192793.
