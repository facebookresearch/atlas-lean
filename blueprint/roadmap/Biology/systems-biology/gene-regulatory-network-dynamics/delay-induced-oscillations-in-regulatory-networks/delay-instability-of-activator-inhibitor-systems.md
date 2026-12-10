# Delay instability of activator–inhibitor systems

This page is about two-component regulatory systems in which one cross-regulation acts with a time delay. It asks what happens, as the delay grows, to a steady state that is stable without delay and has activator–inhibitor (or substrate-depletion) signs.

**Setting.** Consider a two-component regulatory system $\dot x = f(x)$, with $x = (x_1, x_2)$ and $f = (f_1, f_2)$. Its components are monotone in each regulator (each interaction is purely activating or purely inhibiting) and its solutions are bounded. Introduce a delay $\tau \ge 0$ in one cross-regulation, e.g. $\dot x_1 = f_1(x_1, x_2(t-\tau))$, $\dot x_2 = f_2(x_1, x_2)$. At a fixed point $x^*$, let $a_{ij} = \partial f_i / \partial x_j$ be the Jacobian entries evaluated at $x^*$ (for $a_{12}$, the derivative in the delayed argument). The characteristic equation is

$$\Delta(\lambda, \tau) = (\lambda - a_{11})(\lambda - a_{22}) - a_{12}a_{21}e^{-\lambda\tau} = 0.$$

The fixed point $x^*$ is stable for a delay $\tau$ when every root $\lambda$ of $\Delta(\cdot, \tau)$ has negative real part, and unstable when some root has positive real part.

The signed Jacobian at $x^*$ is the matrix of the signs of the $a_{ij}$. An **activator–inhibitor oscillator** has signed Jacobian $\begin{pmatrix} + & - \\ + & - \end{pmatrix}$ at $x^*$: self-activation $a_{11} > 0$, self-decay $a_{22} < 0$, and a negative loop $a_{12}a_{21} < 0$. The substrate-depletion oscillator, $\begin{pmatrix} - & - \\ + & + \end{pmatrix}$, is analogous.

**Theorem.** If $x^*$ is stable for $\tau = 0$ and the signed Jacobian is of activator–inhibitor (or substrate-depletion) type, then increasing $\tau$ eventually destabilizes $x^*$: there is a threshold $\tau^*$ with $x^*$ unstable for $\tau > \tau^*$.

## Depends on

None.

## Proof depends on

None.

## Expansion

View roots of $\Delta$ as intersections of the parabola $p(\lambda) = (\lambda - a_{11})(\lambda - a_{22})$ with $q(\lambda) = a_{12}a_{21}e^{-\lambda\tau}$. For $a_{12}a_{21} < 0$, $q$ is negative, increasing, and tends to $0$ exponentially in $\lambda$. As $\tau \to \infty$, $q \to 0$ uniformly on $\operatorname{Re}\lambda \ge \delta > 0$. So by continuity (Rouché) a root approaches the positive zero $a_{11}$ of $p$, and $x^*$ cannot remain stable.

Typically the two stable real roots first merge into a complex pair whose real part increases through zero (a Hopf bifurcation). Later they split again into real roots tending to $a_{11}$ and $a_{22}$.

## Sources

- N. Radde, "The impact of time delays on the robustness of biological oscillators and the effect of bifurcations on the inverse problem", EURASIP Journal on Bioinformatics and Systems Biology 2009 (2009) 327503, Section 2.2, Theorem 1, <https://doi.org/10.1155/2009/327503>, PMCID PMC3192793.
