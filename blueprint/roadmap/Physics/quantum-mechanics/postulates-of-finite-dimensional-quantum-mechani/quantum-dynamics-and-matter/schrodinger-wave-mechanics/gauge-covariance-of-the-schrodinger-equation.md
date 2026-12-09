# Gauge covariance of the Schrödinger equation

Changing the potentials by a gauge transformation $A\mapsto A+\nabla\chi$, $\varphi\mapsto\varphi-\partial_t\chi$ and the wave function by the phase $e^{iq\chi/\hbar}$ maps solutions of the Schrödinger equation of a charged particle to solutions, and leaves the probability density and current unchanged.

**Theorem.** Let $U,I,m,\hbar,q,\varphi,A$ be as for the [probability current in an electromagnetic field](probability-current-in-an-electromagnetic-field.md), and let $\psi:I\times U\to\mathbb C$ have continuous partial derivatives $\partial_t\psi$, $\partial_j\psi$, $\partial_j\partial_k\psi$. Let $\chi:I\times U\to\mathbb R$ have continuous partial derivatives $\partial_t\chi$, $\partial_j\chi$, $\partial_j\partial_k\chi$, and put

$$
A'=A+\nabla\chi,\qquad\varphi'=\varphi-\partial_t\chi,\qquad\psi'=e^{iq\chi/\hbar}\,\psi .
$$

Then:

1. $(-i\hbar\nabla-qA')\psi'=e^{iq\chi/\hbar}(-i\hbar\nabla-qA)\psi$;
2. $\psi$ solves the Schrödinger equation with potentials $(\varphi,A)$ if and only if $\psi'$ solves it with $(\varphi',A')$;
3. $|\psi'|^2=|\psi|^2$, and the probability current of $\psi'$ for $A'$ equals that of $\psi$ for $A$.

The potentials $A'$ and $\varphi'$ satisfy the hypotheses again. For $d=3$ they give the same field $B=\nabla\times A$. When moreover $\varphi$ has continuous first spatial partial derivatives, $A$ has a continuous time derivative and $\chi$ is twice continuously differentiable in all variables, they also give the same field $E=-\nabla\varphi-\partial_tA$. The canonical momentum $-i\hbar\nabla$ does not commute with the change of gauge, while the kinetic momentum $-i\hbar\nabla-qA$ is covariant by item 1; this is why the current, and not $\operatorname{Im}(\overline\psi\nabla\psi)$ alone, is the physical quantity.

## Expansion

Item 1 is the product rule: $-i\hbar\nabla(e^{iq\chi/\hbar}\psi)=e^{iq\chi/\hbar}(q\nabla\chi\,\psi-i\hbar\nabla\psi)$. Applying item 1 twice, to $\psi$ and to each component of $(-i\hbar\nabla-qA)\psi$, gives the same covariance for the second-order operator, $D'\cdot D'\psi'=e^{iq\chi/\hbar}D\cdot D\psi$. For the time derivative, $i\hbar\,\partial_t\psi'=e^{iq\chi/\hbar}(i\hbar\,\partial_t\psi-q\,\partial_t\chi\,\psi)$, and $q\varphi'\psi'=e^{iq\chi/\hbar}(q\varphi-q\,\partial_t\chi)\psi$; the two extra terms cancel, which gives item 2 since the phase never vanishes. Item 3 follows from item 1 and $|e^{iq\chi/\hbar}|=1$.

Statement prerequisites:

- [Probability current and continuity equation in an electromagnetic field](probability-current-in-an-electromagnetic-field.md)

Proof prerequisites:

- [Probability current and continuity equation in an electromagnetic field](probability-current-in-an-electromagnetic-field.md)

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Sections 21-1 and 21-3 ([official online edition](https://www.feynmanlectures.caltech.edu/III_21.html#Ch21-S3)); the source explains that the vector potential enters through the kinetic momentum and that the phase of the wave function changes under a change of the potentials.
