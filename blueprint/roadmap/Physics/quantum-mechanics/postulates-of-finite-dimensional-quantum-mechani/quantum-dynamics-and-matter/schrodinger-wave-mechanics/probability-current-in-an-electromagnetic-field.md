# Probability current and continuity equation in an electromagnetic field

For a solution of the Schrödinger equation of a charged particle in given scalar and vector potentials, the probability density and the probability current satisfy the local continuity equation.

**Theorem.** Let $U\subseteq\mathbb R^3$ be open and $I\subseteq\mathbb R$ an open interval, and let $m,\hbar>0$ and $q\in\mathbb R$. Let $\varphi:I\times U\to\mathbb R$ be continuous and $A:I\times U\to\mathbb R^3$ continuous with continuous first partial derivatives in the space variables. Let $\psi:I\times U\to\mathbb C$ have continuous partial derivatives $\partial_t\psi$, $\partial_j\psi$ and $\partial_j\partial_k\psi$, and satisfy

$$
i\hbar\,\partial_t\psi=\frac1{2m}\,(-i\hbar\nabla-qA)\cdot(-i\hbar\nabla-qA)\,\psi+q\varphi\,\psi
$$

on $I\times U$, where the operator expands to $-\hbar^2\Delta\psi+i\hbar q\,\nabla\cdot(A\psi)+i\hbar q\,A\cdot\nabla\psi+q^2|A|^2\psi$. Define

$$
\rho=|\psi|^2,\qquad J=\frac1m\operatorname{Re}\big(\overline\psi\,(-i\hbar\nabla-qA)\psi\big) .
$$

Then

$$
\partial_t\rho+\nabla\cdot J=0\qquad\text{on }I\times U .
$$

## Remarks

Feynman, Leighton and Sands, *The Feynman Lectures on Physics*, Vol. III, Section 21-2, Eq. (21.11), state (paraphrased) that the equation expresses local conservation of probability: probability cannot vanish from one region and appear in another without a flow in between, and it can leave a region only by crossing the region's boundary.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Sections 21-1, 21-2 and 21-3 ([official online edition](https://www.feynmanlectures.caltech.edu/III_21.html#Ch21-S2)); the source writes the Schrödinger equation in a magnetic field, derives the equation of continuity for the probability, and distinguishes the kinetic from the canonical momentum. The Schrödinger equation in the potentials is the source's Eq. (21.3) (§21-1); the density, the conservation law and the current are its Eqs. (21.7), (21.11) and (21.12) (§21-2), and the source describes Eq. (21.11) as local conservation of probability (paraphrased). The page assumes in addition the continuity and differentiability hypotheses on $\varphi$, $A$ and $\psi$ stated above, which the source leaves implicit.
