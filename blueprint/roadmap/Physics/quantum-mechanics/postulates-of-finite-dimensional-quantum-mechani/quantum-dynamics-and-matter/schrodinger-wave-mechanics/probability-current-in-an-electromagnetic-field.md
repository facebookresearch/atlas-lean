# Probability current and continuity equation in an electromagnetic field

For a solution of the Schrödinger equation of a charged particle in given scalar and vector potentials, the probability density and the gauge-covariant probability current satisfy the local continuity equation.

**Theorem.** Let $d\ge1$, let $U\subseteq\mathbb R^d$ be open and $I\subseteq\mathbb R$ an open interval, and let $m,\hbar>0$ and $q\in\mathbb R$. Let $\varphi:I\times U\to\mathbb R$ be continuous and $A:I\times U\to\mathbb R^d$ continuous with continuous first partial derivatives in the space variables. Let $\psi:I\times U\to\mathbb C$ have continuous partial derivatives $\partial_t\psi$, $\partial_j\psi$ and $\partial_j\partial_k\psi$, and satisfy

$$
i\hbar\,\partial_t\psi=\frac1{2m}\,(-i\hbar\nabla-qA)\cdot(-i\hbar\nabla-qA)\,\psi+q\varphi\,\psi
$$

on $I\times U$, where the operator expands to $-\hbar^2\Delta\psi+i\hbar q\,\nabla\cdot(A\psi)+i\hbar q\,A\cdot\nabla\psi+q^2|A|^2\psi$. Define

$$
\rho=|\psi|^2,\qquad J=\frac1m\operatorname{Re}\big(\overline\psi\,(-i\hbar\nabla-qA)\psi\big)=\frac\hbar m\operatorname{Im}\big(\overline\psi\,\nabla\psi\big)-\frac qm\,A\,|\psi|^2 .
$$

Then $\partial_t\rho$ and $\nabla\cdot J$ exist and are continuous, and

$$
\partial_t\rho+\nabla\cdot J=0\qquad\text{on }I\times U .
$$

The current involves the kinetic momentum $-i\hbar\nabla-qA$, not the canonical momentum $-i\hbar\nabla$; this is Feynman's distinction between the two kinds of momentum, and it makes $J$ invariant under [gauge transformations](gauge-covariance-of-the-schrodinger-equation.md). Integrating the continuity equation over a region shows that probability leaves it only through its boundary. In one dimension without fields and for a stationary state, $J$ is constant in $x$, which is the conservation of current across a potential step.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write $D=-i\hbar\nabla-qA$ and $L\psi=\frac1{2m}D\cdot D\psi+q\varphi\psi$. Then $\partial_t\rho=2\operatorname{Re}(\overline\psi\,\partial_t\psi)=\frac2\hbar\operatorname{Im}(\overline\psi\,L\psi)$, and $\operatorname{Im}(\overline\psi\,q\varphi\psi)=0$ because $\varphi$ is real. Since $\overline{D\psi}=i\hbar\nabla\overline\psi-qA\overline\psi$, the product rule gives the pointwise identity

$$
\overline\psi\,(D\cdot D\psi)=-i\hbar\,\nabla\cdot(\overline\psi\,D\psi)+|D\psi|^2 .
$$

Taking imaginary parts, $\operatorname{Im}(\overline\psi\,D\cdot D\psi)=-\hbar\,\nabla\cdot\operatorname{Re}(\overline\psi\,D\psi)$, hence $\partial_t\rho=-\nabla\cdot J$. The equality of the two formulas for $J$ uses $\operatorname{Re}(-i\hbar\,\overline\psi\nabla\psi)=\hbar\operatorname{Im}(\overline\psi\nabla\psi)$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Sections 21-1, 21-2 and 21-3 ([official online edition](https://www.feynmanlectures.caltech.edu/III_21.html#Ch21-S2)); the source writes the Schrödinger equation in a magnetic field, derives the equation of continuity for the probability, and distinguishes the kinetic from the canonical momentum.
