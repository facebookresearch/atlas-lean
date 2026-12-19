# Conjugated Laplacian for a null frequency

Conjugating the Laplacian by an exponential $e^{x \cdot \zeta}$ whose complex frequency $\zeta$ is a null vector gives a constant-coefficient operator. Its inverse is Faddeev's fundamental solution. This page defines the operator.

Let $d \ge 2$. For $x \in \mathbb{R}^d$ and $\zeta \in \mathbb{C}^d$ write $x \cdot \zeta = \sum_{j=1}^d x_j \zeta_j$. Here $\Delta = \sum_{j=1}^d \partial_{x_j}^2$ is the Laplacian on $\mathbb{R}^d$, and $\zeta \cdot \nabla \psi = \sum_{j=1}^d \zeta_j \partial_{x_j} \psi$. The real vectors $\operatorname{Re} \zeta, \operatorname{Im} \zeta \in \mathbb{R}^d$ are defined by $\zeta = \operatorname{Re} \zeta + i \operatorname{Im} \zeta$.

**Definition.** For any nonzero complex vector $\zeta \in \mathbb{C}^d$ satisfying the null condition $\zeta \cdot \zeta = \sum_{j=1}^d \zeta_j^2 = 0$ (equivalently $\operatorname{Re} \zeta \perp \operatorname{Im} \zeta$ and $|\operatorname{Re} \zeta| = |\operatorname{Im} \zeta| > 0$), the **conjugated Laplacian** is the constant-coefficient differential operator

$$
L_\zeta(\psi) := e^{-x \cdot \zeta} (-\Delta)\bigl(e^{x \cdot \zeta} \psi\bigr) = -\Delta \psi - 2 \zeta \cdot \nabla \psi.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Sylvester and G. Uhlmann, [*A global uniqueness theorem for an inverse boundary value problem*](https://doi.org/10.2307/1971291), Ann. of Math. 125(1) (1987), 153–169: Section 2.
- G. Uhlmann, [*Electrical impedance tomography and Calderón's problem*](https://doi.org/10.1088/0266-5611/25/12/123011), Inverse Problems 25(12) (2009), 123011: Section 3.1.
