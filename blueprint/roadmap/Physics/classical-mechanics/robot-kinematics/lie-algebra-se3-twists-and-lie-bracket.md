# Lie algebra se(3), spatial twists, and the twist Lie bracket

The Lie algebra $\mathfrak{se}(3)$ consists of $4 \times 4$ matrices encoding angular and linear rigid-body velocities, identified with six-dimensional twists $\mathcal{V} = (\omega, v) \in \mathbb{R}^6$ whose Lie bracket is represented by the $6 \times 6$ adjoint-algebra matrix $[\mathrm{ad}_{\mathcal{V}}]$.

Define the Lie algebra $\mathfrak{se}(3)$ of $\mathrm{SE}(3)$ as the six-dimensional real vector space of $4 \times 4$ matrices

$$
\mathfrak{se}(3) = \left\{ [\mathcal{V}] = \begin{bmatrix} [\omega] & v \\ 0 & 0 \end{bmatrix} : \omega \in \mathbb{R}^3,\; v \in \mathbb{R}^3 \right\},
$$

where $[\omega] \in \mathfrak{so}(3)$ is the skew-symmetric matrix of $\omega$. The inverse linear bijection $\vee : \mathfrak{se}(3) \to \mathbb{R}^6$ recovers the **spatial velocity (twist)** $\mathcal{V} = (\omega, v) = [\mathcal{V}]^\vee$.

Given a $C^1$ rigid-motion trajectory $T(t) = (R(t), p(t)) \in \mathrm{SE}(3)$, its **space twist** $\mathcal{V}_s$ and **body twist** $\mathcal{V}_b$ are defined by

$$
[\mathcal{V}_s] = \dot T T^{-1} = \begin{bmatrix} \dot R R^\top & \dot p - \dot R R^\top p \\ 0 & 0 \end{bmatrix}, \qquad [\mathcal{V}_b] = T^{-1} \dot T = \begin{bmatrix} R^\top \dot R & R^\top \dot p \\ 0 & 0 \end{bmatrix}.
$$

For twists $\mathcal{V}_1 = (\omega_1, v_1)$ and $\mathcal{V}_2 = (\omega_2, v_2)$ in $\mathbb{R}^6$, the **Lie bracket** $[\mathrm{ad}_{\mathcal{V}_1}]\mathcal{V}_2 \in \mathbb{R}^6$ is defined by the matrix commutator

$$
\big[[\mathrm{ad}_{\mathcal{V}_1}]\mathcal{V}_2\big] = [\mathcal{V}_1][\mathcal{V}_2] - [\mathcal{V}_2][\mathcal{V}_1],
$$

which in coordinates has the $6 \times 6$ block-matrix representation

$$
[\mathrm{ad}_{\mathcal{V}_1}] = \begin{bmatrix} [\omega_1] & 0 \\ [v_1] & [\omega_1] \end{bmatrix}, \qquad [\mathrm{ad}_{\mathcal{V}_1}]\mathcal{V}_2 = \begin{bmatrix} \omega_1 \times \omega_2 \\ \omega_1 \times v_2 + v_1 \times \omega_2 \end{bmatrix}.
$$

## Depends on

- [Homogeneous transformation matrices represent rigid motions](homogeneous-transformation-matrices-represent-rigid-motions.md)
- [Lie algebra so(3) and the cross-product isomorphism](lie-algebra-so3-and-cross-product-isomorphism.md)

## Proof depends on

- [Homogeneous transformation matrices represent rigid motions](homogeneous-transformation-matrices-represent-rigid-motions.md)
- [Lie algebra so(3) and the cross-product isomorphism](lie-algebra-so3-and-cross-product-isomorphism.md)

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 3.3.2 (twists, pp. 97–101) and Section 8.2.2 ($[\mathrm{ad}_{\mathcal{V}}]$, pp. 288–290).
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 2, Section 2.3.2 (twists, pp. 39–42) and Section 2.4.2 (spatial and body velocities, pp. 53–56).
