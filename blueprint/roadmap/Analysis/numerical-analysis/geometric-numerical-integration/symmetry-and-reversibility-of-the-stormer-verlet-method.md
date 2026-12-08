# Symmetry and reversibility of the Störmer–Verlet method

Let $f : \mathbb{R}^d \to \mathbb{R}^d$ be any map and let $\Phi_h$ be the [Störmer–Verlet method](stormer-verlet-method.md) for $\ddot q = f(q)$ with step $h \in \mathbb{R}$. Then:

1. **Symmetry.** $\Phi_h$ is a bijection of $\mathbb{R}^d \times \mathbb{R}^d$ with $\Phi_h^{-1} = \Phi_{-h}$.
2. **Reversibility.** With $\rho(q, v) = (q, -v)$, $\rho \circ \Phi_h = \Phi_h^{-1} \circ \rho$; equivalently, $\Phi_h(q, v) = (\hat q, \hat v)$ implies $\Phi_h(\hat q, -\hat v) = (q, -v)$.

Replacing $h$ by $-h$ and exchanging the indices $n$ and $n + 1$ in the three defining formulas gives the same formulas, which is part 1. Changing the signs of $v$ and of $h$ together leaves the formulas unchanged up to the sign of the computed velocities, so $\rho \circ \Phi_h = \Phi_{-h} \circ \rho$; with part 1 this is part 2. The symplectic Euler methods are not symmetric: time reflection exchanges the two variants.

## Depends on

- [Störmer–Verlet method](stormer-verlet-method.md)

## Proof depends on

## Sources

- E. Hairer, C. Lubich and G. Wanner, Geometric numerical integration illustrated by the Störmer–Verlet method, *Acta Numerica* 12 (2003) 399–450, author version in the HAL open archive (hal-04957214v1), Section 2.1, the symmetry relation (2.1), reversibility (2.2)–(2.4) with respect to $\rho(q, v) = (q, -v)$, and Theorem 2.1. <https://hal.science/hal-04957214>
