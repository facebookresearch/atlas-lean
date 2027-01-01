# Free-energy dissipation for homogeneous dipolar alignment

Let $n\ge 2$ be an integer, let $S=\mathbb S^{n-1}\subset\mathbb R^n$ carry its rotation-invariant probability measure $d\omega$, and fix $\sigma>0$. Write $J[g]=\int_S\omega g(\omega)\,d\omega$. On a nonempty open time interval $I\subset\mathbb R$, let $f\in C^\infty(I\times S)$ be strictly positive, with $f(t)=f(t,\cdot)$ satisfying $\int_S f(t)\,d\omega=1$ for every $t\in I$. Suppose $f$ satisfies the homogeneous dipolar equation

$$
\partial_t f=\nabla_\omega\cdot\bigl(f\nabla_\omega(\sigma\log f-\omega\cdot J[f(t)])\bigr),
$$

where $\nabla_\omega$ and $\nabla_\omega\cdot$ are the gradient and divergence for the round metric, and the inner product with $\omega$ is Euclidean. Then the dipolar Onsager free energy and its dissipation satisfy, for every $t\in I$,

$$
\frac{d}{dt}\mathcal F_\sigma(f(t))=-\mathcal D_\sigma(f(t)).
$$

## Depends on

- [Dipolar Onsager free energy on the sphere](dipolar-onsager-free-energy.md)
- [Dipolar free-energy dissipation functional](dipolar-free-energy-dissipation-functional.md)

## Proof depends on

None.

## Sources

- A. Frouvelle and J.-G. Liu, "Dynamics in a kinetic model of oriented particles with phase transition", SIAM Journal on Mathematical Analysis (2012), doi:10.1137/110823912, arXiv:1101.2380v1, Section 3.1, equation (33).
