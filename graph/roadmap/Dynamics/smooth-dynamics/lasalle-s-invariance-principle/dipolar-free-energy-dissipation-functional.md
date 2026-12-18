# Dipolar free-energy dissipation functional

Let $n\ge 2$ be an integer, let $S=\mathbb S^{n-1}\subset\mathbb R^n$ carry its rotation-invariant probability measure $d\omega$, and fix $\sigma>0$. For a smooth nonnegative density $g$ with $\int_S g\,d\omega=1$, set $J[g]=\int_S\omega g(\omega)\,d\omega$. The dipolar free-energy dissipation is the nonnegative integral

$$
\mathcal D_\sigma(g)=\int_{\{\omega\in S:g(\omega)>0\}} g(\omega)\left|\nabla_\omega\bigl(\sigma\log g(\omega)-\omega\cdot J[g]\bigr)\right|^2\,d\omega.
$$

Here $\nabla_\omega$ and the norm of its output use the round metric on $S$, the dot denotes the Euclidean inner product, and the zero set of $g$ contributes nothing to the integral.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Frouvelle and J.-G. Liu, "Dynamics in a kinetic model of oriented particles with phase transition", SIAM Journal on Mathematical Analysis (2012), doi:10.1137/110823912, arXiv:1101.2380v1, Section 3.1, equation (32), and Section 3.2, equation (34) and the regularization of dissipation in the proof of Proposition 3.2.
