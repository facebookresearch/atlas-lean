# Hofer's norm and bi-invariant pseudometric on $\operatorname{Ham}(M, \omega)$

Hofer's geometry measures the size of a Hamiltonian diffeomorphism by the minimal integrated spatial oscillation of a compactly supported Hamiltonian generating it, producing a bi-invariant pseudometric on $\operatorname{Ham}(M, \omega)$.

Let $(M, \omega)$ be a symplectic manifold of dimension $2n$ ($n \ge 1$). For a smooth compactly supported (or closed-manifold) time-dependent Hamiltonian $H : [0, 1] \times M \to \mathbb R$, define its **Hofer length (oscillation norm)** by

$$
\|H\| = \int_0^1 \Bigl(\sup_{x \in M} H_t(x) - \inf_{x \in M} H_t(x)\Bigr)\,dt \in [0, \infty).
$$

For each $\phi \in \operatorname{Ham}(M, \omega)$, the **Hofer norm** of $\phi$ is

$$
\|\phi\|_H = \inf\bigl\{\|H\| : H \in C^\infty_c([0, 1] \times M),\; \phi_H^1 = \phi\bigr\},
$$

and the **Hofer distance** between $\phi, \psi \in \operatorname{Ham}(M, \omega)$ is $d_H(\phi, \psi) = \|\phi^{-1} \circ \psi\|_H$.

Elementary group operations on generating Hamiltonians ($\bar H$, $H \# K$, and $H_t \circ \eta^{-1}$) establish that $d_H$ satisfies:

1. **Symmetry:** $d_H(\phi, \psi) = d_H(\psi, \phi)$;

2. **Triangle inequality:** $d_H(\phi, \theta) \le d_H(\phi, \psi) + d_H(\psi, \theta)$;

3. **Symplectic bi-invariance:** For all $\phi, \psi, \eta \in \operatorname{Ham}(M, \omega)$ and every $\theta \in \operatorname{Symp}(M, \omega)$,

    $$
    d_H(\eta\phi, \eta\psi) = d_H(\phi\eta, \psi\eta) = d_H(\phi, \psi), \qquad d_H(\theta\phi\theta^{-1}, \theta\psi\theta^{-1}) = d_H(\phi, \psi).
    $$

## Depends on

- [Hamiltonian isotopies and the Hamiltonian diffeomorphism group](../hamiltonian-dynamics-and-symplectic-symmetries/hamiltonian-diffeomorphism-group.md)

## Proof depends on

- [Hamiltonian isotopies and the Hamiltonian diffeomorphism group](../hamiltonian-dynamics-and-symplectic-symmetries/hamiltonian-diffeomorphism-group.md)

## Sources

- H. Hofer, *On the topological properties of symplectic maps*, Proc. Roy. Soc. Edinburgh Sect. A 115 (1990), 25–38, [doi:10.1017/S0308210500024549](https://doi.org/10.1017/S0308210500024549).
- L. Polterovich, *The Geometry of the Group of Symplectic Diffeomorphisms*, Birkhäuser, 2001, [doi:10.1007/978-3-0348-8299-6](https://doi.org/10.1007/978-3-0348-8299-6), Chapter 2, §2.2 (biinvariant geometries on $\operatorname{Ham}(M, \Omega)$).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §12.3 (Hofer's metric and bi-invariance).
