# Piunikhin–Salamon–Schwarz isomorphism

The Piunikhin–Salamon–Schwarz isomorphism identifies the Hamiltonian Floer homology of a closed symplectic manifold with its singular (and quantum) homology over the Novikov ring, intertwining the pair-of-pants product with the quantum product.

Let $(M, \omega)$ be a closed $2n$-dimensional symplectic manifold ($n \ge 1$) (semipositive for classical transversality, or arbitrary over $\mathbb Q$ using virtual perturbations), let $(H, J)$ be a regular Floer pair, and let $(f, g)$ be a Morse–Smale pair on $M$.

Counting rigid **spiked planes** — pairs consisting of a negative Morse gradient half-line $\gamma : (-\infty, 0] \to M$ of $-\nabla f$ from a critical point $p \in \operatorname{Crit}(f)$ (of Morse index $k$) to $\gamma(0) = u(+\infty)$ and a smooth finite-energy solution $u : \mathbb R \times S^1 \to M$ of the $s$-cutoff Floer equation $\partial_s u + J_t(u)(\partial_t u - \beta(s) X_{H_t}(u)) = 0$ (where $\beta(s) = 1$ for $s \le 0$ and $\beta(s) = 0$ for $s \ge 1$) converging to a capped $1$-periodic orbit $\tilde x$ as $s \to -\infty$ and extending smoothly across the holomorphic end $s \to +\infty$ (dimension $k + (2n - |\tilde x|) - 2n = k - |\tilde x|$) — defines a degree-preserving chain map $\Phi : CM_*(f, g; \Lambda_\omega) \to CF_*(H, J; \Lambda_\omega)$. Reversing the cutoff ($\beta(s) = 0$ for $s \le -1$, $\beta(s) = 1$ for $s \ge 0$, with $u(-\infty) = \gamma(0)$ on a forward $-\nabla f$ half-line to $p$, dimension $|\tilde x| + (2n - k) - 2n = |\tilde x| - k$) defines the reverse chain map $\Psi : CF_*(H, J; \Lambda_\omega) \to CM_*(f, g; \Lambda_\omega)$.

The induced homomorphism

$$
\mathrm{PSS} : H_*(M; \Lambda_\omega) \xrightarrow{\;\sim\;} HF_*(H, J; \Lambda_\omega)
$$

is an isomorphism of graded $\Lambda_\omega$-modules (with inverse built from opposite-cutoff spiked planes), and under Poincaré duality it is a ring isomorphism between small quantum cohomology $(QH^*(M; \Lambda_\omega), *)$ and Hamiltonian Floer cohomology equipped with the pair-of-pants product.

## Depends on

- [Genus-zero Gromov–Witten invariants and quantum cohomology](../pseudoholomorphic-curves-and-gromov-witten-theory/genus-zero-gromov-witten-invariants-and-quantum-cohomology.md)
- [Hamiltonian Floer chain complex and invariance of Floer homology](hamiltonian-floer-chain-complex-and-homology.md)
- [Is Morse Function](../../../differential-topology/morse-theory/is-morse-function.md)

## Proof depends on

- [Genus-zero Gromov–Witten invariants and quantum cohomology](../pseudoholomorphic-curves-and-gromov-witten-theory/genus-zero-gromov-witten-invariants-and-quantum-cohomology.md)
- [Hamiltonian Floer chain complex and invariance of Floer homology](hamiltonian-floer-chain-complex-and-homology.md)
- [Is Morse Function](../../../differential-topology/morse-theory/is-morse-function.md)

## Expansion

To build the PSS isomorphism cleanly, break it into:

- **Morse homology isomorphism** $HM_*(f, g; \Lambda_\omega) \cong H_*(M; \Lambda_\omega)$;
- **Transversality and compactness for spiked planes** with cutoff $\beta(s)$ at $0$ and $1$, proving the chain-map identity $\partial_{\mathrm{F}} \circ \Phi = \Phi \circ \partial_{\mathrm{M}}$ and symmetrically for the reverse map $\Psi$;
- **Gluing and neck-stretching homotopy** proving $\Psi \circ \Phi \simeq \operatorname{id}$ (by turning off the Hamiltonian completely so only constant spheres contribute) and $\Phi \circ \Psi \simeq \operatorname{id}$ (by degenerating the Morse spike to obtain the Floer continuation identity);
- **Multiplicativity:** degenerating a spiked pair-of-pants to equate the Floer pair-of-pants product with the $3$-point genus-$0$ Gromov–Witten quantum product (Piunikhin–Salamon–Schwarz 1996, §4).

## Sources

- S. Piunikhin, D. Salamon, and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum cohomology*, in *Contact and Symplectic Geometry*, Publ. Newton Inst. 8, Cambridge University Press, 1996, 171–200, [doi:10.1017/CBO9780511526350.008](https://doi.org/10.1017/CBO9780511526350.008).
- D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium Publications 52, American Mathematical Society, 2012, [doi:10.1090/coll/052](https://doi.org/10.1090/coll/052), §12.1 (The PSS isomorphism and quantum cohomology).
