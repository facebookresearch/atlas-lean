# Invertibility and signature formula for modular Crane–Yetter theory

When the input ribbon fusion category $\mathcal{B}$ is modular, the Crane–Yetter 4D TQFT is invertible and evaluates on any closed oriented $4$-manifold $M$ solely in terms of its Euler characteristic $\chi(M)$ and signature $\sigma(M)$.

Let $\mathcal{B}$ be a [modular tensor category](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md) over $\mathbb{C}$ with total quantum dimension $\mathcal{D} = \sqrt{\dim(\mathcal{B})} > 0$ and [Gauss sums](../fusion-and-modular-tensor-categories/modular-s-and-t-matrices.md) $\tau_\pm = \sum_a d_a^2 \theta_a^{\pm 1}$ satisfying $\tau_+ \tau_- = \mathcal{D}^2$ (so $\kappa = \tau_+ / \mathcal{D} \ne 0$). Let $Z_{\mathrm{CY}}^{\mathcal{B}}$ be the [Crane–Yetter–Kauffman 4D state sum](crane-yetter-4d-state-sum.md) (normalized so that $Z_{\mathrm{CY}}^{\mathcal{B}}(S^4) = 1$, dividing the raw vertex-edge normalization by $\dim(\mathcal{B})$).

**Theorem (Crane–Kauffman–Yetter signature formula and invertibility).**

1. For every closed oriented smooth (or PL) $4$-manifold $M$ with Euler characteristic $\chi(M)$ and Hirzebruch signature $\sigma(M)$, the normalized modular Crane–Yetter invariant evaluates to

$$
Z_{\mathrm{CY}}^{\mathcal{B}}(M) = \mathcal{D}^{\chi(M) - 2} \left(\frac{\tau_+}{\mathcal{D}}\right)^{\sigma(M)},
$$

where $\mathcal{D} > 0$ and $\tau_+ / \mathcal{D} \ne 0$ (established in general by Crane–Kauffman–Yetter, and via skein theory for the Temperley–Lieb $\mathrm{SU}(2)_k$ family by Roberts).
2. In the modular case, non-degeneracy of the braiding implies that every closed oriented $3$-manifold has a $1$-dimensional Crane–Yetter state space, so $Z_{\mathrm{CY}}^{\mathcal{B}}$ is an **invertible** 4D [Atiyah–Segal TQFT](atiyah-segal-tqft-axioms.md) whose partition function factors multiplicatively under connected sums.
3. By contrast, when $\mathcal{B}$ is non-modular (for example symmetric $\mathrm{Rep}(G)$ for a finite group $G$), $Z_{\mathrm{CY}}^{\mathcal{B}}$ is non-invertible and produces invariants sensitive to $\pi_1(M)$ (Barrett–Faria Martins–García-Islas, Section IV).

## Expansion

A full breakdown of this theorem requires developing four intermediate ingredients:

- **4-manifold handle decompositions and 4D Kirby calculus:** handlebody presentations of closed oriented $4$-manifolds, dotted circles, and $2$-handle framing matrices.
- **Intersection form and Hirzebruch signature:** definition of $Q_M$ on $H_2(M; \mathbb{Z})/\text{torsion}$, $\sigma(M) = b_2^+ - b_2^-$, and additivity under connected sum.
- **4D chain-mail evaluation for ribbon categories:** identification of the Crane–Yetter state sum on a handle decomposition with the Reshetikhin–Turaev evaluation of the attaching link colored by the Kirby element $\Omega = \sum_a d_a X_a$.
- **Modular handle-slide and stabilization identities:** showing non-degeneracy of $\mathcal{B}$ decouples $2$-handles via the Killing property of $\Omega$ and evaluates each $\pm 1$-framed unknot to $\tau_\pm$.

## Depends on

- [Modular S- and T-matrices and Gauss sums](../fusion-and-modular-tensor-categories/modular-s-and-t-matrices.md)
- [Non-degenerate braiding and modular tensor categories](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md)
- [Crane–Yetter–Kauffman 4D state-sum TQFT](crane-yetter-4d-state-sum.md)
- [Atiyah–Segal axioms for topological quantum field theories](atiyah-segal-tqft-axioms.md)

## Proof depends on

- [Modular S- and T-matrices and Gauss sums](../fusion-and-modular-tensor-categories/modular-s-and-t-matrices.md)
- [Non-degenerate braiding and modular tensor categories](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md)
- [Crane–Yetter–Kauffman 4D state-sum TQFT](crane-yetter-4d-state-sum.md)
- [Atiyah–Segal axioms for topological quantum field theories](atiyah-segal-tqft-axioms.md)

## Sources

- [L. Crane, L. H. Kauffman, D. N. Yetter, *State-sum invariants of 4-manifolds*, J. Knot Theory Ramifications 6 (1997), 177–234, Theorem 4.1](https://doi.org/10.1142/s0218216597000145)
- [J. Roberts, *Skein theory and Turaev–Viro invariants*, Topology 34 (1995), 771–787, Theorem 2](https://doi.org/10.1016/0040-9383(94)00053-0)
- [J. W. Barrett, J. Faria Martins, J. M. García-Islas, *Observables in the Turaev–Viro and Crane–Yetter models*, J. Math. Phys. 48 (2007), 093508, Section IV](https://doi.org/10.1063/1.2759440)
