# Sato microlocalization, $\mu\operatorname{hom}$, and microlocal sheaf categories

Sato's microlocalization functor $\mu_M$, the bifunctor $\mu\operatorname{hom}(F, G)$ on $T^*X$, and the Verdier localization $D^b(\mathbf{k}_X; \Omega)$ localize sheaf theory to open subsets of $T^*X$ and allow quantized contact transformations to act functorially on sheaves.

For a closed submanifold $M \subseteq X$, Sato microlocalization $\mu_M$ maps $D^b(\mathbf{k}_X)$ to conic complexes on $T^*_M X$ as the Fourier–Sato transform of specialization $\nu_M$ along $T_M X$. More generally, for $F, G \in D^b(\mathbf{k}_X)$, the bifunctor

$$
\mu\operatorname{hom}(F, G) = \mu_\Delta R\mathcal{H}om(q_2^{-1} F, q_1^! G) \in D^b_{\mathbb{R}^+}(\mathbf{k}_{T^*X})
$$

satisfies

$$
\operatorname{supp}\bigl(\mu\operatorname{hom}(F, G)\bigr) \subseteq \operatorname{SS}(F) \cap \operatorname{SS}(G), \qquad R\pi_* \mu\operatorname{hom}(F, G) \cong R\mathcal{H}om(F, G).
$$

**Theorem (Kashiwara–Schapira quantized contact transformations).** Every homogeneous symplectomorphism $\chi \colon U_1 \xrightarrow{\sim} U_2$ between conic open subsets of $T^*X_1$ and $T^*X_2$ is locally quantized by a kernel $K \in D^b(\mathbf{k}_{X_1 \times X_2})$ inducing a triangulated equivalence

$$
D^b(\mathbf{k}_{X_1}; U_1) \xrightarrow{\sim} D^b(\mathbf{k}_{X_2}; U_2)
$$

compatible with microsupport and $\mu\operatorname{hom}$.

## Expansion

A good expansion contains:

1. **Fourier–Sato transform:** equivalence between conic sheaves on a real vector bundle $E \to Z$ and conic sheaves on its dual $E^* \to Z$.
2. **Specialization $\nu_M$ and Sato microlocalization $\mu_M$:** deformation to the normal cone, definition of $\mu_M = (\nu_M)^\wedge$, and construction of $\mu\operatorname{hom}(F, G)$.
3. **Microlocal category $D^b(\mathbf{k}_X; \Omega)$:** use the linked localization for the chosen open set $\Omega$. Describe pure and simple sheaves along smooth Lagrangians and specify the shift and Maslov index conventions.
4. **Quantized contact transformations:** kernel composition $K \circ -$ realizing local homogeneous symplectomorphisms on $D^b(\mathbf{k}_X; \Omega)$.

## Depends on

- [The microlocal category over a subset of the cotangent bundle](microlocal-category-over-a-cotangent-subset.md)
- [Kashiwara–Schapira microsupport $\operatorname{SS}(F)$](kashiwara-schapira-microsupport.md)
- [Kashiwara–Schapira involutivity theorem for microsupport](kashiwara-schapira-involutivity-theorem.md)
- [Lagrangian microsupport of $\mathbb{R}$- and $\mathbb{C}$-constructible sheaves](microsupport-of-constructible-sheaves.md)

## Proof depends on

- [Kashiwara–Schapira involutivity theorem for microsupport](kashiwara-schapira-involutivity-theorem.md)
- [Functorial microsupport bounds under direct and inverse images](functorial-microsupport-estimates.md)

## Sources

- Masaki Kashiwara and Pierre Schapira, *Sheaves on Manifolds*, Grundlehren der mathematischen Wissenschaften 292, Springer, 1990, Chapters 3, 4, 6, and 7 (Sections 3.7, 4.3, 4.4, 6.1, and 7.2), [DOI: 10.1007/978-3-662-02661-8](https://doi.org/10.1007/978-3-662-02661-8) (not read; unverified).
