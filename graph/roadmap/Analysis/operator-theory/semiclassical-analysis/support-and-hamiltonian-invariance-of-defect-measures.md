# Support and Hamiltonian flow invariance of semiclassical defect measures

If an $L^2$-bounded family $(u(h_j))$ with semiclassical defect measure $\mu$ solves $P(h_j) u(h_j) = o(1)$ for a real-principal-symbol operator $P(h) = \operatorname{Op}_h^w(p)$, then $\mu$ is supported in the characteristic shell $\{p = 0\}$; if $P(h_j) u(h_j) = o(h_j)$, then $\mu$ is invariant under the Hamiltonian flow $\exp(t H_p)$.

**Theorem.** Let $X = \mathbb{R}^n$ or a compact smooth manifold without boundary, let $P(h) = \operatorname{Op}_h^w(p) \in \Psi^k_h(X)$ have real-valued principal symbol $p \in C^\infty(T^*X; \mathbb{R})$ (with $P(h)$ symmetric modulo $O(h^2)$), and let $(u(h_j))$ be an $L^2$-bounded sequence with semiclassical defect measure $\mu$ on $T^*X$.

1. **Characteristic support.** If $\|P(h_j) u(h_j)\|_{L^2(X)} = o(1)$ as $j \to \infty$, then

$$
\operatorname{supp}(\mu) \subseteq \{(x, \xi) \in T^*X : p(x, \xi) = 0\}.
$$

2. **Hamiltonian flow invariance.** If moreover $\|P(h_j) u(h_j)\|_{L^2(X)} = o(h_j)$ as $j \to \infty$, then $\int_{T^*X} \{p, a\}\,d\mu = 0$ for every $a \in C_c^\infty(T^*X)$; equivalently, $H_p \mu = 0$ in $\mathcal{D}'(T^*X)$, and whenever the Hamilton flow $\varphi_t = \exp(t H_p)$ is complete on $\operatorname{supp}(\mu)$,

$$
(\varphi_t)_* \mu = \mu \qquad \text{for all } t \in \mathbb{R}.
$$

## Depends on

- [Existence of semiclassical defect measures](semiclassical-defect-measures-existence.md)
- [Canonical symplectic structure and Hamilton vector fields on $T^*X$](../fourier-integral-operators/canonical-symplectic-structure-on-cotangent-bundle.md)

## Proof depends on

- [Existence of semiclassical defect measures](semiclassical-defect-measures-existence.md)
- [Semiclassical composition and Moyal commutator expansion](semiclassical-composition-and-moyal-commutator.md)
- [Semiclassical Calderón–Vaillancourt and sharp Gårding inequalities](semiclassical-calderon-vaillancourt-and-garding.md)

## Sources

- Maciej Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics 138, American Mathematical Society, 2012, Theorems 5.3 and 5.4, [DOI: 10.1090/gsm/138](https://doi.org/10.1090/gsm/138).
- Pierre-Louis Lions and Thierry Paul, "Sur les mesures de Wigner", *Revista Matemática Iberoamericana* **9** (1993), 553–618, [DOI: 10.4171/RMI/143](https://doi.org/10.4171/RMI/143).
- Patrick Gérard and Éric Leichtnam, "Ergodic properties of eigenfunctions for the Dirichlet problem", *Duke Mathematical Journal* **71** (1993), 559–607, [DOI: 10.1215/S0012-7094-93-07122-0](https://doi.org/10.1215/S0012-7094-93-07122-0).
