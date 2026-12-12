# Local Weyl law and semiclassical quantum variance bound

For an orthonormal Laplace eigenbasis $(\varphi_j)$ on a closed Riemannian manifold $(M, g)$, the local Weyl law averages $\langle A \varphi_j, \varphi_j \rangle$ to the Liouville integral of $\sigma_0(A)$ on $S^*M$, and Egorov time averaging bounds the mean-square eigenfunction variance by the classical $L^2$ variance of the time average along geodesic flow.

Let $(M, g)$ be a compact connected smooth $n$-dimensional Riemannian manifold without boundary ($n \ge 2$), let $(\varphi_j)_{j \ge 0}$ be an orthonormal basis of $L^2(M)$ with $-\Delta_g \varphi_j = \lambda_j \varphi_j$ ($0 = \lambda_0 < \lambda_1 \le \cdots$), and let $\mu_L$ denote the normalized Liouville probability measure on the unit cosphere bundle $S^*M = \{(x, \xi) \in T^*M : |\xi|_g = 1\}$. For $a \in C^\infty(S^*M)$ and $T > 0$, define the classical Birkhoff time average

$$
\langle a \rangle_T(\rho) = \frac{1}{T} \int_0^T a(\varphi_t(\rho))\,dt,
$$

where $\varphi_t$ is the geodesic flow on $S^*M$, and write $\bar{a} = \int_{S^*M} a\,d\mu_L$.

**Lemma (Local Weyl law and quantum variance).** Let $A \in \Psi^0_{\mathrm{cl}}(M)$ have principal symbol $a = \sigma_0(A)|_{S^*M}$.

1. **Local Weyl law:**

$$
\lim_{\lambda \to +\infty} \frac{1}{N(\lambda)} \sum_{\lambda_j \le \lambda} \langle A \varphi_j, \varphi_j \rangle_{L^2(M)} = \int_{S^*M} a\,d\mu_L.
$$

2. **Quantum variance bound:** for every fixed $T > 0$,

$$
\limsup_{\lambda \to +\infty} \frac{1}{N(\lambda)} \sum_{\lambda_j \le \lambda} \bigl|\langle A \varphi_j, \varphi_j \rangle_{L^2(M)} - \bar{a}\bigr|^2 \le \int_{S^*M} |\langle a \rangle_T - \bar{a}|^2\,d\mu_L.
$$

## Depends on

- [Weyl's eigenvalue counting law with sharp Hörmander remainder](sharp-weyl-eigenvalue-counting-law.md)
- [Semiclassical Egorov theorem](semiclassical-egorov-theorem.md)
- [Liouville's theorem for Hamiltonian flows](../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md)

## Proof depends on

- [Weyl's eigenvalue counting law with sharp Hörmander remainder](sharp-weyl-eigenvalue-counting-law.md)
- [Semiclassical Egorov theorem](semiclassical-egorov-theorem.md)
- [Helffer–Sjöstrand semiclassical functional calculus and trace formula](helffer-sjostrand-semiclassical-functional-calculus.md)
- [Semiclassical Calderón–Vaillancourt and sharp Gårding inequalities](semiclassical-calderon-vaillancourt-and-garding.md)

## Sources

- Maciej Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics 138, American Mathematical Society, 2012, Chapter 15 (Theorem 15.3 and Lemma 15.4), [DOI: 10.1090/gsm/138](https://doi.org/10.1090/gsm/138).
- Yves Colin de Verdière, "Ergodicité et fonctions propres du laplacien", *Communications in Mathematical Physics* **102** (1985), 497–502, [DOI: 10.1007/bf01209296](https://doi.org/10.1007/bf01209296).
