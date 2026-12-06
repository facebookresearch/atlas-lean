# Adelization of Maass cusp forms on GL₂(𝔸_ℚ)

Every classical Hecke–Maass cusp form $f$ on $\Gamma_0(N) \backslash \mathbb{H}$ with Laplace eigenvalue $\lambda = \frac{1}{4} + r^2$ lifts to an irreducible cuspidal automorphic representation $\pi_f$ of $\mathrm{GL}_2(\mathbb{A}_{\mathbb{Q}})$ whose archimedean component is a spherical principal or complementary series.

Let $N \ge 1$ be an integer, let $\chi$ be an even Dirichlet character modulo $N$ ($\chi(-1) = 1$) with associated idele class character $\omega_\chi$ and $K_0(N)$-character $\tilde{\chi}(k_0) = \prod_{p \mid N} \chi_p(d_p)^{-1}$, and let $f \colon \mathbb{H} \to \mathbb{C}$ be a nonzero **Maass cusp form** of weight $0$, level $N$, and nebentypus $\chi$: $f$ is smooth, satisfies $f(\gamma z) = \chi(d) f(z)$ for $\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Gamma_0(N)$, is an eigenfunction of the hyperbolic Laplacian $\Delta = -y^2(\partial_x^2 + \partial_y^2)$ with eigenvalue $\lambda = \frac{1}{4} + r^2$ ($r \in \mathbb{C}$), has moderate growth, and has vanishing constant Fourier term at every cusp of $\Gamma_0(N)$.

**Theorem (Adelization of Hecke–Maass cusp forms).**

1. **Adelic lift.** Using $\mathrm{GL}_2(\mathbb{A}_\mathbb{Q})$ factors as $\mathrm{GL}_2(\mathbb{Q})\,\mathrm{GL}_2^+(\mathbb{R})\,K_0(N)$, define

    $$\varphi_f(\gamma g_\infty k_0) = f(g_\infty \cdot i)\,\tilde{\chi}(k_0), \qquad \gamma \in \mathrm{GL}_2(\mathbb{Q}),\; g_\infty \in \mathrm{GL}_2^+(\mathbb{R}),\; k_0 \in K_0(N).$$

    Then $\varphi_f$ is a well-defined $\mathrm{SO}(2)$-invariant cuspidal automorphic form on $\mathrm{GL}_2(\mathbb{A}_{\mathbb{Q}})$ of central character $\omega_\chi$, annihilated by $\mathcal{C} + \lambda$ where $\mathcal{C} = -\Delta$ is the Casimir element of $\mathfrak{sl}_2(\mathbb{C})$ (normalized so that $\mathcal{C}$ acts as $-\lambda$ when $\Delta f = \lambda f$).
2. **Archimedean and finite local components.** If $f$ is a normalized Hecke–Maass newform of parity $\epsilon \in \{1, \mathrm{sgn}\}$ (according to $f(-\bar{z}) = \epsilon(-1) f(z)$, i.e. even for $\epsilon = 1$ and odd for $\epsilon = \mathrm{sgn}$) with normalized Hecke eigenvalues $T_p^{\mathrm{norm}} f = a_p f$ (where $T_p^{\mathrm{norm}} = p^{-1/2} T_p^{\mathrm{adelic}}$ so that the Ramanujan bound reads $\lvert a_p \rvert \le 2$), then $\varphi_f$ generates an irreducible unitary cuspidal automorphic representation $\pi_f = \bigotimes'_v \pi_{f,v}$ such that:
   - at $\infty$, $\pi_{f,\infty}$ is the irreducible spherical principal series $\mathcal{B}(\epsilon |\cdot|^{ir}, \epsilon |\cdot|^{-ir})$ (tempered when $r \in \mathbb{R}$, i.e. $\lambda \ge 1/4$) or spherical complementary series $\mathcal{B}(\epsilon |\cdot|^\sigma, \epsilon |\cdot|^{-\sigma})$ ($\sigma \in (0, 1/2)$, i.e. $0 < \lambda < 1/4$);
   - at every prime $p \nmid N$, $\pi_{f,p}$ is unramified with Satake parameter $A_p = \mathrm{diag}(\alpha_p, \beta_p)$ satisfying $\alpha_p + \beta_p = a_p$ and $\alpha_p \beta_p = \chi(p)$.

Archimedean Ramanujan (Selberg eigenvalue conjecture): $\pi_{f,\infty}$ is tempered for every Maass cusp form if and only if $\lambda \ge 1/4$ for all congruence subgroups $\Gamma_0(N)$.

## Depends on

- [Strong approximation for SL₂ and adelic factorization of GL₂(𝔸_ℚ)](strong-approximation-for-gl2-and-sl2.md), for $\mathrm{GL}_2(\mathbb{A}_\mathbb{Q})$ as $\mathrm{GL}_2(\mathbb{Q}) \mathrm{GL}_2^+(\mathbb{R}) K_0(N)$
- [Adelization of classical modular forms to GL₂(𝔸_ℚ)](adelization-of-classical-modular-forms.md), for the adelic lift construction and comparison with holomorphic weight-$k$ forms
- [Automorphic forms, cusp forms and automorphic representations](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md), for cuspidal automorphic forms and Casimir finiteness
- [Tensor product theorem for automorphic representations](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md), for the restricted tensor-product decomposition $\pi_f = \bigotimes'_v \pi_{f,v}$

## Proof depends on

- [Strong approximation for SL₂ and adelic factorization of GL₂(𝔸_ℚ)](strong-approximation-for-gl2-and-sl2.md), for well-definedness on $\Gamma_0(N)$
- [Admissible representations of real reductive groups](../../reductive-groups-over-local-fields/representations-of-real-reductive-groups/admissible-representations-of-real-reductive-groups.md), for identifying the Casimir eigenvalue $\lambda = 1/4 + r^2$ with spherical principal/complementary series
- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md), for reading Satake parameters from the local Hecke eigenvalues at $p \nmid N$

## Sources

- D. Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997, §3.6 and §2.5 (Automorphic representations and Maass forms) ([DOI](https://doi.org/10.1017/CBO9780511609572)).
- S. S. Gelbart, *Automorphic Forms on Adele Groups*, Princeton University Press, 1975, §3.A–§3.C, pp. 42–58 ([DOI](https://doi.org/10.1515/9781400881611)).
