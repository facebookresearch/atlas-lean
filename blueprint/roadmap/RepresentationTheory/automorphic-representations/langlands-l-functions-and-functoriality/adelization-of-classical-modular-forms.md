# Adelization of classical modular forms to GL₂(𝔸_ℚ)

Every classical holomorphic cusp form $f \in S_k(\Gamma_0(N), \chi)$ lifts to a cuspidal automorphic form $\varphi_f$ on the adelic quotient of $\mathrm{GL}_2(\mathbb{A}_\mathbb{Q})$ whose generated representation $\pi_f = \bigotimes'_v \pi_{f,v}$ matches classical Hecke eigenvalues with unramified Satake parameters.

Let $k \ge 1$ and $N \ge 1$ be integers, and let $\chi \colon (\mathbb{Z}/N\mathbb{Z})^\times \to \mathbb{C}^\times$ be a Dirichlet character satisfying the parity condition $\chi(-1) = (-1)^k$. Let $\omega_\chi$ on $\mathbb{Q}^\times \backslash \mathbb{A}_\mathbb{Q}^\times$ be the unique finite-order idele class character trivial on $\mathbb{R}_{>0}$ and satisfying $\omega_\chi(u) = \prod_{p \mid N} \chi_p(u_p)^{-1}$ for $u \in \widehat{\mathbb{Z}}^\times$ (where $\chi = \prod_{p \mid N} \chi_p$); then $\omega_{\chi, p}(p) = \chi(p)$ for every prime $p \nmid N$ and $\omega_{\chi, \infty}(-1) = (-1)^k$. Define $\tilde{\chi}(k_0) = \prod_{p \mid N} \chi_p(d_p)^{-1}$ for $k_0 = (k_p) \in K_0(N)$ with lower-right entry $d_p \in \mathbb{Z}_p^\times$.

For $g_\infty \in \mathrm{GL}_2^+(\mathbb{R})$ with entries $a, b, c, d$ and $f \in S_k(\Gamma_0(N), \chi)$, let $(f |_k g_\infty)(z)$ denote $(\det g_\infty)^{k/2}(cz+d)^{-k} f((az+b)/(cz+d))$.

**Theorem (Adelization of classical holomorphic cusp forms).**

1. **Well-defined adelic lift.** For every $f \in S_k(\Gamma_0(N), \chi)$, the function $\varphi_f \colon \mathrm{GL}_2(\mathbb{A}_\mathbb{Q}) \to \mathbb{C}$ defined via the factorization $\mathrm{GL}_2(\mathbb{A}_\mathbb{Q})$ as $\mathrm{GL}_2(\mathbb{Q})\,\mathrm{GL}_2^+(\mathbb{R})\,K_0(N)$ by

    $$\varphi_f(\gamma g_\infty k_0) = (f \vert_k g_\infty)(i)\,\tilde{\chi}(k_0), \qquad \gamma \in \mathrm{GL}_2(\mathbb{Q}),\; g_\infty \in \mathrm{GL}_2^+(\mathbb{R}),\; k_0 \in K_0(N),$$

    is well-defined and is a cuspidal automorphic form on $\mathrm{GL}_2(\mathbb{A}_{\mathbb{Q}})$ with central character $\omega_\chi$, right $K_0(N)$-character $\tilde{\chi}$, and $\mathrm{SO}(2)$-weight $k$.
2. **Matching of Hecke operators and Satake parameters.** If $f$ is a normalized Hecke newform with $T_p^{\mathrm{class}} f = a_p f$ for every prime $p \nmid N$, then $\varphi_f$ generates an irreducible cuspidal automorphic representation $\pi_f = \bigotimes'_v \pi_{f,v}$ of $\mathrm{GL}_2(\mathbb{A}_{\mathbb{Q}})$ whose archimedean component $\pi_{f,\infty}$ is the discrete series representation $D_k$ (if $k \ge 2$) or weight-$1$ limit of discrete series (if $k = 1$), and whose local component $\pi_{f,p}$ at every prime $p \nmid N$ is unramified with spherical Hecke eigenvalue $\lambda_p = p^{1 - k/2} a_p$ for the operator $T_p = \mathbf{1}_{K_p \mathrm{diag}(p,1) K_p}$ ($\mathrm{vol}(K_p) = 1$), central eigenvalue $\omega_p = \chi(p)$, and Satake parameter $A_p = \mathrm{diag}(\alpha_p, \beta_p)$ satisfying $\alpha_p + \beta_p = p^{-(k-1)/2} a_p$ and $\alpha_p \beta_p = \chi(p)$, so that

    $$L(s - (k - 1)/2, \pi_{f,p}) = \bigl(1 - a_p p^{-s} + \chi(p) p^{k-1-2s}\bigr)^{-1} = L_p^{\mathrm{class}}(s, f).$$

Boundary check: the parity condition $\chi(-1) = (-1)^k$ is necessary because $-I_2 \in \Gamma_0(N)$ acts by $(-1)^k$ under the weight-$k$ slash action; without it $S_k(\Gamma_0(N), \chi) = \{0\}$.

## Depends on

- [Strong approximation for SL₂ and adelic factorization of GL₂(𝔸_ℚ)](strong-approximation-for-gl2-and-sl2.md), for $\mathrm{GL}_2(\mathbb{A}_\mathbb{Q})$ as $\mathrm{GL}_2(\mathbb{Q}) \mathrm{GL}_2^+(\mathbb{R}) K_0(N)$
- [Automorphic forms, cusp forms and automorphic representations](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md), for cuspidal automorphic forms and automorphic representations
- [Tensor product theorem for automorphic representations](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md), for the Flath restricted tensor-product decomposition $\pi_f = \bigotimes'_v \pi_{f,v}$
- [Is Adelic Lift Of](../../../NumberTheory/not-yet-classified/adelic-lift/is-adelic-lift-of.md), for the weight-two adelic lift baseline
- [Normalized common eigenfunctions of the $T_n$](../../../NumberTheory/modular-forms-q-series/hecke-operators/is-normalized-common-eigenfunction.md), for normalized common Hecke eigenfunctions
- [Satake power sums](../../../NumberTheory/modular-forms-q-series/modular-forms/automorphic-forms-on-adelic-gl/satake-pow.md), for Satake parameters of unramified local components

## Proof depends on

- [Strong approximation for SL₂ and adelic factorization of GL₂(𝔸_ℚ)](strong-approximation-for-gl2-and-sl2.md), for well-definedness on $\Gamma_0(N)$ as the intersection of $\mathrm{GL}_2(\mathbb{Q})$ and $\mathrm{GL}_2^+(\mathbb{R}) K_0(N)$
- [Automorphic forms, cusp forms and automorphic representations](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md), for moderate growth, $Z(\mathfrak{g})$-finiteness via the Cauchy–Riemann operator, and cuspidality
- [Tensor product theorem for automorphic representations](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md), for factoring the generated representation into local components $\pi_{f,v}$
- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md), for reading off Satake parameters at primes $p \nmid N$ from the local spherical Hecke eigenvalue

## Sources

- S. S. Gelbart, *Automorphic Forms on Adele Groups*, Annals of Mathematics Studies 83, Princeton University Press, 1975, §3.A–§3.C, Theorem 3.7 and Proposition 3.10, pp. 42–56 ([DOI](https://doi.org/10.1515/9781400881611)).
- D. Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997, §3.6 (Automorphic representations and classical modular forms) ([DOI](https://doi.org/10.1017/CBO9780511609572)).
