# Godement–Jacquet global L-function and functional equation for GLₙ

For a cuspidal automorphic representation $\pi = \bigotimes'_v \pi_v$ of $\mathrm{GL}_n(\mathbb{A}_K)$, the completed Godement–Jacquet $L$-function $L(s, \pi) = \prod_v L(s, \pi_v)$ extends meromorphically to $\mathbb{C}$ (entire for $n \ge 2$), is bounded in vertical strips, and satisfies $L(s, \pi) = \varepsilon(s, \pi)\,L(1 - s, \tilde{\pi})$.

Let $K$ be a number field with adele ring $\mathbb{A}_K$, and let $\pi = \bigotimes'_v \pi_v$ be a cuspidal automorphic representation of $\mathrm{GL}_n(\mathbb{A}_K)$ ($n \ge 1$) with contragredient $\tilde{\pi} = \bigotimes'_v \tilde{\pi}_v$. Fix a nontrivial continuous additive character $\psi = \prod_v \psi_v$ of $\mathbb{A}_K / K$.

For a factorizable Schwartz–Bruhat function $\Phi = \prod_v \Phi_v \in \mathcal{S}(M_n(\mathbb{A}_K))$ and a factorizable global matrix coefficient $f(g) = \prod_v f_v(g_v)$ of $\pi$ (built from cusp forms $\varphi \in \pi$ and $\tilde{\varphi} \in \tilde{\pi}$ by integrating $\varphi(hg)\tilde{\varphi}(h)$ over the quotient of $\mathrm{GL}_n(\mathbb{A}_K)$ by $Z(\mathbb{A}_K)\mathrm{GL}_n(K)$), form the global zeta integral

$$Z(\Phi, s, f) = \int_{\mathrm{GL}_n(\mathbb{A}_K)} \Phi(g)\,f(g)\,\lvert \det g \rvert_{\mathbb{A}}^{s+(n-1)/2}\,dg.$$

**Theorem (Godement–Jacquet global theorem).**

1. **Euler product.** There exists $\sigma_1(\pi) \in \mathbb{R}$ such that for $\mathrm{Re}(s) > \sigma_1(\pi)$ the global zeta integral and Euler product $L(s, \pi) = \prod_v L(s, \pi_v)$ converge absolutely and satisfy

    $$Z(\Phi, s, f) = \prod_v Z_v(\Phi_v, s, f_v).$$

2. **Analytic continuation and poles.** The completed $L$-function $L(s, \pi)$ extends meromorphically to $\mathbb{C}$ and is bounded in vertical strips $\sigma_a \le \mathrm{Re}(s) \le \sigma_b$ (away from poles). When $n \ge 2$, $L(s, \pi)$ is **entire** on $\mathbb{C}$; when $n = 1$, it is entire unless $\pi = \lvert \cdot \rvert_{\mathbb{A}}^{s_0}$, in which case it has simple poles at $s = -s_0$ and $s = 1 - s_0$.
3. **Global functional equation.** Writing $\varepsilon(s, \pi) = \prod_v \varepsilon(s, \pi_v, \psi_v)$ (a finite product independent of $\psi$),

    $$L(s, \pi) = \varepsilon(s, \pi)\,L(1 - s, \tilde{\pi}).$$

Key mechanism: cuspidality of $\varphi$ eliminates all degenerate (singular-matrix, including the zero-matrix $X = 0$) terms in Poisson summation on $M_n(\mathbb{A}_K)$ whenever $n \ge 2$: every nonzero singular matrix in $M_n(K)$ integrates against a unipotent radical of a proper parabolic subgroup and vanishes by cuspidality, while the $X = 0$ term vanishes because cusp forms on $\mathrm{GL}_n$ ($n \ge 2$) have zero integral over the quotient of $\mathrm{GL}_n(\mathbb{A}_K)$ by $Z(\mathbb{A}_K)\mathrm{GL}_n(K)$.

## Depends on

- [Godement–Jacquet local functional equation and local L- and ε-factors](godement-jacquet-local-functional-equation.md), for the local $L$- and $\varepsilon$-factors and unramified evaluation
- [Tensor product theorem for automorphic representations](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md), for the restricted tensor product factorization $\pi = \bigotimes'_v \pi_v$
- [Rapid decay of cusp forms](../automorphic-forms-on-reductive-groups/rapid-decay-of-cusp-forms.md), for rapid decay of cusp forms ensuring convergence of global matrix coefficients
- [Poisson summation formula for adeles](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-poisson-summation.md), for Poisson summation on the adelic vector space $M_n(\mathbb{A}_K)$

## Proof depends on

- [Godement–Jacquet local functional equation and local L- and ε-factors](godement-jacquet-local-functional-equation.md), for dividing out local ratios $Z_v/L_v$ and deducing $\varepsilon(s, \pi) = \prod_v \varepsilon(s, \pi_v, \psi_v)$
- [Poisson summation formula for adeles](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-poisson-summation.md), for the global symmetry $Z(\Phi, s, f) = Z(\widehat{\Phi}, 1-s, \check{f})$ via Poisson summation on $M_n(\mathbb{A}_K)$
- [Rapid decay of cusp forms](../automorphic-forms-on-reductive-groups/rapid-decay-of-cusp-forms.md), for rapid decay and vanishing of singular-matrix terms by cuspidality when $n \ge 2$
- [Tensor product theorem for automorphic representations](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md), for expressing global matrix coefficients as products of local matrix coefficients

## Sources

- R. Godement and H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Math. 260, Springer, 1972, Part II, §13, Theorem 13.8, pp. 176–184 ([DOI](https://doi.org/10.1007/BFb0070263)).
- H. Jacquet, "Principal L-functions of the linear group", Proc. Sympos. Pure Math. 33, Part 2, AMS, 1979, pp. 63–86, §11 ([AMS](https://www.ams.org/books/pspum/033.2/)).
