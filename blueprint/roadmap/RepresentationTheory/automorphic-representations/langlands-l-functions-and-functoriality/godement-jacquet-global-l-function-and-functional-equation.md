# Godement–Jacquet global L-function and functional equation for GLₙ

For a cuspidal automorphic representation $\pi = \bigotimes'_v \pi_v$ of $\mathrm{GL}_n(\mathbb{A}_K)$ with $n \ge 2$, the completed Godement–Jacquet $L$-function $L(s, \pi) = \prod_v L(s, \pi_v)$ is entire and satisfies a functional equation relating $L(s, \pi)$ and $L(1 - s, \tilde{\pi})$.

Let $K$ be a number field with adele ring $\mathbb{A}_K$, and let $\pi = \bigotimes'_v \pi_v$ be a cuspidal automorphic representation of $\mathrm{GL}_n(\mathbb{A}_K)$ ($n \ge 2$) with contragredient $\tilde{\pi} = \bigotimes'_v \tilde{\pi}_v$. Fix a nontrivial continuous additive character $\psi = \prod_v \psi_v$ of $\mathbb{A}_K / K$.

**Theorem (Godement–Jacquet global theorem).** The Euler product $L(s, \pi) = \prod_v L(s, \pi_v)$, convergent in a right half-plane, extends to an entire function on $\mathbb{C}$ and satisfies a functional equation relating $L(s, \pi)$ and $L(1 - s, \tilde{\pi})$.

## Expansion

The following refinements are stated in Godement–Jacquet (LNM 260, Theorem 13.8) and Jacquet (PSPUM 33) but are not settled by a source checked at review, so they are kept out of the statement:

1. For a factorizable Schwartz–Bruhat function $\Phi = \prod_v \Phi_v \in \mathcal{S}(M_n(\mathbb{A}_K))$ and a factorizable global matrix coefficient $f(g) = \prod_v f_v(g_v)$ of $\pi$ (built from cusp forms $\varphi \in \pi$ and $\tilde{\varphi} \in \tilde{\pi}$ by integrating $\varphi(hg)\tilde{\varphi}(h)$ over the quotient of $\mathrm{GL}_n(\mathbb{A}_K)$ by $Z(\mathbb{A}_K)\mathrm{GL}_n(K)$), form the global zeta integral

    $$Z(\Phi, s, f) = \int_{\mathrm{GL}_n(\mathbb{A}_K)} \Phi(g)\,f(g)\,\lvert \det g \rvert_{\mathbb{A}}^{s+(n-1)/2}\,dg.$$

    For $\mathrm{Re}(s)$ large the global zeta integral and the Euler product converge absolutely and $Z(\Phi, s, f) = \prod_v Z_v(\Phi_v, s, f_v)$.
2. $L(s, \pi)$ is bounded in vertical strips of finite width.
3. For $n = 1$, $L(s, \pi)$ is entire unless $\pi = \lvert \cdot \rvert_{\mathbb{A}}^{s_0}$, in which case it has simple poles at $s = -s_0$ and $s = 1 - s_0$.
4. The functional equation reads $L(s, \pi) = \varepsilon(s, \pi)\,L(1 - s, \tilde{\pi})$ with $\varepsilon(s, \pi) = \prod_v \varepsilon(s, \pi_v, \psi_v)$, a finite product independent of $\psi$.

Key mechanism: cuspidality of $\varphi$ eliminates all degenerate (singular-matrix, including the zero-matrix $X = 0$) terms in Poisson summation on $M_n(\mathbb{A}_K)$ whenever $n \ge 2$: every nonzero singular matrix in $M_n(K)$ integrates against a unipotent radical of a proper parabolic subgroup and vanishes by cuspidality, while the $X = 0$ term vanishes because cusp forms on $\mathrm{GL}_n$ ($n \ge 2$) have zero integral over the quotient of $\mathrm{GL}_n(\mathbb{A}_K)$ by $Z(\mathbb{A}_K)\mathrm{GL}_n(K)$.

## Depends on

- [Tensor product theorem for automorphic representations](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md), for the restricted tensor product factorization $\pi = \bigotimes'_v \pi_v$
- [Rapid decay of cusp forms](../automorphic-forms-on-reductive-groups/rapid-decay-of-cusp-forms.md), for rapid decay of cusp forms ensuring convergence of global matrix coefficients
- [Poisson summation formula for adeles](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-poisson-summation.md), for Poisson summation on the adelic vector space $M_n(\mathbb{A}_K)$

## Proof depends on

- [Poisson summation formula for adeles](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-poisson-summation.md), for the global symmetry $Z(\Phi, s, f) = Z(\widehat{\Phi}, 1-s, \check{f})$ via Poisson summation on $M_n(\mathbb{A}_K)$
- [Rapid decay of cusp forms](../automorphic-forms-on-reductive-groups/rapid-decay-of-cusp-forms.md), for rapid decay and vanishing of singular-matrix terms by cuspidality when $n \ge 2$
- [Tensor product theorem for automorphic representations](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md), for expressing global matrix coefficients as products of local matrix coefficients

## Sources

- S. Gelbart and H. Jacquet, "A relation between automorphic representations of GL(2) and GL(3)", *Ann. Sci. École Norm. Sup.* (4) 11 (1978), 471–542, Introduction ([DOI](https://doi.org/10.24033/asens.1355)).
- R. Godement and H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Math. 260, Springer, 1972, Part II, §13, Theorem 13.8, pp. 176–184 ([DOI](https://doi.org/10.1007/BFb0070263)).
- H. Jacquet, "Principal L-functions of the linear group", Proc. Sympos. Pure Math. 33, Part 2, AMS, 1979, pp. 63–86, §11 ([AMS](https://www.ams.org/books/pspum/033.2/)).
