# Operator-norm linearization of inner-product kernel matrices

Assume (A.1), (A.2) and (A.4) of the [high-dimensional inner-product kernel model](high-dimensional-inner-product-kernel-model.md), and assume in addition that $h''(0) = 0$, so that $\alpha = h(0)$ and its linearized kernel is $K^{\mathrm{lin}}(X, X) = \gamma I_n + h(0) \mathbf{1}\mathbf{1}^\top + \beta X X^\top / d$. Let $K(X, X)$ be the kernel Gram matrix of $x_1, \dots, x_n$, and let $\theta = \tfrac12 - \tfrac{2}{8+m}$. Then for $d$ large enough and $\delta > 0$ small enough, with probability at least $1 - \delta - d^{-2}$,

$$
\bigl\| K(X, X) - K^{\mathrm{lin}}(X, X) \bigr\|_{\mathrm{op}} \le d^{-\theta} \bigl(\delta^{-1/2} + \log^{0.51} d\bigr).
$$

## Depends on

- [High-dimensional inner-product kernel model](high-dimensional-inner-product-kernel-model.md)
- [Kernel Gram matrix](../../../../../Analysis/hilbert-spaces/representer-theorem/kernel-gram.md)

## Proof depends on

- [Uniform concentration of normalized quadratic forms](uniform-concentration-of-normalized-quadratic-forms.md)

## Expansion

- Pages for the bounds on the three terms of the decomposition $K(X, X) - K^{\mathrm{lin}}(X, X) = E_1 + E_2 + E_3$ that the proof uses: $\|E_1\|_{\mathrm{op}} \le \tfrac12 d^{-\theta} \log^{0.51} d$ and $\|E_3\|_{\mathrm{op}} \le \tfrac12 d^{-\theta} \log^{0.51} d$ with probability at least $1 - d^{-2}$, and $\mathbb{E} \operatorname{Tr}(E_2^4) \le C d^{-4\theta}$, under (A.1), (A.2) and (A.4). The source takes them from the proof of El Karoui's Theorem 2.1.

## Related topics

- [El Karoui linearization of inner-product kernel random matrices](../proportional-random-features-and-kernel-asymptotics/el-karoui-inner-product-kernel-spectrum.md): the asymptotic statement, in probability

## Sources

- T. Liang and A. Rakhlin, *Just interpolate: Kernel "Ridgeless" regression can generalize*, The Annals of Statistics 48(3) (2020), 1329–1347, <https://doi.org/10.1214/19-AOS1849>, Section 5.2, p. 1338: Eqs. (3.3) and (5.5) and the bound of Proposition A.2, restated in the proof of Theorem 2.
- T. Liang and A. Rakhlin, Supplement to *Just interpolate: Kernel "Ridgeless" regression can generalize*, The Annals of Statistics 48(3) (2020), <https://doi.org/10.1214/19-AOS1849SUPP>; read in the authors' version, arXiv:1808.00387v2 (2019), numbering and page numbers of that version: Appendix A, Proposition A.2 and its proof, p. 23.
- N. El Karoui, *The spectrum of kernel random matrices*, The Annals of Statistics 38(1) (2010), 1–50, <https://doi.org/10.1214/08-AOS648>, Theorem 2.1 and its proof (the decomposition into $E_1$, $E_2$, $E_3$).
