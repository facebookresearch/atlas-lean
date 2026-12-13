# Operator-norm linearization of inner-product kernel matrices

Assume (A.1), (A.2) and (A.4) of the [high-dimensional inner-product kernel model](high-dimensional-inner-product-kernel-model.md), with its linearized kernel $K^{\mathrm{lin}}(X, X) = \gamma I_n + \alpha \mathbf{1}\mathbf{1}^\top + \beta X X^* / d$, and let $\theta = \tfrac12 - \tfrac{2}{8+m}$. Then for $d$ large enough and $\delta > 0$ small enough, with probability at least $1 - \delta - d^{-2}$,

$$
\bigl\| K(X, X) - K^{\mathrm{lin}}(X, X) \bigr\|_{\mathrm{op}} \le d^{-\theta} \bigl(\delta^{-1/2} + \log^{0.51} d\bigr).
$$

This is a non-asymptotic form of El Karoui's operator-norm approximation of inner-product kernel matrices.

## Depends on

- [High-dimensional inner-product kernel model](high-dimensional-inner-product-kernel-model.md)

## Proof depends on

- [Uniform concentration of normalized quadratic forms](uniform-concentration-of-normalized-quadratic-forms.md)
- [El Karoui linearization of inner-product kernel random matrices](../proportional-random-features-and-kernel-asymptotics/el-karoui-inner-product-kernel-spectrum.md): the proof uses the decomposition $K(X, X) - K^{\mathrm{lin}}(X, X) = E_1 + E_2 + E_3$ and the bound $\mathbb{E} \operatorname{tr}(E_2^4) \le C d^{-4\theta}$ from the proof of El Karoui's Theorem 2.1

## Expansion

- A settled source for this non-asymptotic bound with El Karoui's rank-one coefficient $\alpha$, which has the factor $\tfrac12$. Liang and Rakhlin's Proposition A.2 is stated with their Eq. (3.3), which omits that factor, and El Karoui's Theorem 2.1 gives the coefficient only in an asymptotic statement.

## Sources

- T. Liang and A. Rakhlin, Supplement to *Just interpolate: Kernel "Ridgeless" regression can generalize*, The Annals of Statistics 48(3) (2020), <https://doi.org/10.1214/19-AOS1849SUPP>, Proposition A.2, cited in Section 5.2 of the article. The published supplement was not accessible; it was read in the authors' version, arXiv:1808.00387v2 (2019), whose appendix numbering the article's references to the supplement match.
- N. El Karoui, *The spectrum of kernel random matrices*, The Annals of Statistics 38(1) (2010), 1–50, <https://doi.org/10.1214/08-AOS648>, Theorem 2.1 and its proof (the rank-one coefficient $f(0) + f''(0) \operatorname{trace}(\Sigma_p^2)/(2p^2)$ and the decomposition into $E_1$, $E_2$, $E_3$).
