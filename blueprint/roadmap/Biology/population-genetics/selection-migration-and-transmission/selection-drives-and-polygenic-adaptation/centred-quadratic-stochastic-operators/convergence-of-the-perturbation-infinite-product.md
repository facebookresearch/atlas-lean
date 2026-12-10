# Convergence of the perturbation infinite product

The weak limit of the iterates of a centred quadratic stochastic operator on the real line involves an infinite product of rescaled powers of the perturbation's characteristic function. This page asks whether a power bound on that characteristic function is enough for the product to converge.

In the centred quadratic stochastic operator model, the offspring trait is the mean of the two parental traits plus an independent perturbation with law $G$, a probability measure on $\mathbb{R}$. The characteristic function of $G$ is $\varphi_G(s) = \int_{\mathbb{R}} e^{isx}\,dG(x)$ for $s \in \mathbb{R}$. The **infinite product** is $\prod_{j=0}^{\infty}\big(\varphi_G(s/2^j)\big)^{2^j}$, the limit as $n \to \infty$ of the partial products $\prod_{j=0}^{n-1}\big(\varphi_G(s/2^j)\big)^{2^j}$. Since $\varphi_G(0) = 1$, the bound below is required only for $s \neq 0$.

**Theorem.** Let $G$ be a probability measure on $\mathbb{R}$ such that $|1 - \varphi_G(s)| < C'|s|^{1+\epsilon}$ for all real $s \neq 0$, for some constants $C' > 0$ and $\epsilon \in (0,1)$. This is a bound which suffices for the infinite product to converge: for every $s \in \mathbb{R}$ the limit $\lim_{n\to\infty}\prod_{j=0}^{n-1}\big(\varphi_G(s/2^j)\big)^{2^j}$ exists.

## Depends on

None.

## Proof depends on

None.

## Expansion

The power-tail condition replaces the variance with a summable bound $\sum_j 2^j |s/2^j|^{1+\epsilon}$.

## Sources

- Krzysztof Bartoszek, Joachim Domsta and Małgorzata Pułka, *Weak stability of centred quadratic stochastic operators*, Bull. Malays. Math. Sci. Soc. 42(4) (2019), 1813–1830. <https://doi.org/10.1007/s40840-017-0575-8> Theorem 4.3(iii) and Remark 4.4. Locators use the numbering of the preprint, titled *Centred quadratic stochastic operators*, arXiv:1511.07506.
