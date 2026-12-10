# Stable-index-one limit for Cauchy-type tails

This page concerns perturbation laws on the real line whose tails decay like $1/x$. That decay is the borderline exponent left out of the power-tail bound used for centred quadratic stochastic operators. The page asks how the rescaled powers $(\varphi_G(s/n))^n$ of their characteristic functions behave as $n$ grows.

In the centred quadratic stochastic operator model, the offspring trait is the mean of the two parental traits plus an independent perturbation with law $G$, a probability measure on $\mathbb{R}$. $G$ is **symmetric** if $G(-A) = G(A)$ for every Borel set $A$. Its characteristic function is $\varphi_G(s) = \int_{\mathbb{R}} e^{isx}\,dG(x)$ for $s \in \mathbb{R}$. The tails of $G$ have exponent $1+\epsilon$ when they decay like $x^{-(1+\epsilon)}$. $G$ has **Cauchy-type tails** with constant $C > 0$ when this exponent is $1$, that is $\epsilon = 0$: as $x \to \infty$,

$$G(-\infty,-x] = C x^{-1} + o(x^{-1}), \qquad G[x,\infty) = C x^{-1} + o(x^{-1}).$$

The **stable-index-one case** is the case where the limit of $(\varphi_G(s/n))^n$ is the characteristic function of a stable law with characteristic exponent $1$, which is a Cauchy law.

**Theorem.** Let $G$ be a symmetric probability measure on $\mathbb{R}$ with Cauchy-type tails with constant $C > 0$. Then perturbations with Cauchy-type tails (exponent $\epsilon = 0$) correspond to the stable-index-one case, where $(\varphi_G(s/n))^n \to e^{-C\pi|s|}$ as $n \to \infty$, for every $s \in \mathbb{R}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Krzysztof Bartoszek, Joachim Domsta and Małgorzata Pułka, *Weak stability of centred quadratic stochastic operators*, Bull. Malays. Math. Sci. Soc. 42(4) (2019), 1813–1830. <https://doi.org/10.1007/s40840-017-0575-8> Corollary 5.3. Locators use the numbering of the preprint, titled *Centred quadratic stochastic operators*, arXiv:1511.07506.
