# Power-tail bound on a characteristic function

In the centred quadratic stochastic operator model of inheritance, the mean of the parents' traits is perturbed by a real random variable with law $G$. This page asks how a power-law bound on the tails of a symmetric perturbation law $G$ controls the size of $1 - \varphi_G$.

Let $G$ be a probability measure on $\mathbb{R}$. $G$ is **symmetric** if $G(-A) = G(A)$ for every Borel set $A$, where $-A = \{-x : x \in A\}$. Its characteristic function is $\varphi_G(s) = \int_{\mathbb{R}} e^{isx}\,dG(x)$ for $s \in \mathbb{R}$. Its tails are the masses $G(-\infty,-x]$ and $G[x,\infty)$ for $x > 0$. Below, $C > 0$ is a constant bounding the tails, and $C' > 0$ is a further constant that depends on $G$. At $s = 0$ both sides of the bound vanish, since $\varphi_G(0) = 1$, so the strict bound is stated for $s \neq 0$.

**Proposition.** If $G$ is symmetric with $G(-\infty,-x] = G[x,\infty) \le C x^{-(1+\epsilon)}$ for all $x > 0$ and some $\epsilon \in (0,1)$, then $|1 - \varphi_G(s)| < C'|s|^{1+\epsilon}$ for every real $s \neq 0$, for some constant $C' > 0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Krzysztof Bartoszek, Joachim Domsta and Małgorzata Pułka, *Weak stability of centred quadratic stochastic operators*, Bull. Malays. Math. Sci. Soc. 42(4) (2019), 1813–1830. <https://doi.org/10.1007/s40840-017-0575-8> Proposition 5.1. Locators use the numbering of the preprint, titled *Centred quadratic stochastic operators*, arXiv:1511.07506.
