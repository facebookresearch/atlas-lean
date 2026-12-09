# Fixed-point equation for centred QSO weak limits

This page works on the real line. It asks what equation the weak limit of the iterates of a centred quadratic stochastic operator must satisfy, relating the characteristic function of the limit to that of the perturbation law.

A **quadratic stochastic operator** on finite signed measures is a symmetric bilinear map $\mathbf{Q}$ with $\|\mathbf{Q}(F_1,F_2)\|_{TV} = \|F_1\|_{TV}\|F_2\|_{TV}$, where $\|\cdot\|_{TV}$ is the total variation norm, that maps pairs of non-negative measures to non-negative measures. Its iterates on probability measures are $\mathbb{Q}^0(F) = F$ and $\mathbb{Q}^{n+1}(F) = \mathbf{Q}(\mathbb{Q}^n(F), \mathbb{Q}^n(F))$. For a probability measure $G$ on $\mathbb{R}$ the **centred** quadratic stochastic operator is

$$\mathbf{Q}_G(F_1,F_2) = \dot F_1 * \dot F_2 * G, \qquad \dot F(A) := F(2A),$$

where $2A = \{2x : x \in A\}$ and $(F_1 * F_2)(A) = \int_{\mathbb{R}} F_1(A - y)\,dF_2(y)$ is convolution. In other words, the offspring trait is $\tfrac12(X + X') + Y$ with independent parental traits $X \sim F_1$, $X' \sim F_2$ and perturbation $Y \sim G$. Write $\mathbb{Q}_G^n$ for the iterates of $\mathbf{Q}_G$. The characteristic function of a probability measure $H$ on $\mathbb{R}$ is $\varphi_H(s) = \int_{\mathbb{R}} e^{isx}\,dH(x)$ for $s \in \mathbb{R}$.

$\mathbf{Q}_G$ is **weakly asymptotically stable** at a probability measure $F$ if there is a probability measure $H^{(\infty)}$, its **limit**, such that $\mathbb{Q}_G^n(F)$ converges weakly to $H^{(\infty)}$. Weak convergence means that $\int f\,d\mathbb{Q}_G^n(F) \to \int f\,dH^{(\infty)}$ for every bounded continuous $f$.

**Theorem.** Let $F$ and $G$ be probability measures on $\mathbb{R}$. If $\mathbf{Q}_G$ is weakly asymptotically stable at $F$ with limit $H^{(\infty)}$, then $\varphi_{H^{(\infty)}}(s) = \big(\varphi_{H^{(\infty)}}(s/2)\big)^2\varphi_G(s)$ for all $s$.

## Depends on

None.

## Proof depends on

- [Lévy's continuity theorem](../../../../../Probability/characteristic-functions/levy-continuity-theorem/levy-continuity-of-char-fun.md)

## Expansion

The characteristic function of $\mathbf{Q}_G(F,F)$ is $\varphi_F(s/2)^2\varphi_G(s)$.

## Sources

- Krzysztof Bartoszek, Joachim Domsta and Małgorzata Pułka, *Weak stability of centred quadratic stochastic operators*, Bull. Malays. Math. Sci. Soc. 42(4) (2019), 1813–1830. <https://doi.org/10.1007/s40840-017-0575-8> Theorem 4.5(i). Locators use the numbering of the preprint, titled *Centred quadratic stochastic operators*, arXiv:1511.07506.
