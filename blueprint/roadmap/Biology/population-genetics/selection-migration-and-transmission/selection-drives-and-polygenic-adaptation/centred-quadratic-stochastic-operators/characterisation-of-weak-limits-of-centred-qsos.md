# Characterisation of weak limits of centred QSOs

This page works on the real line. It asks which probability measures arise as weak limits of the iterates of some centred quadratic stochastic operator, started from some initial trait distribution.

A **quadratic stochastic operator** on finite signed measures is a symmetric bilinear map $\mathbf{Q}$ with $\|\mathbf{Q}(F_1,F_2)\|_{TV} = \|F_1\|_{TV}\|F_2\|_{TV}$, where $\|\cdot\|_{TV}$ is the total variation norm, that maps pairs of non-negative measures to non-negative measures. Its iterates on probability measures are $\mathbb{Q}^0(F) = F$ and $\mathbb{Q}^{n+1}(F) = \mathbf{Q}(\mathbb{Q}^n(F), \mathbb{Q}^n(F))$. For a probability measure $G$ on $\mathbb{R}$ the **centred** quadratic stochastic operator is

$$\mathbf{Q}_G(F_1,F_2) = \dot F_1 * \dot F_2 * G, \qquad \dot F(A) := F(2A),$$

where $2A = \{2x : x \in A\}$ and $(F_1 * F_2)(A) = \int_{\mathbb{R}} F_1(A - y)\,dF_2(y)$ is convolution. In other words, the offspring trait is $\tfrac12(X + X') + Y$ with independent parental traits $X \sim F_1$, $X' \sim F_2$ and perturbation $Y \sim G$. Write $\mathbb{Q}_G^n$ for the iterates of $\mathbf{Q}_G$.

The characteristic function of a probability measure $H$ on $\mathbb{R}$ is $\varphi_H(s) = \int_{\mathbb{R}} e^{isx}\,dH(x)$ for $s \in \mathbb{R}$. A characteristic function means the characteristic function of some probability measure on $\mathbb{R}$. $H$ is the weak limit of $\mathbb{Q}^n_G(F)$ when $\int f\,d\mathbb{Q}^n_G(F) \to \int f\,dH$ for every bounded continuous $f$. In the statement below, $F$ and $G$ range over probability measures on $\mathbb{R}$, and the identity in $s$ is required for all $s \in \mathbb{R}$.

**Theorem.** Let $H$ be a probability measure on $\mathbb{R}$. Then $H$ is the weak limit of $\mathbb{Q}^n_G(F)$ for some $F, G$ if and only if $\varphi_H(s) = (\varphi_H(s/2))^2\varphi(s)$ for some characteristic function $\varphi$.

## Depends on

None.

## Proof depends on

- [Fixed-point equation for centred QSO weak limits](fixed-point-equation-for-centred-qso-weak-limits.md)

## Sources

- Krzysztof Bartoszek, Joachim Domsta and Małgorzata Pułka, *Weak stability of centred quadratic stochastic operators*, Bull. Malays. Math. Sci. Soc. 42(4) (2019), 1813–1830. <https://doi.org/10.1007/s40840-017-0575-8> Theorem 4.5(ii). Locators use the numbering of the preprint, titled *Centred quadratic stochastic operators*, arXiv:1511.07506.
