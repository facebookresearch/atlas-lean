# Efficient influence function as the orthogonal projection onto the tangent space

For any pathwise-differentiable functional $\psi$ on a semiparametric model with closed tangent space $\mathcal{T}$, the orthogonal projection $\tilde{\psi} = \Pi(\phi \mid \mathcal{T})$ of any influence function $\phi$ onto $\mathcal{T}$ is unique and achieves the minimum variance among all influence functions.

Let $\mathcal{P}$ be a semiparametric model at $P_0$ with closed linear [tangent space](parametric-submodels-and-semiparametric-tangent-space.md) $\mathcal{T} \subseteq L^2_0(P_0)$, and let $\psi : \mathcal{P} \to \mathbb{R}$ be pathwise differentiable at $P_0$.

**Theorem (Newey 1990; van der Vaart 1998, Lemma 25.19).**

1. **Existence and uniqueness:** There exists a unique influence function $\tilde{\psi} \in \mathcal{T}$ (the **efficient influence function** or canonical gradient), obtained as the $L^2(P_0)$-orthogonal projection $\tilde{\psi} = \Pi(\phi \mid \mathcal{T})$ of any influence function $\phi \in L^2_0(P_0)$ onto $\mathcal{T}$.
2. **Minimum-variance property:** For every influence function $\phi \in L^2_0(P_0)$ of $\psi$ at $P_0$, $\phi - \tilde{\psi} \perp \mathcal{T}$ and

    $$
    \operatorname{Var}_{P_0}(\phi) = \operatorname{Var}_{P_0}(\tilde{\psi}) + \operatorname{Var}_{P_0}(\phi - \tilde{\psi}) \ge \operatorname{Var}_{P_0}(\tilde{\psi}),
    $$

    with equality if and only if $\phi = \tilde{\psi}$ $P_0$-almost surely.

**Proof sketch.** By Hilbert-space projection onto the closed subspace $\mathcal{T} \subseteq L^2_0(P_0)$, any gradient $\phi$ splits uniquely as $\phi = \tilde{\psi} + r$ with $\tilde{\psi} \in \mathcal{T}$ and $r \perp \mathcal{T}$. For every $s \in \mathcal{T}$, $\mathbb{E}[\tilde{\psi} s] = \mathbb{E}[\phi s]$, so $\tilde{\psi}$ is also an influence function. If $\tilde{\psi}_1, \tilde{\psi}_2 \in \mathcal{T}$ are both influence functions, their difference lies in $\mathcal{T} \cap \mathcal{T}^\perp = \{0\}$, proving uniqueness; the Pythagorean identity adds the nonnegative variance of $r$ to $\operatorname{Var}(\tilde{\psi})$, proving $\operatorname{Var}(\phi) \ge \operatorname{Var}(\tilde{\psi})$.

## Depends on

- [Parametric submodels, tangent space, and pathwise differentiability](parametric-submodels-and-semiparametric-tangent-space.md)

## Proof depends on

- [Parametric submodels, tangent space, and pathwise differentiability](parametric-submodels-and-semiparametric-tangent-space.md)

## Sources

- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, [doi:10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256), Chapter 25, Lemma 25.19 (p. 363).
- Whitney K. Newey, "Semiparametric efficiency bounds", *Journal of Applied Econometrics* 5(2):99–135, 1990, [doi:10.1002/jae.3950050202](https://doi.org/10.1002/jae.3950050202), Section 2 (Theorem 2.1, pp. 103–105).
