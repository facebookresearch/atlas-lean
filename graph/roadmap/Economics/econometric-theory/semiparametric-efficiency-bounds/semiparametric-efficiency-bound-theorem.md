# Semiparametric convolution and efficiency bound theorem

When the tangent set is a convex cone, every regular estimator of a pathwise-differentiable functional $\psi(P)$ has an asymptotic law equal to the convolution of $\mathcal{N}(0, V^*)$ with a noise distribution, establishing $V^* = \mathbb{E}_{P_0}[\tilde{\psi}\tilde{\psi}^\top]$ as the sharp semiparametric variance lower bound.

Let $\mathcal{P}$ be a semiparametric model at $P_0$ whose [tangent set](parametric-submodels-and-semiparametric-tangent-space.md) $\dot{\mathcal{P}}_{P_0}$ is a convex cone with closed linear span $\mathcal{T}$, and let $\psi : \mathcal{P} \to \mathbb{R}^k$ be componentwise pathwise differentiable with [efficient influence function](efficient-influence-function-projection.md) $\tilde{\psi} \in \mathcal{T}^k$ and efficiency covariance $V^* = \mathbb{E}_{P_0}[\tilde{\psi}\tilde{\psi}^\top]$. An estimator sequence $\hat{\psi}_n$ is **regular** at $P_0$ if along every regular submodel $P_{1/\sqrt{n}}$ with score $s \in \dot{\mathcal{P}}_{P_0}$, $\sqrt{n}(\hat{\psi}_n - \psi(P_{1/\sqrt{n}}))$ converges in distribution under $P_{1/\sqrt{n}}^{\otimes n}$ to the same limit law $L$ independent of $s$.

**Theorem (van der Vaart 1998, Theorem 25.20; Newey 1990).** For every regular estimator sequence $\hat{\psi}_n$ of $\psi$ at $P_0$, there exists a probability distribution $M$ on $\mathbb{R}^k$ such that the limiting law $L$ decomposes as the convolution

$$
L = \mathcal{N}\bigl(0, V^*\bigr) * M.
$$

Consequently, for any regular asymptotically normal estimator with asymptotic covariance $V$, $V \succeq V^*$ in the Loewner positive-semidefinite order.

## Depends on

- [Parametric submodels, tangent space, and pathwise differentiability](parametric-submodels-and-semiparametric-tangent-space.md)
- [Efficient influence function as the orthogonal projection onto the tangent space](efficient-influence-function-projection.md)

## Proof depends on

- [Efficient influence function as the orthogonal projection onto the tangent space](efficient-influence-function-projection.md)
- [Hájek's convolution theorem](../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/hajek-convolution.md)

## Expansion

Decomposing the semiparametric convolution theorem into self-contained steps requires:

- **Finite-dimensional submodel LAN reduction:** embedding any finitely generated subcone $\mathcal{T}_0 \subseteq \dot{\mathcal{P}}_{P_0}$ (using the convex-cone property) into regular parametric submodels satisfying local asymptotic normality (LAN) and applying Hájek's finite-dimensional convolution theorem to bound $L$ by the Gaussian law with covariance $\operatorname{Var}(\tilde{\psi}_0)$, where $\tilde{\psi}_0$ is the projection of $\tilde{\psi}$ onto $\operatorname{span}(\mathcal{T}_0)$.
- **Supremum over submodels:** taking an increasing sequence of finite-dimensional subspaces $\mathcal{T}_m \subseteq \mathcal{T}$ whose projections $\Pi(\tilde{\psi} \mid \mathcal{T}_m)$ converge in $L^2(P_0)$ to $\tilde{\psi}$, recovering the full covariance bound $V^*$ in the limit.

## Sources

- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, [doi:10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256), Chapter 25, Theorem 25.20 (pp. 365–367).
- Whitney K. Newey, "Semiparametric efficiency bounds", *Journal of Applied Econometrics* 5(2):99–135, 1990, [doi:10.1002/jae.3950050202](https://doi.org/10.1002/jae.3950050202), Section 2 (pp. 101–105).
