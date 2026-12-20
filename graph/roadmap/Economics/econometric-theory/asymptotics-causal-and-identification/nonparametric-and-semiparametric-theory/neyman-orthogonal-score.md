# Neyman-orthogonal score and cross-fitting

A Neyman-orthogonal score identifies a finite-dimensional target through a moment equation whose first-order sensitivity to the nuisance function vanishes; cross-fitting evaluates the score on folds disjoint from those used to estimate the nuisance.

**Setting.** Let $W$ have law $P$, let $\theta_0\in\Theta\subset\mathbb{R}^d$ be the target and $\eta_0\in T$ the nuisance, where $T$ is a convex subset of a normed vector space. Let $\psi(W;\theta,\eta)\in\mathbb{R}^d$ be measurable with

$$
E_P[\psi(W;\theta_0,\eta_0)]=0,
$$

and assume the Jacobian $J_0=\partial_\theta E_P[\psi(W;\theta,\eta_0)]\vert_{\theta=\theta_0}$ exists and is nonsingular.

**Definition (Neyman orthogonality).** The score $\psi$ is Neyman orthogonal at $(\theta_0,\eta_0)$ with respect to a nuisance realization set $\mathcal{T}\subset T$ if for every $\eta\in\mathcal{T}$ the map $r\mapsto E_P[\psi(W;\theta_0,\eta_0+r(\eta-\eta_0))]$ is differentiable on $[0,1)$ and

$$
\partial_r E_P[\psi(W;\theta_0,\eta_0+r(\eta-\eta_0))]\big\vert_{r=0}=0.
$$

**Definition (cross-fitting).** Fix $K\ge 2$ and partition $\{1,\dots,n\}$ into folds $I_1,\dots,I_K$ of equal size $n/K$. For each $k$, let $\hat\eta_k$ be computed only from $(W_i)_{i\notin I_k}$. The cross-fitted estimator $\tilde\theta$ solves

$$
\frac{1}{n}\sum_{k=1}^K\sum_{i\in I_k}\psi(W_i;\tilde\theta,\hat\eta_k)=0.
$$

**Example.** In $Y=D\theta_0+g_0(X)+U$, $D=m_0(X)+V$ with $E[U\mid X,D]=0$ and $E[V\mid X]=0$, the score $\psi=(Y-\ell(X)-\theta(D-m(X)))(D-m(X))$ with $\eta=(\ell,m)$ and $\ell_0(X)=E[Y\mid X]$ is Neyman orthogonal, and $J_0=-E[V^2]$ is nonzero when $E[V^2]>0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins (2018), [Double/debiased machine learning for treatment and structural parameters](https://doi.org/10.1111/ectj.12097), The Econometrics Journal 21, C1-C68.
