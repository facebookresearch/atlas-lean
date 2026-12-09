# Antithetic control of unimolecular networks

**Antithetic control of unimolecular networks** (Briat–Gupta–Khammash 2016, Theorem 2, for the
ergodicity of the closed loop and $\mathbb{E}[X_\ell(t)] \to \mu/\theta$; the limits of
$\mathbb{E}[X(t)]$ and $\mathbb{E}[Z_1(t)]$ are derived here and correct the source's display).
Consider an open-loop network with propensities $\lambda_j$, nonnegative and positive only where the
jump stays in $\mathbb{N}^{d+1}$, and a state space $\mathcal{S} \subseteq \mathbb{N}^{d+1}$ that is
nonempty, closed under open-loop steps and under the actuation (adding one molecule of $X_1$, the
first coordinate), so that $\mathcal{S} \times \mathbb{N} \times \mathbb{N}$ is closed under every
closed-loop transition, and irreducible (every state of $\mathcal{S}$ reaches every other by
open-loop steps). Suppose the network is unimolecular on $\mathcal{S}$:
$\lambda_j(x) = \sum_i W_{ji} x_i + (w_0)_j$ for $x \in \mathcal{S}$, with $(w_0)_j \ge 0$. Let
$S$ be the stoichiometry matrix and $A = SW$. Assume $A$ is Hurwitz stable, that, for an output
species $X_\ell$, the output controllability condition $(A^{-1})_{\ell 1} \ne 0$ holds, and that
the set-point $\mu/\theta$ (with $\mu, \theta > 0$) is accessible: some $c > 0$ and some vector $v$
with positive entries have $(v^{\mathsf{T}}(A + cI))_j < 0$ for every $j$ and
$v^{\mathsf{T}} S w_0 / (c\, v_\ell) < \mu/\theta$.
Then for all $\eta, k > 0$ the closed loop is ergodic on $\mathcal{S} \times \mathbb{N} \times
\mathbb{N}$, and every jump–hold realization of it started in
$\mathcal{S} \times \mathbb{N} \times \mathbb{N}$ satisfies $\mathbb{E}[X_\ell(t)] \to \mu/\theta$,
$\mathbb{E}[X(t)] \to -A^{-1}(S w_0 + k z e_1)$ coordinatewise and $\mathbb{E}[Z_1(t)] \to z$, where
$z = -(\mu/\theta + (A^{-1} S w_0)_\ell)/(k\,(A^{-1})_{\ell 1})$: together with $m = -A^{-1}(S w_0 +
k z e_1)$, this solves the stationary first-moment equations $0 = A m + S w_0 + k z e_1$,
$m_\ell = \mu/\theta$. These two limits are derived here from the source's Eq. (6) with the
actuation reaction $\emptyset \to X_1$ at rate $k Z_1$ of controller (1); they correct Theorem 2's
printed display
"$\lim_{t\to\infty}\mathbb{E}[X(t)]=\dfrac{\mu(SW)^{-1}e_{1}}{\theta[(SW)^{-1}]_{\ell
1}}\quad\textnormal{and}\quad
\lim_{t\to\infty}\mathbb{E}[Z_{1}(t)]=\dfrac{-\mu}{\theta[(SW)^{-1}]_{\ell 1}}.$"
(display set inline), which omits $S w_0$ and $k$ and agrees with them when $S w_0 = 0$ and
$k = 1$.

## Sources

- C. Briat, A. Gupta, M. Khammash, Cell Systems 2 (2016) 15–26, Theorem 2, read as arXiv:1410.6064v7, Theorem 2 and Eqs (1), (6)–(8).
