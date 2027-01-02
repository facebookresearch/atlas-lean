# Alvarez-Stokey dynamic programming with homogeneous returns

When returns are homogeneous and feasibility is a cone with bounded growth, the Bellman operator is a contraction on homogeneous functions normed on the unit sphere, so the value function of unbounded endogenous-growth problems is the unique homogeneous Bellman solution.

**Setting.** Let $X\subseteq\mathbb{R}^l_+$ be a closed convex cone, $X\ne\{0\}$, and $\Gamma:X\rightrightarrows X$ nonempty, compact-valued and continuous, with graph $\Omega$ a cone: $y\in\Gamma(x)$ implies $\lambda y\in\Gamma(\lambda x)$ for $\lambda>0$. Assume a growth bound: there is $\gamma\ge0$ with $\|y\|\le\gamma\|x\|$ for all $y\in\Gamma(x)$. Let $F:\Omega\to\mathbb{R}$ be continuous and homogeneous of degree $\theta\in(0,1]$, so $F(\lambda x,\lambda y)=\lambda^\theta F(x,y)$, with $|F(x,y)|\le B\|x\|^\theta$ for some $B<\infty$, and assume

$$
\beta\gamma^{\theta}<1,\qquad \beta\in(0,1).
$$

Let $\mathcal{H}$ be the space of continuous functions $v:X\to\mathbb{R}$ homogeneous of degree $\theta$, with norm $\|v\|=\sup_{\|x\|=1}|v(x)|$, and $(Tv)(x)=\max_{y\in\Gamma(x)}\{F(x,y)+\beta v(y)\}$.

**Theorem (Alvarez and Stokey 1998).** $T$ maps $\mathcal{H}$ into itself and is a contraction of modulus $\beta\gamma^\theta$. Its unique fixed point $v^*$ equals the supremum function of the sequence problem, plans attaining the maximum in the Bellman equation at every date are optimal, and $T^mv\to v^*$ in $\|\cdot\|$ for every $v\in\mathcal{H}$.

## Depends on

- [Reduced-form dynamic optimization model](reduced-form-dynamic-optimization-model.md)

## Proof depends on

- [Bellman fixed point and the principle of optimality](../../recursive-dynamic-programming/bellman-fixed-point-and-principle-of-optimality.md)
- [Blackwell sufficient conditions for a contraction](../../recursive-dynamic-programming/blackwell-sufficiency-conditions-for-contraction.md)

## Expansion

- Homogeneity of $F$ and the cone graph make $Tv$ homogeneous of degree $\theta$; the maximum theorem gives continuity.
- For $v,w\in\mathcal{H}$, $|Tv(x)-Tw(x)|\le\beta\sup_{y\in\Gamma(x)}\|y\|^\theta\|v-w\|\le\beta\gamma^\theta\|x\|^\theta\|v-w\|$, so $T$ is a contraction in the sphere norm.
- Feasible plans satisfy $\|x_t\|\le\gamma^t\|x_0\|$, so $\beta^tv(x_t)\to0$ for $v\in\mathcal{H}$; this transversality property identifies the fixed point with the sequence-problem supremum.

## Sources

- [Alvarez and Stokey, Dynamic programming with homogeneous functions, Journal of Economic Theory 82 (1998)](https://doi.org/10.1006/jeth.1998.2431)
