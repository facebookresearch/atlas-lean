# Dechert-Nishimura monotonicity of nonconcave optimal paths

In aggregative optimal growth with a nonconcave production function, optimal savings still rise with capital, so every optimal capital path is monotone and converges, although the policy may jump at a threshold stock.

**Setting.** The planner maximizes $\sum_{t\ge0}\beta^tu(c_t)$ subject to $c_t+k_{t+1}=f(k_t)$, $c_t\ge0$, $k_{t+1}\ge0$, with $k_0>0$ and $\beta\in(0,1)$. Assume $u:\mathbb{R}_+\to\mathbb{R}$ is continuous, strictly increasing, strictly concave and continuously differentiable on $(0,\infty)$; $f:\mathbb{R}_+\to\mathbb{R}_+$ is continuous, strictly increasing, continuously differentiable on $(0,\infty)$, with $f(0)=0$, and there is $\bar k>0$ such that $f(k)<k$ for $k>\bar k$. The function $f$ need not be concave. Let $G(k)$ be the set of optimal next-period capital stocks from $k$.

**Theorem (Dechert and Nishimura 1983).** The correspondence $G$ is nonempty-valued and increasing in the sense that

$$
k<k',\ y\in G(k),\ y'\in G(k')\ \Longrightarrow\ y\le y'.
$$

Hence $G(k)$ is single-valued outside an at most countable set, every optimal capital path is monotone, and it converges either to $0$ or to a stock $k^\infty>0$ with $\beta f'(k^\infty)=1$.

## Depends on

None.

## Proof depends on

- [Bellman fixed point and the principle of optimality](../../recursive-dynamic-programming/bellman-fixed-point-and-principle-of-optimality.md)

## Expansion

- Prove existence of optimal programs and the Bellman equation $V(k)=\max_{0\le y\le f(k)}\{u(f(k)-y)+\beta V(y)\}$ on $[0,\max(k_0,\bar k)]$.
- Show $u(f(k)-y)$ has strictly increasing differences in $(k,y)$ because $u$ is strictly concave and $f$ strictly increasing, and deduce the monotone comparison of optimal choices.
- A monotone correspondence has at most countably many jump points; monotone choices force monotone paths, which are bounded and converge.
- At a positive limit, interior Euler equations pass to the limit and give $\beta f'(k^\infty)=1$.

## Sources

- [Dechert and Nishimura, A complete characterization of optimal growth paths in an aggregated model with a non-concave production function, Journal of Economic Theory 31 (1983)](https://doi.org/10.1016/0022-0531(83)90081-9)
