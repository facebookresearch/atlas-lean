# Vertical economy with markups

A *vertical economy* is a [production network with markups](production-network-with-markups.md) with one factor, labor, in fixed supply $L > 0$, and producers $1, \dots, N$ in a line:

- producer $N$ produces $y_N = A_N l_N$ from labor;
- each producer $k < N$ produces $y_k = A_k x_{k,k+1}$ from the output of producer $k + 1$;
- the household consumes only good $1$, so $Y = c_1$.

Every producer charges a markup $\mu_k > 0$ over marginal cost.

**Theorem.** At any equilibrium:

1. $Y = A_1 A_2 \cdots A_N L$, so $\partial \log Y/\partial \log A_k = 1$ and $\partial \log Y/\partial \log \mu_k = 0$ for every $k$;
2. the cost-based Domar weights are $\tilde\lambda_k = 1$ for every producer $k$;
3. the revenue-based Domar weights are $\lambda_k = \prod_{i=1}^{k-1} \mu_i^{-1}$.

**Proof.**

1. Market clearing forces $l_N = L$, $x_{k,k+1} = y_{k+1}$ and $c_1 = y_1$. Hence $y_N = A_N L$ and $y_k = A_k y_{k+1}$, so $Y = y_1 = A_1 \cdots A_N L$, whatever the prices and markups are.
2. Producer $k < N$ has the single input $k + 1$, and producer $N$ the single input labor. So $\tilde\Omega_{k,k+1} = 1$, $\tilde\Omega_{N,L} = 1$, and every other entry of $\tilde\Omega$ is $0$. With $b = e_1$,

    $$\tilde\lambda^{\top} = e_1^{\top}(I - \tilde\Omega)^{-1} = e_1^{\top}\sum_{n \ge 0} \tilde\Omega^n.$$

    Its $k$th entry is $(\tilde\Omega^{k-1})_{1k} = 1$, the unique path $1 \to 2 \to \cdots \to k$.

3. Markup pricing gives $p_k = \mu_k\, p_{k+1}/A_k$ for $k < N$, so $p_1 = p_k \prod_{i<k} (\mu_i/A_i)$. Also $y_k = y_1 / \prod_{i<k} A_i$. Hence

    $$\lambda_k = \frac{p_k y_k}{p_1 y_1} = \prod_{i<k}\frac{A_i}{\mu_i} \cdot \prod_{i<k} \frac{1}{A_i} = \prod_{i<k} \mu_i^{-1}. \qquad \blacksquare$$

So the equilibrium allocation is the only feasible one, there are no changes in allocative efficiency, and yet the revenue-based Domar weights differ from the first-order effects whenever the product of the upstream markups differs from one.

## Depends on

- [Production network with markups](production-network-with-markups.md)

## Proof depends on

None.

## Sources

- D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium", *The Quarterly Journal of Economics* 135(1):105–163, 2020, <https://doi.org/10.1093/qje/qjz030>: Section 2.4, the vertical economy and Figure 1a. Locators are to NBER Working Paper 24007, revised October 2020. Pages 16–17.
