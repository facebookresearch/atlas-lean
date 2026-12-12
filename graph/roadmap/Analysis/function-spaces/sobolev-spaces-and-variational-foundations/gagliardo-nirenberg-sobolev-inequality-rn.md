# Gagliardo–Nirenberg–Sobolev inequality on Euclidean space

In the subcritical regime $1 \le p < n$, every function in $W^{1,p}(\mathbb{R}^n)$ belongs to $L^{p^*}(\mathbb{R}^n)$ for the Sobolev conjugate $p^* = np / (n - p)$, with its $L^{p^*}$ norm controlled solely by the $L^p$ norm of its gradient.

Let $n \ge 2$, let $1 \le p < n$, and define the Sobolev conjugate exponent

$$
p^* = \frac{np}{n - p}.
$$

There exists a constant $C = C(n, p) > 0$ such that for every $u \in W^{1,p}(\mathbb{R}^n)$ (and in particular for every $u \in C_c^1(\mathbb{R}^n)$),

$$
\|u\|_{L^{p^*}(\mathbb{R}^n)} \le C \, \|Du\|_{L^p(\mathbb{R}^n)}.
$$

For $p = 1$, the proof bounds $|u(x)|$ along each coordinate line by $\int_{-\infty}^\infty |\partial_i u|\,dx_i$ and applies the generalized Loomis–Whitney / Hölder inequality iteratively across all $n$ coordinates; for $1 < p < n$, the $p = 1$ bound is applied to $|u|^\gamma$ with $\gamma = p(n - 1)/(n - p)$ followed by Hölder's inequality and density of $C_c^\infty(\mathbb{R}^n)$ in $W^{1,p}(\mathbb{R}^n)$.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../sobolev-embedding-theorem/mem-sobolev-wk.md)

## Proof depends on

- [Local smooth approximation of Sobolev functions by mollification](friedrichs-mollifier-sobolev-approximation.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../sobolev-embedding-theorem/mem-sobolev-wk.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 5.6.1, Theorem 1 (Gagliardo–Nirenberg–Sobolev inequality), pp. 277–278.
- [H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer, 2011](https://doi.org/10.1007/978-0-387-70914-7), Section 9.3, Theorem 9.9, pp. 278–280.
