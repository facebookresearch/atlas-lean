# Aumann value equivalence for markets

Aumann proved that in smooth markets with a continuum of traders the Shapley value allocations, defined through weighted transferable-utility games, coincide exactly with the competitive allocations.

**Setting.** An atomless exchange economy has a complete atomless probability space of traders $(T,\mathcal{T},\mu)$, $\ell$ commodities, an integrable endowment $\omega:T\to\mathbb{R}^{\ell}_{+}$ with $\int_T\omega\,d\mu\gg 0$, and for each $t$ a complete, transitive, continuous preference $\succsim_t$ on $\mathbb{R}^{\ell}_{+}$ that is strongly monotone ($y\ge x$, $y\neq x$ imply $y\succ_t x$) and measurable in $t$. An allocation is an integrable $x:T\to\mathbb{R}^{\ell}_{+}$ with $\int_T x\,d\mu=\int_T\omega\,d\mu$. A coalition $S\in\mathcal{T}$ with $\mu(S)>0$ blocks $x$ if some integrable $y$ on $S$ has $\int_S y\,d\mu=\int_S\omega\,d\mu$ and $y(t)\succ_t x(t)$ for almost every $t\in S$. An allocation is competitive if for some $p\in\mathbb{R}^{\ell}_{+}\setminus\{0\}$ and almost every $t$, $x(t)$ is $\succsim_t$-maximal in $\{z\in\mathbb{R}^{\ell}_{+}:p\cdot z\le p\cdot\omega(t)\}$.

Assume moreover that each $\succsim_t$ is represented by a concave utility $u_t$ that is continuously differentiable on $\mathbb{R}^{\ell}_{+}$, strictly increasing, measurable in $(t,x)$, with gradients bounded on bounded sets uniformly in $t$, and that $\omega$ is essentially bounded.

**Definition (Value allocation).** For a measurable weight function $\lambda:T\to(0,\infty)$ for which the following expression is well defined and finite on every coalition, the weighted transferable-utility game is

$$
v_\lambda(S)=\sup\Big\{\int_S\lambda(t)\,u_t(y(t))\,d\mu:\int_S y\,d\mu=\int_S\omega\,d\mu\Big\}.
$$

An allocation $x$ is a value allocation if for some such $\lambda$ the game $v_\lambda$ has an asymptotic Shapley value $\varphi v_\lambda$ and $\varphi v_\lambda(S)=\int_S\lambda(t)\,u_t(x(t))\,d\mu$ for every $S\in\mathcal{T}$.

**Theorem (Aumann 1975).** The set of value allocations equals the set of competitive allocations.

## Depends on

[Transferable-utility market game](transferable-utility-market-game.md)

## Proof depends on

None.

## Expansion

- Compute the asymptotic value of $v_\lambda$ through random-order arrivals: a trader's marginal contribution to a large random coalition equals $\lambda(t)u_t$ at the efficient allocation plus the value of its net trade at the coalition's shadow price.
- Smoothness makes the shadow price of a random coalition converge to the efficient-allocation price of $T$.
- Equate the value with $\lambda u_t(x)$ to obtain budget balance at that price, which characterizes competitive allocations with $\lambda(t)$ the inverse marginal utility of income.

## Sources

- [Aumann (1975), Values of Markets with a Continuum of Traders, Econometrica 43, 611-646](https://doi.org/10.2307/1913073)
