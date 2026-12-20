# Mas-Colell bargaining set equivalence

Mas-Colell defined a bargaining set for exchange economies, in which an objection can be answered by a counter-objection, and proved that in atomless economies this larger solution still coincides with the set of Walrasian allocations.

**Setting.** An atomless exchange economy has a complete atomless probability space of traders $(T,\mathcal{T},\mu)$, $\ell$ commodities, an integrable endowment $\omega:T\to\mathbb{R}^{\ell}_{+}$ with $\int_T\omega\,d\mu\gg 0$, and for each $t$ a complete, transitive, continuous preference $\succsim_t$ on $\mathbb{R}^{\ell}_{+}$ that is strongly monotone ($y\ge x$, $y\neq x$ imply $y\succ_t x$) and measurable in $t$. An allocation is an integrable $x:T\to\mathbb{R}^{\ell}_{+}$ with $\int_T x\,d\mu=\int_T\omega\,d\mu$. A coalition $S\in\mathcal{T}$ with $\mu(S)>0$ blocks $x$ if some integrable $y$ on $S$ has $\int_S y\,d\mu=\int_S\omega\,d\mu$ and $y(t)\succ_t x(t)$ for almost every $t\in S$. An allocation is competitive if for some $p\in\mathbb{R}^{\ell}_{+}\setminus\{0\}$ and almost every $t$, $x(t)$ is $\succsim_t$-maximal in $\{z\in\mathbb{R}^{\ell}_{+}:p\cdot z\le p\cdot\omega(t)\}$.

**Definition (Objections).** An objection to an allocation $x$ is a pair $(S,y)$ with $\mu(S)>0$, $y$ integrable on $S$, $\int_S y\,d\mu=\int_S\omega\,d\mu$, $y(t)\succsim_t x(t)$ for almost every $t\in S$, and $\mu(\{t\in S:y(t)\succ_t x(t)\})>0$. A counter-objection to $(S,y)$ is a pair $(R,z)$ with $\mu(R)>0$, $\int_R z\,d\mu=\int_R\omega\,d\mu$, and

$$
z(t)\succ_t y(t)\ \text{for a.e.}\ t\in R\cap S,\qquad z(t)\succ_t x(t)\ \text{for a.e.}\ t\in R\setminus S .
$$

An objection is justified if it has no counter-objection. The bargaining set is the set of allocations with no justified objection.

**Theorem (Mas-Colell 1989).** In an atomless exchange economy as above, the bargaining set equals the set of competitive allocations.

Since every core allocation is in the bargaining set, this strengthens Aumann's core equivalence theorem.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Competitive allocations admit no justified objection: any objection $(S,y)$ can be countered by the coalition of agents who can afford improvements at the equilibrium prices.
- Conversely, if $x$ is not competitive, build an objection supported by a price at which members of $S$ value their objection bundles, using Lyapunov's theorem to fix measures.
- Show that any counter-objection would contradict the price support of the objection, so the objection is justified.

## Sources

- [Mas-Colell (1989), An equivalence theorem for a bargaining set, Journal of Mathematical Economics 18, 129-139](https://doi.org/10.1016/0304-4068(89)90017-7)
