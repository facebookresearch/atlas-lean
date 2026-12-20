# Mixed market with atoms

A mixed market models an exchange economy whose traders form a measure space with an atomless ocean of small traders together with countably many atoms, large traders whose individual weight affects prices.

**Setting.** Let $(T,\mathcal{T},\mu)$ be a finite measure space of traders with $\mu(T)=1$ and $\ell$ commodities. Write $T=T_0\cup T_1$ with $T_0$ atomless and $T_1$ a countable union of atoms $A_1,A_2,\dots$ of positive measure. Endowment is an integrable $\omega:T\to\mathbb{R}^{\ell}_{+}$ with $\int_T\omega\,d\mu\gg 0$; each trader $t$ has a strict preference $\succ_t$ on $\mathbb{R}^{\ell}_{+}$, measurable in $t$. Every measurable Euclidean-valued function is almost everywhere constant on each atom. In particular, the almost-everywhere value $\omega(A)$ is a per-unit density, so atom $A$ holds the total $\mu(A)\,\omega(A)$.

**Definition (Allocations and core).** An allocation is an integrable $x:T\to\mathbb{R}^{\ell}_{+}$ with

$$
\int_T x\,d\mu=\int_T\omega\,d\mu .
$$

A coalition $S\in\mathcal{T}$ with $\mu(S)>0$ blocks $x$ if there is an integrable $y$ on $S$ with $\int_S y\,d\mu=\int_S\omega\,d\mu$ and $y(t)\succ_t x(t)$ for $\mu$-almost every $t\in S$. The core is the set of allocations blocked by no coalition.

**Definition (Competitive allocation).** An allocation $x$ is competitive if there is $p\in\mathbb{R}^{\ell}_{+}\setminus\{0\}$ such that for $\mu$-almost every $t$, $p\cdot x(t)\le p\cdot\omega(t)$ and $z\succ_t x(t)$ implies $p\cdot z>p\cdot\omega(t)$.

Two atoms $A,A'$ are of the same type if $\succ_A=\succ_{A'}$ and $\omega(A)=\omega(A')$. When $T_1=\varnothing$ the market is atomless. When $T_0$ is null it is a weighted economy with at most countably many traders, finite if it has only finitely many atoms.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Shitovitz (1973), Oligopoly in Markets with a Continuum of Traders, Econometrica 41, 467-501](https://doi.org/10.2307/1913371)
- [Gabszewicz and Mertens (1971), An Equivalence Theorem for the Core of an Economy Whose Atoms Are Not Too Big, Econometrica 39, 713-721](https://doi.org/10.2307/1909574)
