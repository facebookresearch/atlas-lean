# Bewley Edgeworth conjecture in infinite dimensions

Bewley extended Edgeworth's conjecture to infinitely many commodities: in atomless economies whose commodity space is the bounded sequences, core allocations are competitive with prices given by summable sequences.

**Setting.** Commodities are indexed by $\mathbb{N}$, the commodity space is $\ell^{\infty}$ paired with $\ell^{1}$, and consumption sets are $\ell^{\infty}_{+}$. Traders form a complete atomless probability space $(T,\mathcal{T},\mu)$. Each $\succsim_t$ is complete, transitive, convex, strongly monotone and continuous for the Mackey topology $\tau(\ell^{\infty},\ell^{1})$, measurable in $t$. Endowments $\omega(t)\in\ell^{\infty}_{+}$ are weak-star measurable and uniformly bounded, and there is $c>0$ with $\omega(t)\ge c\mathbf{1}$ for almost every $t$, where $\mathbf{1}$ is the constant sequence. Allocations, blocking and the core are as in the finite-dimensional atomless case, with Gelfand integrals.

**Theorem (Bewley 1973).** Every core allocation $x$ is competitive with an $\ell^{1}$ price: there is $p\in\ell^{1}_{+}\setminus\{0\}$ such that for almost every $t$

$$
p\cdot x(t)=p\cdot\omega(t)\quad\text{and}\quad z\succ_t x(t)\ \Longrightarrow\ p\cdot z>p\cdot\omega(t).
$$

Conversely every such competitive allocation is in the core, so the core equals the set of competitive allocations. Bewley also proved a core convergence theorem for sequences of finite economies.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Project the economy onto finitely many commodities and apply finite-dimensional core equivalence to obtain prices for each truncation.
- Use Mackey continuity (impatience) and the uniform lower bound on endowments to show the truncated prices have uniformly bounded $\ell^{1}$ norm and tails that vanish uniformly.
- Pass to a limit price in $\ell^{1}$ and verify the supporting conditions almost everywhere using Mackey continuity.

## Sources

- [Bewley (1973), Edgeworth's Conjecture, Econometrica 41, 425-454](https://doi.org/10.2307/1913369)
