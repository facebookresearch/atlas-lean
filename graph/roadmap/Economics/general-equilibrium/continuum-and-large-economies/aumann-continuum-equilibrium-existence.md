# Aumann's Equilibrium Existence Theorem for a Continuum of Traders

When traders form an atomless continuum, competitive equilibria exist even if no individual preference is convex: integration over an atomless measure space convexifies aggregate demand.

## Statement

Let $\mathcal{E}$ be an [atomless continuum exchange economy](atomless-continuum-exchange-economy.md) satisfying hypotheses (A0)–(A4) of that page: ordered, continuous, strictly monotone and jointly measurable preferences, and a strictly positive aggregate endowment $\int_T e \, d\mu \gg 0$. Then $\mathcal{E}$ has a competitive equilibrium $(p, x)$, and every such equilibrium price vector satisfies $p \gg 0$.

Individual preferences need not be convex, so individual demand correspondences may fail to be convex-valued.

## Depends on

- [Atomless Continuum Exchange Economy](atomless-continuum-exchange-economy.md)

## Proof depends on

- [Atomless Continuum Exchange Economy](atomless-continuum-exchange-economy.md)
- [Kakutani Fixed Point Theorem](../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md)
- [Existence of Walrasian Equilibrium](../existence-of-competitive-equilibrium/exists-is-walrasian-equilibrium-of-is-ma.md)

## Expansion

1. *Truncated economies.* For $k \in \mathbb{N}$ restrict consumption to the cube $\{z \in \Omega : z \le k \mathbf{1}\}$ and normalize prices to the simplex. Continuity and joint measurability give, for each price, a nonempty compact individual demand set and a measurable demand correspondence $t \mapsto D^k_t(p)$.
2. *Convex aggregate demand.* The integral $\int_T D^k_t(p) \, d\mu$ of the demand correspondence is convex by Lyapunov's convexity theorem (the integral of a correspondence over an atomless measure space is convex), nonempty by measurable selection, and compact and upper hemicontinuous in $p$ by a dominated-convergence argument.
3. *Fixed point.* Applying the Kakutani fixed point theorem to the aggregate excess-demand correspondence and a price-adjustment correspondence on the simplex, as in the finite existence proof, yields an equilibrium $(p^k, x^k)$ of the truncated economy.
4. *Limit.* Pass to the limit $k \to \infty$ along a subsequence of prices. Fatou's lemma in several dimensions produces an integrable limit allocation, strict monotonicity keeps the limit price strictly positive, and continuity shows that the limit allocation is preference-maximizing on almost every budget set of the original economy.

## Sources

- Robert J. Aumann, "Existence of Competitive Equilibria in Markets with a Continuum of Traders", *Econometrica* 34(1):1–17, 1966, [doi:10.2307/1909854](https://doi.org/10.2307/1909854).
