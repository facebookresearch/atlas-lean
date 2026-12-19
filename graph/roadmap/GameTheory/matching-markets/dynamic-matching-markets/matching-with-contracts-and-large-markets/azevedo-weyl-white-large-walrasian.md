# Walrasian equilibrium in large economies

With a continuum of quasilinear agents and finitely many kinds of indivisible goods, Walrasian equilibrium exists for arbitrary valuations, complements included.

**Setting.** Let $G$ be a finite set of goods and $2^G$ the bundles. A type is a valuation $v:2^G\to\mathbb{R}$ with $v(\emptyset)=0$; types are distributed by a Borel probability measure $\eta$ with bounded support, describing a unit mass of agents. Supply is $s\in\mathbb{R}^G_{\ge0}$, the mass of each good. At prices $p\in\mathbb{R}^G_{\ge0}$ type $v$ demands $D_v(p)=\arg\max_{x\in2^G}\big(v(x)-\sum_{g\in x}p_g\big)$. An allocation assigns to each type a probability distribution $a(v)$ over bundles, measurably in $v$.

**Theorem (Azevedo, Weyl and White 2013).** There exist prices $p\in\mathbb{R}^G_{\ge0}$ and an allocation $a$ such that $a(v)$ is supported on $D_v(p)$ for $\eta$-almost every $v$, and for every good $g$ the mass $\int a(v)(\{x:g\in x\})\,d\eta(v)$ is at most $s_g$, with equality when $p_g>0$. If $\eta$ is absolutely continuous, demand is single valued almost everywhere and the allocation can be taken deterministic.

## Expansion

- Aggregate demand, allowing lotteries for indifferent types, is a nonempty convex-valued upper hemicontinuous correspondence of prices.
- Bounded support of $\eta$ bounds relevant prices to a compact box.
- Apply a Kakutani-type excess-demand argument to obtain market-clearing prices.
- Under absolute continuity, ties occur on a null set of types.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Azevedo, Weyl and White, Walrasian equilibrium in large, quasilinear markets, Theoretical Economics 8 (2013), 281-290](https://doi.org/10.3982/te1060)
