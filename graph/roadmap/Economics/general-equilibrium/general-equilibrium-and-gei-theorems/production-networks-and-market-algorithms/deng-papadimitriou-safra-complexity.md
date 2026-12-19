# Deng-Papadimitriou-Safra complexity of price equilibria

For exchange markets with indivisible goods, deciding whether a competitive equilibrium exists is NP-hard, yet with linear utilities and a bounded number of goods an equilibrium can be approximated arbitrarily well in polynomial time.

**Setting.** An exchange market has $N$ traders and $M$ goods; endowments $w_i\in\mathbb{Z}^M_+$ and consumption bundles are integer vectors (indivisible goods). An equilibrium is $p\in\mathbb{R}^M_+\setminus\{0\}$ and integer bundles $x_i$ maximizing $u_i$ on $\{x\in\mathbb{Z}^M_+:p\cdot x\le p\cdot w_i\}$ with $\sum_ix_i=\sum_iw_i$. For $\varepsilon>0$, an $\varepsilon$-approximate equilibrium relaxes optimality and clearing by the factor $1+\varepsilon$ in the sense of the source. Input size is the bit length of the rational data.

**Theorem (Deng, Papadimitriou and Safra 2003).** (i) Deciding whether an exchange market with indivisible goods has an equilibrium is NP-hard. (ii) When utilities are linear and $M$ is bounded by a constant, for every fixed $\varepsilon>0$ an $\varepsilon$-approximate equilibrium can be computed in time polynomial in the input size. (iii) There is a communication complexity lower bound for computing equilibria in a model appropriate to markets; consequently, even with divisible goods and unique optimal allocations, the informational economy idealized for markets is unattainable in general.

## Expansion

- Reduce a known NP-complete partition-type problem to equilibrium existence by building a market whose equilibria encode solutions.
- With boundedly many goods, partition price space into polynomially many cells on which each trader's integer demand is constant up to $\varepsilon$.
- Search the cells and solve a feasibility problem in each to locate an approximate equilibrium.
- Prove the communication lower bound by a fooling-set argument on traders' private utility data.

## Depends on

None.

## Proof depends on

None.

## Sources

- Deng, X., Papadimitriou, C. H. and Safra, S. (2003). [On the complexity of price equilibria, *Journal of Computer and System Sciences* 67, 311-324](https://doi.org/10.1016/s0022-0000(03)00011-4).
