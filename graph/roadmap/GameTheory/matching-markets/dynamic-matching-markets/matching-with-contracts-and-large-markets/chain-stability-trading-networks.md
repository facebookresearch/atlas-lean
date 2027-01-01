# Chain stability equals stability in trading networks

In trading networks with bilateral contracts, if preferences are fully substitutable and obey the laws of aggregate supply and demand, an individually rational outcome is stable exactly when no chain of contracts blocks it.

**Setting.** Use the finite-contract trading network: finite agents $I$ and contracts $X$, each with buyer $b(x)$ and seller $s(x)\neq b(x)$, and choice functions $C_i$ from strict preferences over subsets of $X_i$. For $Y\subseteq X_i$ let $Y_{\to i}$ be the contracts where $i$ buys and $Y_{i\to}$ those where $i$ sells. The choice function $C_i$ is fully substitutable if for all $Y\subseteq Y'\subseteq X_i$: when $Y'_{i\to}=Y_{i\to}$, rejected purchases grow, $Y_{\to i}\setminus C_i(Y)\subseteq Y'_{\to i}\setminus C_i(Y')$, and chosen sales grow, $C_i(Y)_{i\to}\subseteq C_i(Y')_{i\to}$; and symmetrically when $Y'_{\to i}=Y_{\to i}$. It satisfies the laws of aggregate supply and demand if adding purchase offers weakly raises $|C_i(\cdot)_{\to i}|-|C_i(\cdot)_{i\to}|$ and adding sale offers weakly raises $|C_i(\cdot)_{i\to}|-|C_i(\cdot)_{\to i}|$.

**Definition (Chain stability).** A chain is a sequence of distinct contracts $x^1,\dots,x^M$, $M\ge1$, with $b(x^m)=s(x^{m+1})$ for $1\le m<M$. An outcome $A$ is chain stable if $C_i(A)=A_i$ for all $i$ and no chain $Z$ with $Z\cap A=\emptyset$ satisfies $Z_i\subseteq C_i(A\cup Z)$ for every agent $i$ named in $Z$.

**Theorem (Hatfield, Kominers, Nichifor, Ostrovsky and Westkamp 2021).** (i) If all agents' preferences are jointly fully substitutable and satisfy the laws of aggregate supply and demand, an outcome is stable if and only if it is chain stable; neither hypothesis can be dropped. (ii) In [trading networks with transferable utility](../../stable-matching-mechanisms-and-incentives/stability-and-competitive-equilibrium-in-trading-networks/trading-networks-with-transferable-utility.md) with fully substitutable valuations, an outcome is consistent with competitive equilibrium if and only if it is chain stable, where a blocking chain must be feasible and accepted in every maximizing choice, not only under some selection among ties.

## Expansion

- Stability implies chain stability, since a blocking chain is a blocking set.
- Conversely, full substitutability lets one shrink a blocking set to a minimal one, and the laws of aggregate supply and demand let it be traced as a chain.
- Counterexamples show each hypothesis is needed.
- In the transferable-utility case, combine the equivalence with the stability-equilibrium correspondence for trading networks.

## Depends on

- [Trading network with bilateral contracts](trading-network-with-contracts.md)
- [Trading networks with transferable utility](../../stable-matching-mechanisms-and-incentives/stability-and-competitive-equilibrium-in-trading-networks/trading-networks-with-transferable-utility.md)
- [Stability and competitive equilibrium in trading networks](../../stable-matching-mechanisms-and-incentives/stability-and-competitive-equilibrium-in-trading-networks/stability-and-competitive-equilibrium-in-trading-networks.md)

## Proof depends on

None.

## Sources

- [Hatfield, Kominers, Nichifor, Ostrovsky and Westkamp, Chain stability in trading networks, Theoretical Economics 16 (2021), 197-234](https://doi.org/10.3982/te3839)
