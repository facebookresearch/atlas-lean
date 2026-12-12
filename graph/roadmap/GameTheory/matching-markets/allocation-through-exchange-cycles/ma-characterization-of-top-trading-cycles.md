# Ma: characterization of the top trading cycles mechanism

In Shapley–Scarf housing markets with strict preferences, the deterministic mechanism selecting the unique strict-core allocation, which is the top trading cycles allocation, is the only mechanism that is individually rational, Pareto efficient and strategy-proof.

**Theorem (Ma, 1994).** Let $N=\{1,\dots,n\}$ with $n\ge1$, where agent $i$ owns house $h_i$, and let each agent have a strict linear order $P_i$ over the houses $h_1,\dots,h_n$, with weak version $R_i$. An allocation is a bijection $\mu$ from agents to houses. A nonempty coalition $S$ weakly blocks $\mu$ if some allocation $\nu$ maps $S$ onto $\{h_i:i\in S\}$ with $\nu(i)\mathrel{R_i}\mu(i)$ for all $i\in S$ and $\nu(i)\mathrel{P_i}\mu(i)$ for some $i\in S$; it strongly blocks $\mu$ if $\nu(i)\mathrel{P_i}\mu(i)$ for all $i\in S$. The strict core is the set of allocations no coalition weakly blocks, and the weak core is the set no coalition strongly blocks. The strict core is contained in the weak core, the containment can be strict, and for strict preferences the strict core consists of exactly one allocation, the outcome of the top trading cycles algorithm. A mechanism is a function $\varphi$ assigning to every profile of strict preferences an allocation (deterministic and single-valued). It is individually rational if $\varphi(P)(i)\mathrel{R_i}h_i$ for all $i$ and $P$; Pareto efficient if no allocation is weakly preferred by all agents and strictly by some agent to $\varphi(P)$; and strategy-proof if $\varphi(P)(i)\mathrel{R_i}\varphi(P_i',P_{-i})(i)$ for all $i$, $P$ and $P_i'$. Then a mechanism is individually rational, Pareto efficient and strategy-proof if and only if it selects the strict-core allocation at every profile.

## Expansion

The strict-core mechanism is individually rational and Pareto efficient by the core property, and strategy-proof by the incentive properties of top trading cycles. For uniqueness, let $\varphi$ satisfy the three axioms and fix a profile $P$. Consider the first cycle of the top trading cycles algorithm at $P$, on which each agent's top house belongs to the next agent. If every agent of the cycle reports the truncated order ranking his top house first and his own house second, individual rationality gives each of them either his top house or his own house; if one of them keeps his own house, then the agent pointing to it does not get his top house and also keeps his own, so all of them do, and the cycle trade would be a Pareto improvement. Restoring the true orders one agent at a time, strategy-proofness keeps each restored agent at his top house, and the same chain argument keeps the others there. Repeating the argument cycle by cycle, with houses already traded removed, shows that $\varphi(P)$ is the top trading cycles allocation.

Key unstated prerequisites needed before this node is ready for formalization:

- the top trading cycles algorithm and the uniqueness of the strict-core allocation for strict preferences
- strategy-proofness of the strict-core mechanism
- the distinction between weak blocking (strict core) and strong blocking (weak core)

## Depends on

- [Shapley-Scarf housing markets](../housing-markets/shapley-scarf-housing-markets.md)
- [Top trading cycles for housing markets](../housing-markets/top-trading-cycles-for-housing-markets.md)
- [Strict Core subset weak Core](../housing-markets/strict-core-subset-weak-core.md)
- [Three Agent Market strict Core ssubset weak Core](../housing-markets/three-agent-market-strict-core-ssubset-w.md)

## Proof depends on

- [Shapley-Scarf housing markets](../housing-markets/shapley-scarf-housing-markets.md)
- [Top trading cycles for housing markets](../housing-markets/top-trading-cycles-for-housing-markets.md)
- [Top trading cycles is group strategy-proof and non-bossy](../../../GraphTheory/matchings-and-flows/top-trading-cycles-mechanism-properties/ttc-group-strategy-proof.md)
- [Strict Core subset weak Core](../housing-markets/strict-core-subset-weak-core.md)
- [Three Agent Market strict Core ssubset weak Core](../housing-markets/three-agent-market-strict-core-ssubset-w.md)

## Sources

- Jinpeng Ma, "Strategy-proofness and the strict core in a market with indivisibilities", International Journal of Game Theory 23(1), 1994, pp. 75–83, [https://doi.org/10.1007/BF01242849](https://doi.org/10.1007/BF01242849) (main theorem).
