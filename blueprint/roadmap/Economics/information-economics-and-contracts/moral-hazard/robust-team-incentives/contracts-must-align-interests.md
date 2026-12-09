# Robust team contracts must align the agents' interests

In [robust moral hazard in teams](robust-moral-hazard-in-teams.md), write $0$ for the zero contract.

**Theorem.**

1. If a contract $w$ fails to align the agents' interests, then $V(w) \le V(0)$. If moreover $w$ is budget balanced, then $S(w) \le S(w')$ for every budget-balanced contract $w'$ that aligns the agents' interests.
2. Suppose every action profile $a$ in the known technology satisfies *full support* ($F(a)$ has full support on $Y$, or $F(a)$ is the point mass at $y_0$) or *costly production* ($\mathbb{E}_{F(a)}[v(y)] > 0$ implies $c_i(a_i) > 0$ for some $i$). If $w$ fails to align the agents' interests, then $V(w) \le 0$ and $S(w) \le 0$.

So the search for robustly optimal team contracts can be restricted to contracts that align interests. The proof shows that for essentially any misaligned contract the agents may face a technology whose unique equilibrium puts probability arbitrarily close to one on the worst output, generalizing how a tournament can be undermined.

## Depends on

- [Robust moral hazard in teams](robust-moral-hazard-in-teams.md)

## Proof depends on

No page beyond the model linked under Depends on: the source derives both parts from its Lemmas 3.4 and 3.5 (the second proved through Lemmas 3.6 to 3.8), which, for a contract that does not align the agents' interests, construct technologies from the model's ingredients that bound the profit and surplus guarantees as stated.

## Sources

- T. Dai and J. Toikka, "Robust incentives for teams", *Econometrica* 90(4) (2022), 1583–1613, <https://doi.org/10.3982/ecta16280>: Theorems 3.1 and 3.2 with their proofs in Section 3.1. Read in the published version.
