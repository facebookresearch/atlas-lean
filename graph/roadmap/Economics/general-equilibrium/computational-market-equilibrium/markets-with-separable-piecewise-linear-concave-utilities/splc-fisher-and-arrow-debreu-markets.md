# Fisher and Arrow–Debreu markets with separable piecewise-linear concave utilities

A market has a finite set $G$ of $g$ divisible goods, each in total supply $1$, and a finite set $B$ of $n$ agents. Agent $i$ has, for each good $j$, a utility function $f_{ij} : \mathbb{R}_+ \to \mathbb{R}_+$ that is nonnegative, nondecreasing, concave and piecewise linear, given by finitely many *segments*, each a bounded interval $[a,b]\subseteq\mathbb R_+$ of amounts on which $f_{ij}$ has a rational slope, with rational length $b-a$. Her utility for a bundle $x = (x_1, \dots, x_g) \in \mathbb{R}^g_+$ is additively separable: $u_i(x) = \sum_{j} f_{ij}(x_j)$.

- In a *Fisher market* agent $i$ has a budget $e(i) \in \mathbb{Q}_+$, and at prices $p \in \mathbb{R}^g_+$ she can afford the bundles $x$ with $p \cdot x \le e(i)$.
- In an *Arrow–Debreu market* agent $i$ has an endowment $w(i) = (w_{i1}, \dots, w_{ig}) \ge 0$ of goods, with rational entries and $\sum_i w_{ij} = 1$ for each good, and at prices $p$ she can afford the bundles $x$ with $p \cdot x \le p \cdot w(i)$.

Prices $p \ge 0$ are *equilibrium prices* if each agent can be given a bundle that maximizes her utility over her affordable bundles at $p$ so that, for every good, the total amount given equals its supply $1$. The size of a market is the number of bits needed to write all its rational data.

The Arrow–Debreu market here is an [Arrow–Debreu exchange market](../../../../GameTheory/cooperative-games/exchange-economies/arrow-debreu-exchange-market-and-competitive-equilibrium.md) whose utilities are separable piecewise-linear concave, with unit supplies; its equilibrium notion asks every good to be allocated in full, where that page allows excess supply of goods priced at zero (the source's convention; its footnote 3 notes that, utilities being nondecreasing, goods priced at zero can always be fully distributed).

## Remarks

Section 2 of the source does not specify $f_{ij}$ beyond its last segment, while Section 6 speaks of "the last (infinite) segment" of $f_{ij}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- V. V. Vazirani and M. Yannakakis, "Market equilibrium under separable, piecewise-linear, concave utilities", *Journal of the ACM* 58(3), Article 10, 2011, <https://doi.org/10.1145/1970392.1970394>: Section 2 (the Fisher model), Sections 3–5 (Lemma 3.1, Theorems 4.1 and 5.1), Section 6 (the Arrow–Debreu model) and Section 8 (Theorem 8.1, Lemmas 8.2 and 8.3).
