# Assignment game

The assignment game models a two-sided market where each buyer trades with at most one seller; pair surpluses form a matrix and a coalition's worth is its best total surplus from buyer-seller pairs.

**Setting.** Let $B$ and $S$ be finite, disjoint, nonempty sets of buyers and sellers and $a=(a_{ij})_{i\in B,j\in S}$ a matrix with $a_{ij}\ge0$. In the housing interpretation $a_{ij}=\max\{h_{ij}-c_j,0\}$, where $h_{ij}$ is buyer $i$'s value for seller $j$'s house and $c_j$ is seller $j$'s reservation value.

**Definition (Assignment game, Shapley and Shubik 1971).** For a coalition $T\subseteq B\cup S$, a matching in $T$ is a set of pairs $(i,j)\in(T\cap B)\times(T\cap S)$ in which every agent appears at most once. The worth of $T$ is

$$
w(T)=\max\Big\{\sum_{(i,j)\in M}a_{ij}:M\text{ a matching in }T\Big\},
$$

the empty matching being allowed, so $w(T)=0$ when $T$ contains no buyer or no seller. A matching of $B\cup S$ attaining $w(B\cup S)$ is an optimal assignment. A payoff vector is a pair $(u,v)\in\mathbb{R}^{B}\times\mathbb{R}^{S}$, and the core is the set of payoff vectors with

$$
\sum_{i\in T\cap B}u_i+\sum_{j\in T\cap S}v_j\ge w(T)\text{ for all }T\subseteq B\cup S,\qquad\sum_{i\in B}u_i+\sum_{j\in S}v_j=w(B\cup S).
$$

**Conventions.** Payoffs are net of reservation values, so stand-alone worths are $0$ and core payoffs satisfy $u_i\ge0$, $v_j\ge0$. The sides may have different sizes.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Shapley and Shubik, The assignment game I: The core, International Journal of Game Theory 1 (1971), 111-130](https://doi.org/10.1007/bf01753437)
