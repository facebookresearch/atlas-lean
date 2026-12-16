# Replicable claims and completeness in nondominated discrete-time models

In a [nondominated discrete-time market](nondominated-discrete-time-market.md) satisfying $\mathrm{NA}(\mathcal P)$, call $f$ *replicable* if $x + H \bullet S_T + h g = f$ $\mathcal P$-q.s. for some $x \in \mathbb R$ and semistatic $(H, h)$, and call the market *complete* if every Borel function $f : \Omega \to \mathbb R$ is replicable. For an [upper semianalytic](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/semianalytic-functions.md) $f : \Omega \to \mathbb R$, which is $\mathcal F$-measurable because analytic sets are [universally measurable](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/analytic-sets-are-universally-measurable.md), with $\pi(f)$ its [minimal superhedging price](robust-superhedging-theorem.md), the following are equivalent:

1. $f$ is replicable;
2. $Q \mapsto E_Q[f]$ is constant and finite on $\mathcal Q$;
3. for every $P \in \mathcal P$ there is $Q \in \mathcal Q$ with $P \ll Q$ and $E_Q[f] = \pi(f)$.

Moreover, the market is complete if and only if $\mathcal Q$ is a singleton.

## Depends on

- [Analytic sets are universally measurable](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/analytic-sets-are-universally-measurable.md)
- [Nondominated discrete-time market and quasi-sure no-arbitrage](nondominated-discrete-time-market.md)
- [Superhedging duality in nondominated discrete-time models](robust-superhedging-theorem.md)
- [Lower and upper semianalytic functions](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/semianalytic-functions.md)

## Proof depends on

- [Fundamental theorems and superhedging duality with a weight function](main-theorems-with-a-weight-function.md)
- [Superhedging duality in nondominated discrete-time models](robust-superhedging-theorem.md)

## Proof

The equivalence of 1–3 is the third part of the theorem with a weight function, with $\varphi = 1 + |g^1| + \cdots + |g^e| + |f|$, as the source states in its Remark 5.2. If $\mathcal Q = \{Q\}$ and $f$ is Borel, take $\varphi$ as above; by the first part of the theorem with a weight function $\mathcal Q_\varphi$ is nonempty, so $\mathcal Q_\varphi = \{Q\}$, the map $Q \mapsto E_Q[f]$ is trivially constant on it, and $f$ is replicable by the third part; so the market is complete. If the market is complete, then for every Borel $A \subseteq \Omega$, $f = \mathbf 1_A$ is replicable, so $Q \mapsto Q(A)$ is constant on $\mathcal Q$ by 2; a probability measure on the universal completion $\mathcal F$ is determined by its values on the Borel sets, so $\mathcal Q$ has at most one element, and it is nonempty by the fundamental theorem.

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 1.2, "Second Fundamental Theorem".
