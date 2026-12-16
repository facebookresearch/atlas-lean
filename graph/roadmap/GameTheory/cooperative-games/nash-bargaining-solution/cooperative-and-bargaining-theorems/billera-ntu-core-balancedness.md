# Billera's core theorem for games without side payments

Billera generalized Scarf's balancedness theorem for games without side payments: weighting each coalition's members by a system of positive vectors, every game balanced with respect to such a system has a nonempty core.

**Setting.** Let $N$ be a finite nonempty player set. An NTU game assigns to each nonempty $S\subseteq N$ a set $V(S)\subseteq\mathbb{R}^N$ that is nonempty, closed, comprehensive ($x\in V(S)$ and $y_S\le x_S$ imply $y\in V(S)$) and cylindrical (membership depends only on $x_S$), such that $v_i=\sup\{x_i:x\in V(\{i\})\}$ is finite and $\{x_S:x\in V(S),\ x_i\ge v_i\ \forall i\in S\}$ is bounded. The core is the set of $x\in V(N)$ for which no nonempty $S$ and $y\in V(S)$ satisfy $y_i>x_i$ for all $i\in S$.

A weight system is $\pi=(\pi^S)_{\emptyset\ne S\subseteq N}$ with $\pi^S\in\mathbb{R}^N_{\ge 0}$ and $\pi^S_i>0$ exactly for $i\in S$. A collection $\mathcal{C}$ of nonempty coalitions is $\pi$-balanced if there are $\lambda_S>0$ with

$$
\sum_{S\in\mathcal{C}}\lambda_S\,\pi^S=\pi^N .
$$

The game is $\pi$-balanced if $\bigcap_{S\in\mathcal{C}}V(S)\subseteq V(N)$ for every $\pi$-balanced collection $\mathcal{C}$.

**Theorem (Billera 1970).** If $V$ is $\pi$-balanced for some weight system $\pi$, then the core of $V$ is nonempty. Conversely, for hyperplane games (each $V(S)$ a half-space $\{x:\sum_{i\in S}a^S_ix_i\le c_S\}$ with $a^S\in\mathbb{R}^S_{>0}$), a nonempty core implies $\pi$-balancedness for a suitable $\pi$.

**Conventions.** The choice $\pi^S=\mathbf{1}_S$ recovers Scarf's balancedness; Billera also gave an example with nonempty core that is not $\pi$-balanced for any $\pi$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Reduce to a compact problem by truncating payoffs below individual levels and using the boundedness assumption.
- Apply a generalization of Scarf's combinatorial lemma in which the columns attached to coalitions are the weight vectors $\pi^S$, producing a $\pi$-balanced collection whose sets share a common point.
- $\pi$-balancedness places that point in $V(N)$, and the lemma's ordinal conditions show no coalition can improve on it.
- For hyperplane games, derive suitable weights from linear programming duality at a core point.

## Sources

- Billera, L. J. (1970). Some theorems on the core of an n-person game without side-payments. SIAM Journal on Applied Mathematics 18, 567-579. [doi:10.1137/0118049](https://doi.org/10.1137/0118049)
