# Gaussian link count of G-saturated structures

This page concerns the number of links in a random G-saturated homopolymer RNA secondary structure of length $n$, drawn with probability proportional to a fixed weight per link, and how the distribution of that number behaves as $n$ grows.

**Setting.** A homopolymer secondary structure on $\{1,\dots,n\}$ is a noncrossing set of base pairs (links) $(i,j)$, $i<j$, with no base in two links, such that every hairpin loop contains at least $\theta \ge 0$ unpaired bases and every stem (maximal run of stacked links) satisfies a minimum-length threshold $\tau \ge 0$: a stem of $k+1$ stacked links has length $k$, and every stem has length at least $\tau$. The length of the structure is $n$. With the **base stacking energy** $E(S) = -T(S)$, where $T(S)$ is the sum of the sizes of all stems, a structure is **G-saturated** (locally optimal for the stacking energy) if no valid link can be added that extends an existing stem. A structure is **saturated** (locally optimal for the Nussinov energy, $-1$ per link) if no link can be added at all. For $\tau>0$ the two notions coincide; for $\tau=0$ saturated structures form a strict subclass of G-saturated ones.

**Theorem.** Fix $p>0$. Let $X_n$ be the number of links of a G-saturated (or saturated, or general) structure of length $n$ drawn with probability proportional to $p^{\#\text{links}}$. There are computable $\mu,\sigma>0$ such that $(X_n - \mu n)/(\sigma\sqrt n)$ converges in distribution to a standard normal law.

## Expansion

The plane-tree encoding turns the local optimality constraints into local conditions on corner weights, so the class is specified by a one-line algebraic equation $f=Q(t,s,f)$ with $Q$ rational with nonnegative coefficients (see [Asymptotic count of G-saturated structures](asymptotic-count-of-g-saturated-structures.md)). The central limit law follows from Drmota's bivariate version (Theorem 4 of the source), applied with an extra variable $u$ marking links.

## Depends on

- [RNA secondary structure](../../nussinov-algorithm-for-rna-secondary-structure/is-structure.md)

## Proof depends on

- [RNA secondary structure](../../nussinov-algorithm-for-rna-secondary-structure/is-structure.md)
- [Asymptotic count of G-saturated structures](asymptotic-count-of-g-saturated-structures.md)

## Sources

- É. Fusy and P. Clote, "Combinatorics of locally optimal RNA secondary structures", arXiv:1112.4610 (2011), Section 5, Proposition 2, <https://doi.org/10.48550/arXiv.1112.4610>.
