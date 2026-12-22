# Statistical indistinguishability of distribution ensembles

Let $X = (X_n)_{n \in \mathbb{N}}$ and $Y = (Y_n)_{n \in \mathbb{N}}$ be families of probability mass functions on the set of finite bit strings. For a set $E$ of bit strings, the mass $X_n(E) = \sum_{w \in E} X_n(w)$ is the value of the outer measure of $X_n$ at $E$, taken as a real number, and likewise for $Y_n$. The ensembles $X$ and $Y$ are *statistically indistinguishable* if there is one real function $\varepsilon$ on $\mathbb{N}$ that is a [negligible advantage](../asymptotic-security/negligible-adv.md) (that is, $\varepsilon(n) \le e(n)$ for all $n$ for some rational-valued $e$ such that, for every natural number $c$, $e(n) \le 1/n^c$ for all large enough $n$) such that

$$X_n(E) \le Y_n(E) + \varepsilon(n)$$

for every $n \in \mathbb{N}$ and every set $E$ of bit strings, the empty set and infinite sets included. There is no restriction on the sizes of the supports of $X_n$ and $Y_n$ or on the lengths of the strings in them.

## Remarks

The source's claims beyond the statement above. Boneh and Shoup define the statistical distance of two distributions $P_0$ and $P_1$ on a finite set $R$ as $\Delta[P_0, P_1] = \frac12 \sum_{r \in R} |P_0(r) - P_1(r)|$ (Definition 3.5, p. 83), show that it equals the largest value of $|P_0[R'] - P_1[R']|$ over the subsets $R'$ of $R$ (Theorem 3.10, pp. 83–84), and call $P_0$ and $P_1$ statistically indistinguishable when $\Delta[P_0, P_1]$ is negligible (Definition 3.6, p. 85). Read asymptotically, the two distributions are families indexed by the security parameter, each member on a finite set of bit strings whose lengths are bounded by a polynomial in the parameter, and the statistical distance must be negligible as a function of the parameter; efficient samplability is not required (§3.11.1, p. 87). The source derives from its Theorem 3.11 (p. 84) that statistically indistinguishable distributions are computationally indistinguishable (Corollary 3.12, p. 85). The definition above drops the finiteness and the length bound, and bounds the mass of each set in place of the statistical distance.

Other pages state these related results. [Statistical indistinguishability and total variation](statistically-indistinguishable-iff-negl.md) shows that the definition above holds exactly when the total variation distance of $X_n$ and $Y_n$ is a negligible advantage, and [Rational error bounds for statistical indistinguishability](statistically-indistinguishable-iff-exis.md) shows that the bound $\varepsilon$ may be taken rational-valued. [Statistically indistinguishable ensembles are computationally indistinguishable](statistical-implies-computational-indistinguishability.md) states the corollary for ensembles.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, January 2023, [authors' copy](https://toc.cryptobook.us/book.pdf), §3.11, Definitions 3.5 and 3.6, Theorems 3.10 and 3.11 and Corollary 3.12 (pp. 83–85), and §3.11.1 (p. 87).
- O. Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge University Press, 2001 (not read; unverified).
