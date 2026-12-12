# Alexander's rate of convergence for the expected LCS length

The expected length of a longest common subsequence of two random strings of length n is within order the square root of n log n of its linear asymptote, from below.

Let $A_1,A_2,\dots$ and $B_1,B_2,\dots$ be independent sequences of i.i.d. letters with the same law on a finite alphabet, let $L_n$ be the length of a longest common subsequence of $A_1\cdots A_n$ and $B_1\cdots B_n$, and let $\gamma=\lim_n\mathbb E[L_n]/n$, which exists by superadditivity of $\mathbb E[L_n]$.

**Theorem (Alexander, 1994).** Under the hypotheses above there is a constant $C$ depending only on the letter distributions such that for all $n\ge2$

$$
\gamma\,n-C\sqrt{n\log n}\ \le\ \mathbb E[L_n]\ \le\ \gamma\,n .
$$

The upper bound follows from superadditivity of $\mathbb E[L_n]$; the lower bound combines a geometric argument on concatenations with concentration of $L_n$ around its mean.

## Depends on

- [Superadditivity of the expected LCS length](../../../../Combinatorics/probabilistic-combinatorics/chv-tal-sankoff-constant/expected-lcslength-superadditive.md)

## Proof depends on

- [Superadditivity of the expected LCS length](../../../../Combinatorics/probabilistic-combinatorics/chv-tal-sankoff-constant/expected-lcslength-superadditive.md)
- [Azuma-Hoeffding inequality for adaptive processes with bounded conditional ranges](../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/azuma-hoeffding-bounded-conditional-ranges.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Superadditivity of E[L_n] and the Chvatal-Sankoff limit.
2. Concentration of L_n around its mean via martingale bounds.
3. Upper bound E[L_n] <= gamma n and the sqrt(n log n) lower deviation.

## Sources

- [K. S. Alexander, *The Rate of Convergence of the Mean Length of the Longest Common Subsequence*, The Annals of Applied Probability (1994)](https://doi.org/10.1214/aoap/1177004903)
