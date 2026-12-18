# Lember-Matzinger order of the standard deviation of the LCS

For two independent random binary sequences in which one letter is sufficiently rare, the length of a longest common subsequence has standard deviation of exact order the square root of the length, confirming a linear-variance conjecture in this asymmetric regime.

For $p\in(0,1)$ let $X_1,X_2,\dots$ and $Y_1,Y_2,\dots$ be independent sequences of i.i.d. letters with $\mathbb P(X_i=1)=\mathbb P(Y_i=1)=p$ and value $0$ otherwise, and let $L_n$ be the length of a longest common subsequence of $X_1\cdots X_n$ and $Y_1\cdots Y_n$.

**Theorem (Lember–Matzinger, 2009).** Under the hypotheses above there is $p_0\in(0,\tfrac12)$ such that for every $p\in(0,p_0]$ there are constants $0<c\le C<\infty$ and $n_0$ with

$$
c\,n\ \le\ \mathrm{Var}(L_n)\ \le\ C\,n\qquad\text{for all }n\ge n_0 .
$$

The upper bound holds for all letter laws by the Efron–Stein inequality, since changing one letter changes $L_n$ by at most $1$; the lower bound is the new content, obtained by showing that the conditional expectation of $L_n$ given the number of ones has a slope bounded away from zero. For uniform binary letters the linear lower bound remains open.

## Depends on

- [Longest common subsequence length is a Needleman–Wunsch instance](../../sequence-alignment/pairwise-sequence-alignment/longest-common-subsequence-length-eq-nw.md)

## Proof depends on

- [Linear variance upper bound for binary LCS](../../../../Combinatorics/probabilistic-combinatorics/chv-tal-sankoff-constant/variance-of-the-longest-common-subsequence/linear-variance-upper-bound-for-binary-lcs.md)
- [Azuma-Hoeffding inequality for adaptive processes with bounded conditional ranges](../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/azuma-hoeffding-bounded-conditional-ranges.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. LCS of two independent i.i.d. binary sequences with a rare letter.
2. Efron-Stein upper bound Var(L_n) <= C n.
3. Lower bound via the dependence of E[L_n] on the number of rare letters, valid for p <= p_0.

## Sources

- [J. Lember and H. Matzinger, *Standard deviation of the longest common subsequence*, The Annals of Probability (2009)](https://doi.org/10.1214/08-aop436)
