# Finite-set criteria for uniform property Gamma

**Theorem (Castillejos–Evington–Tikuisis–White, Proposition 2.2).** Let $A$ be a separable $C^*$-algebra with nonempty weak-* compact tracial state space $T(A)$. For $x\in A$, put $\|x\|_{2,T(A)}=\sup_{\tau\in T(A)}\tau(x^*x)^{1/2}$, and write $[e,a]=ea-ae$. Fix a free ultrafilter $\omega$ on $\mathbb N$. The following are equivalent:

1. In the uniform tracial ultrapower for $\omega$, every positive integer $m$ admits a partition of the unit into $m$ projections commuting with the constant image of $A$, each splitting the trace of every constant element by the factor $1/m$ against every limit trace. A limit trace is the trace induced by a sequence $(\tau_n)$ in $T(A)$, with value $\lim_{n\to\omega}\tau_n(x_n)$ on the class of a bounded sequence $(x_n)$ in $A$.
2. For every finite $F\subseteq A$, every $\varepsilon>0$, and every positive integer $m$, there are pairwise orthogonal positive contractions $e_1,\ldots,e_m\in A$ such that, for each $a\in F$ and each $i$, $\|[e_i,a]\|_{2,T(A)}<\varepsilon$ and the supremum of $\lvert\tau(ae_i)-\tau(a)/m\rvert$ over $\tau\in T(A)$ is less than $\varepsilon$.
3. The same finite-set condition holds with the stronger commutator bound $\|[e_i,a]\|<\varepsilon$ in operator norm.

The finite-set conditions do not require the contractions to be projections in $A$ or, even when $A$ is unital, to sum to $1_A$.

## Depends on

- [Uniform tracial quotient and all-order trace splitting](uniform-tracial-quotient-and-trace-splitting.md).

## Sources

- J. Castillejos, S. Evington, A. Tikuisis and S. White, *Uniform property Gamma*, Int. Math. Res. Not. IMRN 2022, no. 13, 9864–9908, <https://doi.org/10.1093/imrn/rnaa282>. [arXiv:1912.04207v3](https://arxiv.org/pdf/1912.04207v3), §1, equation (1.5), p. 6 (limit traces); §2, Definition 2.1 and Proposition 2.2, equations (2.2)–(2.3), pp. 9–10.
