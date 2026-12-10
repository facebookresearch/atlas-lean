# NEXP reduces to O(log n)-approximating K

This page asks whether randomized polynomial-time non-adaptive reductions to approximating Kolmogorov complexity within a logarithmic additive term can decide the languages of nondeterministic exponential time.

Fix a universal Turing machine $U$. The Kolmogorov complexity $K(q)$ of a string $q$ is the minimum length of a string $y$ with $U(y)=q$. Kolmogorov complexity is treated as a functional oracle: on query $q$ it returns $K(q)$. An oracle $O$ is a $\beta$-additive approximation of $K$ if $|O(q)-K(q)|\le\beta(|q|)$ for every $q$, and a reduction to $\beta$-approximating $K$ must be correct with every such oracle. For $\beta=O(\log n)$ this is robust to the prefix-free variant. In $O(\log n)$-additively approximating $K$, the variable $n$ is the query length $|q|$, and $\beta(n)=c\log n$ for a constant $c$.

A randomized polynomial-time reduction from a language $L$ is a probabilistic oracle machine that, on input $x$, runs in time polynomial in $|x|$ and outputs whether $x\in L$. It is non-adaptive if all its queries are fixed by $x$ and its random bits before any answer is seen. A reduction is polynomially honest if every query on input $x$ has length $|x|^{\Omega(1)}$. It has advantage $\epsilon$ if it is correct with probability at least $1/2+\epsilon$, and constant advantage means that $\epsilon$ is a positive constant. $\mathsf{NEXP}$ is the class of languages decided by nondeterministic Turing machines in time $2^{n^{O(1)}}$ on inputs of length $n$.

**Theorem.** Every $L\in\mathsf{NEXP}$ has a polynomially honest randomized polynomial-time non-adaptive reduction with constant advantage to $O(\log n)$-additively approximating $K$.

## Expansion

This result is due to Hirahara.

## Depends on

- [Kolmogorov complexity](../k.md)
- [The complexity class NEXP](../../complexity-classes/time-and-space-complexity-classes/nexp.md)

## Proof depends on

None.

## Sources

- Michael Saks and Rahul Santhanam, "On Randomized Reductions to the Random Strings", *37th Computational Complexity Conference (CCC 2022)*, LIPIcs, 2022, https://doi.org/10.4230/LIPIcs.CCC.2022.29 (Theorem 3, second part; Corollary 32).
