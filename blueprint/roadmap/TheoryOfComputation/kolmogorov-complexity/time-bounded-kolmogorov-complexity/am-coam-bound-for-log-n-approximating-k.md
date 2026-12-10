# AM ∩ coAM bound for ω(log n)-approximating K

This page asks how powerful an honest randomized polynomial-time non-adaptive reduction from a computable language to approximating Kolmogorov complexity within a super-logarithmic additive term can be, measured by the complexity class that the language must then lie in.

Fix a universal Turing machine $U$. The Kolmogorov complexity $K(q)$ of a string $q$ is the minimum length of a string $y$ with $U(y)=q$. Kolmogorov complexity is treated as a functional oracle: on query $q$ it returns $K(q)$. An oracle $O$ is a $\beta$-additive approximation of $K$ if $|O(q)-K(q)|\le\beta(|q|)$ for every $q$, and a reduction to $\beta$-approximating $K$ must be correct with every such oracle. For $\beta=\omega(1)$ this is robust to the choice of universal machine. In $\omega(\log n)$-additively approximating $K$, the variable $n$ is the query length $|q|$, and $\beta(n)=\omega(\log n)$ means that $\beta(n)/\log n$ tends to infinity.

A randomized polynomial-time reduction $F$ from a language $L$ is a probabilistic oracle machine that, on input $x$, runs in time polynomial in $|x|$ and outputs whether $x\in L$. It is non-adaptive if all its queries are fixed by $x$ and its random bits before any answer is seen. A reduction is polynomially honest if every query on input $x$ has length $|x|^{\Omega(1)}$. It has advantage $\epsilon$ if it is correct with probability at least $1/2+\epsilon$, and inverse-polynomial advantage means $\epsilon\ge 1/|x|^{O(1)}$. A language is computable if some Turing machine decides it. $\mathsf{AM}$ is the class of languages that have constant-round polynomial-time Arthur–Merlin protocols for membership, and $\mathsf{coAM}$ is the class of complements of languages in $\mathsf{AM}$.

**Theorem.** If a computable language $L$ has a randomized polynomial-time non-adaptive reduction $F$ to $\omega(\log n)$-additively approximating $K$ that is polynomially honest and has inverse-polynomial advantage, then $L\in\mathsf{AM}\cap\mathsf{coAM}$.

The previous best upper bound for languages reducible to $\omega(\log n)$-approximation was $\mathsf{EXPSPACE}$.

## Expansion

Fix the reduction $M$ (the oracle machine of $F$) and an input $x$. Let $\pi(q)$ be the probability, over the reduction's randomness and a random query index, that $q$ is the query asked. Use the context-sensitive oracle $J^M_x(q)=\lceil\log 1/\pi(q)\rceil$, which is $\beta$-close to $K(q)$ for all but a small fraction of queries. For every sufficiently long $x$, one builds a context-insensitive $\beta$-approximation $K'$ of $K$ that agrees with $J$ on all queries of most runs, so $M^J$ computes $L$ with advantage $\epsilon/2$. The argument picks the first failing $x$, which has low Kolmogorov complexity, and honesty ties $|x|$ to the query lengths. Each value of $J$ is an approximate counting problem, solvable in $\mathsf{AM}\cap\mathsf{coAM}$. To make Merlin's answers consistent, a random shift $J[\gamma]$ with $\gamma\in[0,1)$ is used, and for a random $\gamma$ the computation $M^{J[\gamma]}$ is simulated in $\mathsf{AM}\cap\mathsf{coAM}$.

## Depends on

- [Kolmogorov complexity](../k.md)
- [The class AM (Arthur–Merlin)](../../complexity-classes/time-and-space-complexity-classes/am.md)
- [The class coAM](../../complexity-classes/time-and-space-complexity-classes/co-am.md)

## Proof depends on

None.

## Sources

- Michael Saks and Rahul Santhanam, "On Randomized Reductions to the Random Strings", *37th Computational Complexity Conference (CCC 2022)*, LIPIcs, 2022, https://doi.org/10.4230/LIPIcs.CCC.2022.29 (Theorem 3, first part; Theorem 29).
