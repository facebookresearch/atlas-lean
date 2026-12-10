# PH collapse if SAT reduces to approximating K

This page asks what would follow if SAT reduced, by an honest randomized polynomial-time non-adaptive reduction, to approximating Kolmogorov complexity within a super-logarithmic additive term.

Fix a universal Turing machine $U$. The Kolmogorov complexity $K(q)$ of a string $q$ is the minimum length of a string $y$ with $U(y)=q$. Kolmogorov complexity is treated as a functional oracle: on query $q$ it returns $K(q)$. An oracle $O$ is a $\beta$-additive approximation of $K$ if $|O(q)-K(q)|\le\beta(|q|)$ for every $q$, and a reduction to $\beta$-approximating $K$ must be correct with every such oracle. In $\omega(\log n)$-additively approximating $K$, the variable $n$ is the query length $|q|$, and $\beta(n)=\omega(\log n)$ means that $\beta(n)/\log n$ tends to infinity.

A randomized polynomial-time reduction from a language $L$ is a probabilistic oracle machine that, on input $x$, runs in time polynomial in $|x|$ and outputs whether $x\in L$. It has advantage $\epsilon$ if it is correct with probability at least $1/2+\epsilon$. On this page, as in the dichotomy from which the source derives this result, a randomized reduction has inverse-polynomial advantage: there is a polynomial $p$ such that, for every input $x$ and every allowed oracle, it is correct with probability at least $1/2+1/p(|x|)$. It is non-adaptive if all its queries are fixed by $x$ and its random bits before any answer is seen. It is polynomially honest if every query on input $x$ has length $|x|^{\Omega(1)}$. SAT is the language of satisfiable Boolean formulas. The polynomial hierarchy $\mathsf{PH}$ is the union over $k$ of the classes $\Sigma_k^p$ of languages decided in polynomial time by alternating machines with $k$ alternations. It collapses if $\mathsf{PH}=\Sigma_k^p$ for some $k$.

**Theorem.** If there is a polynomially honest randomized polynomial-time non-adaptive reduction from SAT to $\omega(\log n)$-additively approximating $K$, then the polynomial hierarchy collapses.

## Expansion

This follows from [AM ∩ coAM bound for ω(log n)-approximating K](am-coam-bound-for-log-n-approximating-k.md) because $\mathsf{SAT}\in\mathsf{AM}\cap\mathsf{coAM}$ collapses $\mathsf{PH}$.

## Depends on

- [Kolmogorov complexity](../k.md)
- [The polynomial hierarchy](../../complexity-classes/time-and-space-complexity-classes/ph.md)

## Proof depends on

- [AM ∩ coAM bound for ω(log n)-approximating K](am-coam-bound-for-log-n-approximating-k.md)

## Sources

- Michael Saks and Rahul Santhanam, "On Randomized Reductions to the Random Strings", *37th Computational Complexity Conference (CCC 2022)*, LIPIcs, 2022, https://doi.org/10.4230/LIPIcs.CCC.2022.29 (Corollary 5).
