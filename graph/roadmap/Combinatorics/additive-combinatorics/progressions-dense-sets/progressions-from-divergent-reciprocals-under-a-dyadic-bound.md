# Progressions from divergent reciprocals under a summable dyadic extremal bound

Let $k\ge2$, and for $N\in\mathbb N$ let $r_k(N)$ be the largest size of a subset of $\{1,\ldots,N\}$ containing no arithmetic progression $a,a+d,\ldots,a+(k-1)d$ with $d>0$, as in [Largest size of a progression-free subset of $\{1, \dots, N\}$](arithmetic-progressions-and-progression-free-set/max-card.md). Suppose that the series $\sum_{m\ge0}r_k(2^m)/2^m$, whose terms are nonnegative, converges. Let $A\subseteq\mathbb N$ and let $u_n$ be $1/n$ for positive $n\in A$ and zero otherwise (in particular $u_0=0$, regardless of whether $0\in A$). If $\sum_n u_n$ is not summable, then there exist $a,d\in\mathbb N$ with $d>0$ and $a+id\in A$ for all $0\le i<k$.

## Depends on

- [Largest size of a progression-free subset of $\{1, \dots, N\}$](arithmetic-progressions-and-progression-free-set/max-card.md)

## Proof depends on

- [Progression-free subsets are bounded by the extremal size](arithmetic-progressions-and-progression-free-set/card-le-max-card.md)

## Proof outline

Suppose that $A$ contains no such progression. For each $m\ge0$, the elements of $A$ in the dyadic block $[2^m,2^{m+1})$, shifted down by $2^m-1$ into $\{1,\ldots,2^m\}$, still contain none, so by the extremal bound there are at most $r_k(2^m)$ of them. Each has reciprocal at most $2^{-m}$, so the block contributes at most $r_k(2^m)/2^m$ to $\sum_n u_n$. Summing over the blocks bounds every finite partial sum of $\sum_n u_n$ by $\sum_{m\ge0}r_k(2^m)/2^m$; as $u_n\ge0$, $\sum_n u_n$ is then summable.

## Sources

- [Lean proof: `OAI.Erdos3.hasAP_of_not_summable_reciprocal`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Results/Reciprocal.lean#L86-L90), with its definitions [`HasAP`, `extremalNumber` and `reciprocalTerm`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Model.lean#L7-L25) and the [bound for a translated interval](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Results/Basic.lean#L96-L122), in the public formalization at commit `3344da59991ed94f9ba711217b29c1d760badfa6`. The Lean statement covers every length $k$. Its extremal number is the largest size of a subset of $\{1,\ldots,N\}$ that contains no $a+id$, $0\le i<k$, with $d>0$; for $k\ge2$ this is $r_k(N)$ above.
