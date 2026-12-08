# Conjecture refuted

Let $g(n)$ be the least size of a set $A\subseteq\{0,\dots,n\}$ such that every $m\le n$ is a sum $a+b$ with $a,b\in A$ (an additive basis of $\{0,\dots,n\}$). Then $g(n)/(2\sqrt n)$ does not tend to $1$ as $n\to\infty$: the conjecture $g(n)\sim2\sqrt n$ is false.

## Remarks

The source poses the problem as: "Let $g(n)$ be minimal such that there exists $A\subseteq \{0,\ldots,n\}$ of size $g(n)$ with $\{0,\ldots,n\}\subseteq A+A$. Estimate $g(n)$. In particular is it true that $g(n)\sim 2n^{1/2}$?" (Erdős Problem 791).

**The source's claims beyond the statement above.** The problem page records: "The current best-known bounds are $(2.181\cdots+o(1))n\leq g(n)^2 \leq (3.458\cdots+o(1))n$. The lower bound is due to Yu [Yu15], and the upper bound is due to Kohonen [Ko17]. (The disproof of $g(n)\sim 2n^{1/2}$ was accomplished by Mrose [Mr79], who gave a construction implying $g(n)^2 \leq \frac{7}{2}n$.)" (Erdős Problem 791). Kohonen states Mrose's result asymptotically, for the maximal range $n(k)=\max_{|A|=k}n(A)$ of an additive 2-basis $A$ of size $k$, where "A set of non-negative integers $A$ is an additive 2-basis of size $k=|A|$ and range $n=n(A)$, if its sumset $A+A$ contains the integers $0,1,\ldots,n$ but not $n+1$": "For the lower bound, an explicit construction by Mrose [4] shows that $\liminf_{k\to\infty}\frac{n(k)}{k^{2}}\geq 2/7>0.2857$" (Section 1), counting "the necessary zero element" in the size (Section 1). His own construction improves this to "$\liminf_{k\to\infty}\frac{n(k)}{k^{2}}\geq 85/294>0.2891$" (Section 1, (1)).

The problem database lists problem 791 with status "open" (last update 2025-08-31); the problem also asks to estimate $g(n)$, which the statement does not address.

## Sources

- T. F. Bloom, "Erdős Problem #791" (last edited 24 September 2025), <https://www.erdosproblems.com/791>.
- J. Kohonen, "An improved lower bound for finite additive 2-bases", *J. Number Theory* 174 (2017), 518–524, <https://doi.org/10.1016/j.jnt.2016.11.011>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1606.04770v2.
- J. Kohonen, "An improved lower bound for finite additive 2-bases", preprint arXiv:1606.04770v2 (2017), Section 1, <https://arxiv.org/abs/1606.04770v2>.
- A. Mrose, "Untere Schranken für die Reichweiten von Extremalbasen fester Ordnung", *Abh. Math. Semin. Univ. Hambg.* 48 (1979), 118–124, <https://doi.org/10.1007/BF02941296>, as stated by Kohonen ([4]) and the problem page ([Mr79]).
- The problem database's entry for problem 791, `data/problems.yaml` of teorth/erdosproblems at commit 3c68f89625581208d3f2b47d754403d5893ee74b, <https://github.com/teorth/erdosproblems/blob/3c68f89625581208d3f2b47d754403d5893ee74b/data/problems.yaml>.
