# Upper bound and necessary length for full abelian complexity

Let $w$ be a finite word over the four-letter alphabet $\{A,C,G,T\}$ (represented in Lean by the four indices $0,1,2,3$). For a nonnegative integer $n$, let $\rho_w(n)$ be the number of distinct Parikh vectors of the contiguous length-$n$ factors of $w$. The Parikh vector of a factor lists its counts of $A$, $C$, $G$ and $T$, in that order. In particular, $\rho_w(0)=1$ (the empty factor), and $\rho_w(n)=0$ if $n>|w|$, where $|w|$ is the length of the word.

1. **Upper bound.** For every integer $n$ with $1\le n\le |w|$,

    $$1\le \rho_w(n)\le \binom{n+3}{3}.$$

2. **Necessary length.** For every nonnegative integer $m$, if $\rho_w(m)=\binom{m+3}{3}$, then

    $$|w|\ge \binom{m+3}{3}+m-1.$$

    The hypothesis concerns only length $m$, not the shorter lengths. At $m=0$ the length bound is $|w|\ge 0$. The bound does not assert that any word of the indicated length attains full complexity.

C. Wu, J. Chen, Y. Liu, and X. Hu, *Improved prediction of regulatory element using hybrid
abelian complexity features with DNA sequences*, IJMS 20 (2019), 1704, §3.3 (definition)
and §3.4 (Theorems 2–3), <https://doi.org/10.3390/ijms20071704>.

## Remarks

The source's claims beyond the statement above.

- For ordinary subword complexity, Wu et al. give a de Bruijn-type existence result: for each positive $n$, some word of length $4^n+n-1$ contains all $4^i$ distinct words of length $i$ as contiguous factors for each $1\le i\le n$ (§3.2, Corollary 1) (not read; unverified).
- Wu et al. give an example where abelian complexity decreases between two valid positive window lengths (§3.3–3.4) (not read; unverified).
- For a word of length $1000$, the necessary length bound rules out full complexity above the cutoff $m_0=16$; it does not establish attainment at $16$. Wu et al. use this cutoff when choosing window lengths for prediction features (not read; unverified).

## Sources

- C. Wu, J. Chen, Y. Liu and X. Hu, "Improved prediction of regulatory element using hybrid abelian complexity features with DNA sequences", *International Journal of Molecular Sciences* 20 (2019), 1704, Section 3.2, Definitions 1–2, Theorem 1 and Corollary 1; Section 3.3, Definitions 3–4; and Section 3.4, Theorems 2–3. <https://doi.org/10.3390/ijms20071704> (PMC6480087)
