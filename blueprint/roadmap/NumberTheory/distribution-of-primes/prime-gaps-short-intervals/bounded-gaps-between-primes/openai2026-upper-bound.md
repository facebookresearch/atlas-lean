# OpenAI's bound 186 on small prime gaps

Let $p_0 < p_1 < p_2 < \cdots$ be the primes in
increasing order. Then $\liminf_{n \to \infty} (p_{n+1} - p_n) \le 186$, where the liminf is
taken in $\mathbb{N} \cup \{\infty\}$.

## Remarks

**The source's claims beyond the statement above.** D. H. J. Polymath (*Res. Math. Sci.* 1 (2014), Paper 12, Theorem 4(i), p. 3) prove that $p_{n+1} - p_n \le 246$ for infinitely many $n$.

OpenAI (2026, unrefereed) claims a proof that $\liminf_{n \to \infty} (p_{n+1} - p_n) \le 186$ ("Improved short gaps between primes", 30 August 2026, Abstract and Corollary 1.2).

## Sources

- OpenAI, "Improved short gaps between primes", 30 August 2026, Abstract, Theorem 1.1 and Corollary 1.2, https://cdn.openai.com/pdf/51126fac-1b68-4128-9666-c908bcc16033/short_gaps.pdf; quoted in teorth/optimizationproblems, `constants/88a.md`. The source is an unrefereed preprint.
- D. H. J. Polymath, "Variants of the Selberg sieve, and bounded intervals containing many primes", *Research in the Mathematical Sciences* 1 (2014), Paper 12, Theorem 4(i), p. 3, https://doi.org/10.1186/s40687-014-0012-7.
