# Open syncmer sketching speeds chaining without slowing extension

**Setting.** In the random-string model of [expected runtime and recoverability of k-mer seed-chain-extend](expected-runtime-and-recoverability-of-k-mer-seed-chain-extend.md), seeds are now restricted to a *sketch* chosen by the *open syncmer* rule. Fix $s < k$ and a uniformly random total order on the $4^s$ strings of length $s$, chosen independently of the string and the mutations. A $k$-mer contains $c = k - s + 1$ overlapping $s$-mers; it is selected (an *open syncmer*) iff its smallest $s$-mer in this order, taking the rightmost one if the smallest $s$-mer occurs more than once, starts at the $\lceil c/2 \rceil$-th position (one-indexed) of the $k$-mer. Assume $c$ is odd, so this is the middle position $(c+1)/2$. The rule is context independent: whether a $k$-mer is selected depends only on the $k$-mer itself, so the same $k$-mer is selected in $S$ and $S'$ whenever it is present in both. Its density, the expected fraction of selected $k$-mers, is within $c^2 4^{-s}$ of $1/c$: when the $c$ $s$-mers of a $k$-mer are distinct, the smallest is equally likely to be at each position, and two of them coincide with probability at most $\binom{c}{2} 4^{-s}$. Two consecutive selected $k$-mers start at least $(c+1)/2$ positions apart. Anchors are formed only from selected $k$-mers, and chains, extension and recoverability are as in the unsketched model.

**Theorem.** Under the hypotheses of the unsketched theorem, with $k = C\log_4 n$, let $c = O(\log n) < k$ be odd with $s - 3 \log_4 c \to \infty$, so that the density is $(1 + o(1))/c$, and take the gap parameter

$$\zeta = \frac{1}{6\,g'(n)}, \qquad g'(n) = \frac{200}{8}\,C\,\log_4(n)\,\ln(n)\Big(\frac32\,n^{C\alpha} + 2\Big).$$

For open-syncmer-sketched seed-chain-extend:

- the expected extension time is $O\bigl(\min\bigl(\tfrac{1}{c^2}\, m\, n^{C\alpha}\log^3 n,\; c\, m\, n^{C\alpha}\log n\bigr)\bigr)$;
- the expected chaining time is $O\bigl(\tfrac1c\, m\, n^{-C\alpha}\log m\bigr)$;
- the expected recoverability of any optimal chain is still at least $1 - O(1/\sqrt m)$.

Thus even with $c = \Theta(\log n)$ the asymptotic extension bound is unchanged up to polylogarithmic factors, while chaining speeds up by a factor $c$: sketching can reduce chaining time without increasing extension time much.

## Depends on

- [Expected runtime and recoverability of k-mer seed-chain-extend](expected-runtime-and-recoverability-of-k-mer-seed-chain-extend.md)

## Expansion

Context independence makes sketched anchors a thinning of unsketched ones: an anchor $(i,j)$ survives with probability $1/c$, independently of whether the $k$-mers match, so the analysis of homologous and spurious anchors carries over with an extra factor $1/c$. Open syncmers additionally guarantee spacing: in the next overlapping $k$-mer the possible positions of the new smallest $s$-mer are restricted, so for odd $c$ two consecutive open syncmers start at least $(c+1)/2$ positions apart. This weakens the dependence between nearby seeds, which bounds the gaps sketching introduces between surviving anchors and hence the extra extension cost. Other schemes such as minimizers or FracMinHash are not context independent or lack this spacing property and behave differently.

## Remarks

The source states its sketched result (Theorem 2) for every odd $c = O(\log n) < k$ and takes the density to be $1/c$ "up to a small error term" that it ignores (Methods, "Sketching and local k-mer selection"). Without a growth condition on $s$ the conclusion fails. For $s = 2$ and $c = k - 1$ with $k$ even, a $k$-mer is selected only if its middle $2$-mer does not recur to its right, which has probability at most $(15/16)^{k/4 - O(1)}$ rather than about $1/c$. So for suitable parameters satisfying the other hypotheses, the expected number of selected query $k$-mers tends to zero, there are no anchors with probability tending to one, and the expected recoverability tends to zero. The condition $s - 3 \log_4 c \to \infty$ makes the relative density error at most $c^3 4^{-s} = o(1)$.

## Sources

- J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n) time through an average-case analysis of the seed-chain-extend heuristic", *Genome Research* (2023), Results, "Sketching and local k-mer selection", Theorem 2, Theorem 7 and Lemma 10. <https://doi.org/10.1101/gr.277637.122> (PMC10538486)
