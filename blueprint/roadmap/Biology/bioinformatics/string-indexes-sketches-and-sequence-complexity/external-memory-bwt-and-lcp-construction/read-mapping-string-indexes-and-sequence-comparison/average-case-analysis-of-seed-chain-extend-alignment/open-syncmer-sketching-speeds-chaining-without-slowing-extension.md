# Open syncmer sketching speeds chaining without slowing extension

**Setting.** In the random-string model of [expected runtime and recoverability of k-mer seed-chain-extend](expected-runtime-and-recoverability-of-k-mer-seed-chain-extend.md), seeds are now restricted to a *sketch* chosen by the *open syncmer* rule. Fix $s < k$ and a uniformly random total order on the $4^s$ strings of length $s$, chosen independently of the string and the mutations. A $k$-mer contains $w = k - s + 1$ overlapping $s$-mers; it is selected (an *open syncmer*) iff its smallest $s$-mer in this order, taking the rightmost one if the smallest $s$-mer occurs more than once, starts at the $\lceil w/2 \rceil$-th position (one-indexed) of the $k$-mer. Assume $w$ is odd, so this is the middle position $(w+1)/2$. The rule is context independent: whether a $k$-mer is selected depends only on the $k$-mer itself, so equal $k$-mers receive the same selection decision. Write $\rho$ for its density, the expected fraction of selected $k$-mers. Shaw and Yu approximate the density by $1/(k - s + 1)$ (Methods, "Sketching and local k-mer selection"). Two consecutive selected $k$-mers start at least $(w+1)/2$ positions apart. Anchors are formed only from selected $k$-mers, and chains, extension and recoverability are as in the unsketched model.

**Published statement (Shaw and Yu, Theorem 2).** The paper writes $1/c$ for the expected selected fraction and uses $c = w$ after neglecting the density error. Shaw and Yu state that, under the hypotheses of the unsketched theorem, with $k = C\log_4 n$, $c = O(\log n) < k$ and the gap parameter

$$\zeta = \frac{1}{6\,g'(n)}, \qquad g'(n) = \frac{200}{8}\,C\,\log_4(n)\,\ln(n)\Big(\frac32\,n^{C\alpha} + 2\Big),$$

open-syncmer-sketched seed-chain-extend has the following properties:

- the expected extension time is $O\bigl(\min\bigl(\tfrac{1}{c^2}\, m\, n^{C\alpha}\log^3 n,\; c\, m\, n^{C\alpha}\log n\bigr)\bigr)$;
- the expected chaining time is $O\bigl(\tfrac1c\, m\, n^{-C\alpha}\log m\bigr)$;
- the expected recoverability of any optimal chain is still at least $1 - O(1/\sqrt m)$.

They conclude that the asymptotic upper bound on extension runtime "is the same even if we let $c$ grow with $n$ like $c = \Theta(\log n) < k$", and that "Sketching can reduce chaining time without increasing extension time much".

**Density under a growth condition.** The condition $s - 3\log_4 w \to \infty$, which is not a hypothesis of the paper, is sufficient for $\rho = (1 + o(1))/w$. This page does not state the runtime and recoverability conclusions with $c = w$ under that condition, since no cited result establishes them.

## Depends on

- [Expected runtime and recoverability of k-mer seed-chain-extend](expected-runtime-and-recoverability-of-k-mer-seed-chain-extend.md)

## Expansion

By context independence, equal $k$-mers receive the same selection decision. Open syncmers additionally guarantee spacing: in the next overlapping $k$-mer the possible positions of the new smallest $s$-mer are restricted, so for odd $w$ two consecutive open syncmers start at least $(w+1)/2$ positions apart. This weakens the dependence between nearby seeds, which bounds the gaps sketching introduces between surviving anchors and hence the extra extension cost. Other schemes such as minimizers or FracMinHash are not context independent or lack this spacing property and behave differently.

## Remarks

Shaw and Yu, Methods, "Sketching and local k-mer selection", on the density of open syncmers: "up to a small error term" … "which we will ignore".

## Sources

- J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n) time through an average-case analysis of the seed-chain-extend heuristic", *Genome Research* 33 (2023), 1175–1187, Results, "Theoretical results", Theorem 2; Methods, "Sketching and local k-mer selection", the density paragraph, Theorem 7 and Lemma 10. <https://doi.org/10.1101/gr.277637.122> (PMC10538486)
