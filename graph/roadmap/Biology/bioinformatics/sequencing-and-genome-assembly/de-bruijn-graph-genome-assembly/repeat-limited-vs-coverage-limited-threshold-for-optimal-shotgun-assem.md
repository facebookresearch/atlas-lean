# Repeat-limited versus coverage-limited threshold for shotgun assembly

Consider the [i.i.d. circular shotgun sampling model](iid-circular-shotgun-sampling-model.md) with letter distribution $p$. Fix $0<\varepsilon<1/2$ and $\bar L>0$. Let $H_2(p)$ be the [Rényi entropy of order two](../../walks-and-path-covers-in-assembly-graphs/safe-walks-in-metagenomic-assembly/renyi-two.md) and let $c_{\min}(\bar L)$ be the [minimum normalized coverage depth for perfect reconstruction](minimum-normalized-coverage-depth.md), with $\log$ denoting the natural logarithm throughout.

If $H_2(p)>0$, then

$$
c_{\min}(\bar L)=
\begin{cases}
\infty,&\bar L<2/H_2(p),\\
1,&\bar L>2/H_2(p).
\end{cases}
$$

## Remarks

The source's claims beyond the statement above.

> It turns out that the positions of the repeats are approximately uniformly distributed throughout the sequence, so if there are many repeats, then it is likely that at least two of them are interleaved.

Locator: arXiv:1203.6233, Section 2.2, “Repeat-limited regime,” heuristic explanation following the interleaved-repeat lemma.

> We show that for $\bar{L} > 2/H_2(\bf p)$, a simple greedy algorithm (perhaps surprisingly) attains the coverage lower bound.

Locator: arXiv:1203.6233, Section 2.3, “Coverage-limited regime.”

## Depends on

- [I.i.d. circular shotgun sampling model](iid-circular-shotgun-sampling-model.md)
- [Minimum normalized coverage depth for perfect reconstruction](minimum-normalized-coverage-depth.md)
- [Rényi entropy of order two](../../walks-and-path-covers-in-assembly-graphs/safe-walks-in-metagenomic-assembly/renyi-two.md)

## Proof depends on

- [Interleaved repeats below the shotgun read-length threshold](interleaved-repeats-below-shotgun-threshold.md)
- [A sequence with an interleaved pair of maximal repeats has a confusable partner](../bidirected-de-bruijn-graph-construction/exists-confusable-of-interleaved.md)
- [Below the critical read length an interleaved pair makes two sequences equally likely](../bidirected-de-bruijn-graph-construction/exists-read-likelihood-eq-of-interleaved.md)
- The posterior-probability lower bound in arXiv:1203.6233 Section 2.2, “Proof of Theorem 1, Part 1.”
- [Complete-coverage read-count asymptotics](complete-coverage-read-count-asymptotics.md)
- The coverage lower bound in arXiv:1203.6233 Section 2.3, “Coverage-limited regime.”
- [Greedy overlap-assembly algorithm](greedy-overlap-assembly-algorithm.md)
- The identical-substring estimate identified as Lemma 12 and the greedy-success analysis in arXiv:1203.6233 Section 2.3 and Appendix A.

## Expansion

1. Extending disjoint length-$L$ interleaved repeats in [Interleaved repeats below the shotgun read-length threshold](interleaved-repeats-below-shotgun-threshold.md) to maximal interleaved repeats so [the confusable-partner](../bidirected-de-bruijn-graph-construction/exists-confusable-of-interleaved.md) and [equal-likelihood](../bidirected-de-bruijn-graph-construction/exists-read-likelihood-eq-of-interleaved.md) lemmas apply directly.
2. The proof of the identical-substring lemma identified as Lemma 12.
3. The proof of success of the greedy algorithm in Section 2.3 and Appendix A (including how its final linear contig yields the circular estimate $\hat s$).
4. The degenerate zero-entropy case $H_2(p)=0$ (and $H_2(Q)=0$ in the [Markov threshold theorem](markov-shotgun-assembly-threshold.md)).

## Sources

- A. S. Motahari, G. Bresler and D. N. C. Tse, *Information theory of DNA shotgun sequencing*, IEEE Transactions on Information Theory 59 (2013), 6273–6289. <https://doi.org/10.1109/TIT.2013.2270273>
- Open copy: arXiv:1203.6233, Section 2, “I.i.d. DNA Model,” Section 2.1, “Formulation and Result,” Theorem 1. <https://arxiv.org/abs/1203.6233>
