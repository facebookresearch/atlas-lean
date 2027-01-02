# Good-word decomposition of the PWM p-value

Let $M$ be a real position weight matrix with $m \ge 0$ columns over a finite nonempty alphabet $\Sigma$. Draw the letters of a word $U\in\Sigma^m$ independently with the same probabilities $p(x) \ge 0$, where $\sum_{x\in\Sigma}p(x)=1$.

For $0\le i\le m$, write $S_i(u)$ for the [score](../position-weight-matrices/score.md) of the first $i$ letters of a word $u$ and $W_i$ for the [worst score](worst.md) on the remaining columns:

$$
S_i(u)=\sum_{k=1}^i M(k,u_k),\qquad W_i=\sum_{k=i+1}^m\min_{x\in\Sigma} M(k,x).
$$

Empty sums are zero. Let $A_i$ be the set of [attainable scores](attainable.md) $S_i(u)$ for $u\in\Sigma^i$, including scores of probability zero. Write $Q_i(s)=\Pr[S_i(U)=s]$ for the [mass](score-mass.md) of all prefixes tied at score $s$ (see also the [integer score distribution](../position-weight-matrices/score-dist.md)).

Fix a real threshold $\alpha>W_0$. A prefix $u$ of length $1\le i\le m$ is [good](is-good.md) exactly when its last letter $x$ and the preceding score $s=S_{i-1}(u)$ satisfy the two [crossing conditions](crosses.md):

$$
s<\alpha-W_{i-1},\qquad s+M(i,x)\ge\alpha-W_i.
$$

The PWM p-value is the sum of the [crossing masses](crossing-mass.md) over all columns:

$$
\Pr[S_m(U)\ge\alpha]
=\sum_{i=1}^m\sum_{x\in\Sigma}
\sum_{\substack{s\in A_{i-1}\\ s<\alpha-W_{i-1}\\ s+M(i,x)\ge\alpha-W_i}}
Q_{i-1}(s)\,p(x).
$$

For $m=0$ the hypothesis is $\alpha>0$ and both sides are zero.

## Remarks

The source's claims beyond the statement above.

- **Good prefixes (Lemmas 3–4).** Every full extension of a good prefix scores at least $\alpha$. The source states Lemma 4 without any threshold assumption: every full word scoring at least $\alpha$ has exactly one good prefix (not read; unverified).
- **Useful scores (Lemma 2).** For a real interval $[a,b]$ with $a\le b$, let $B_i$ be the [best score](best.md) on the remaining columns, the sum of their maxima. If $S_m(u)\in[a,b]$, then $S_i(u)\in[a-B_i,b-W_i]$ for every $0\le i\le m$ (not read; unverified).
- **Column order (Lemmas 6–7).** Permuting the columns preserves the distribution of the full score. Ordering them by non-increasing [spread](spread.md) (maximum minus minimum) minimizes the [sum of the widths](total-range-width.md) of the intervals $[a-B_i,b-W_i]$ for $1\le i\le m$ over all column permutations (not read; unverified).

## Sources

- H. Touzet and J.-S. Varré, "Efficient and accurate P-value computation for Position Weight Matrices", Algorithms for Molecular Biology 2 (2007) 15. <https://doi.org/10.1186/1748-7188-2-15>, PMCID PMC2238751. Definitions 1–2, Lemmas 2–7.
