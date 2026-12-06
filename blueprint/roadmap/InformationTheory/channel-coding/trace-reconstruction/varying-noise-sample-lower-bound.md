# The superpolynomial-sample question with varying deletion probability

For $0<q<1$, a *trace* of a word $x\in\{0,1\}^n$ is obtained by deleting each bit of $x$ independently with probability $q$ and concatenating the remaining bits. For $n\ge1$ and $0<s\le1$, let $M(n,q,s)$ be the least nonnegative integer $m$ for which some randomized estimator, given $n$, $q$ and $m$ independent traces of $x$, returns $x$ with probability at least $s$ for every $x\in\{0,1\}^n$, and $M(n,q,s)=+\infty$ if there is no such $m$.

The *superpolynomial-sample question with varying deletion probability* asks whether, for every $s\in(0,1]$ and every sequence $(n_k,q_k)$ with $n_k\to\infty$, $0<q_k<1$ and $q_k^3\log n_k\to\infty$, $M(n_k,q_k,s)/n_k^C\to\infty$ for every $C>0$.

## Remarks

**The setting.** The sequences of deletion probabilities and the success level are those of an unrefereed preprint by OpenAI, which writes: "For $s \in (0, 1]$, let $T_{q,s}(n)$ be the least nonnegative integer $m$ for which an estimator, given $n$, $q$ and $m$ independent complete traces, recovers every $x \in \{0,1\}^n$ with probability at least $s$. The estimator may be randomized and its computation is unrestricted. If no finite $m$ suffices, set $T_{q,s}(n) = +\infty$." (Section 1).

**Known bounds.** Chase: "We improve the lower bound on worst case trace reconstruction from $\Omega\left(\frac{n^{5/4}}{\sqrt{\log n}}\right)$ to $\Omega\left(\frac{n^{3/2}}{\log^{7} n}\right)$." (Abstract). Holden and Lyons: "For all $q\in(0,1)$, there is a constant $c>0$ such that for all $\varepsilon\in(0,1/2)$ and $n\geq 2$, at least $T_{n}:=\lceil c\log(1/\varepsilon)n^{5/4}/\sqrt{\log n}\,\rceil$ traces are required to distinguish between ${\bf x}_{n}$ and ${\bf y}_{n}$ with probability at least $1-\varepsilon$." (Theorem 1.1), for two explicit words ${\bf x}_n\ne{\bf y}_n$ of length $4n$. Both bounds are for a fixed deletion probability (Chase's Theorem 1 begins "Fix $q, \delta \in (0,1)$"), and both are polynomial in $n$.

**Unrefereed claim.** OpenAI's preprint states: "Fix $s \in (0, 1]$ and $0 < c < 1/(4 \log 2)$. Along every sequence of instances $(n, q)$ with $n \to \infty$, $q \in (0, 1)$, and $q^3 \log n \to \infty$, $T_{q,s}(n) \ge n^{c\log(q^3 \log n)}$ eventually. All logarithms are natural." (Theorem 1.1).

## Depends on

- [Binary deletion experiment and trace sample budgets](deletion-experiment.md)

## Related topics

- [The polynomial-sample question for trace reconstruction](superpolynomial-sample-complexity.md)
- [The one-trace closeness question for trace reconstruction](one-trace-superpolynomial-closeness.md)

## Sources

- Zachary Chase, "New lower bounds for trace reconstruction", *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques* 57(2) (2021), 627–643, <https://doi.org/10.1214/20-AIHP1089>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1905.03031v2.
- Zachary Chase, "New lower bounds for trace reconstruction", preprint arXiv:1905.03031v2 (2020), Abstract and Theorem 1, <https://arxiv.org/abs/1905.03031>.
- Nina Holden, Russell Lyons, "Lower bounds for trace reconstruction", *Annals of Applied Probability* 30(2) (2020), 503–525, <https://doi.org/10.1214/19-AAP1506>, with its erratum, which corrects the proof of Lemma 3.1, <https://doi.org/10.1214/22-AAP1827>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1808.02336v2.
- Nina Holden, Russell Lyons, "Lower bounds for trace reconstruction", preprint arXiv:1808.02336v2 (2019), Section 1 and Theorem 1.1, <https://arxiv.org/abs/1808.02336>.
- OpenAI, "Quantitative lower bounds for trace reconstruction", preprint (24 September 2026), Section 1 and Theorem 1.1, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/quantitative-lower-bounds-for-trace-reconstruction-September-24-2026/paper.pdf>. The source is an unrefereed preprint.
