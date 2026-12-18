# Learning topic models — going beyond SVD

Arora, Ge and Moitra showed that topic models in which every topic has an anchor word can be learned in polynomial time from polynomially many short documents, even with arbitrary correlations between topics.

**Theorem (Arora–Ge–Moitra, 2012).** In a topic model with vocabulary size $n$ and $r$ topics, a topic matrix $A \in \mathbb{R}_{\ge 0}^{n \times r}$ has columns that are distributions over words; each document draws a topic-proportion vector $w \in \Delta_r$ from a distribution $\mathcal{T}$ with second-moment matrix $R = \mathbb{E}[ww^{\mathsf T}]$ and then draws $N \ge 2$ words i.i.d. from $Aw$. Assume $A$ is $p$-separable: for every topic $j$ there is an anchor word $i$ with $A_{ij} \ge p$ and $A_{ij'} = 0$ for $j' \ne j$; and assume $R$ is nonsingular with smallest singular value $\gamma > 0$. There is an algorithm that, given $\varepsilon, \delta \in (0, 1)$ and $m$ documents with $m = \mathrm{poly}(n, r, 1/p, 1/\gamma, 1/\varepsilon, \log(1/\delta))$, outputs with probability $1 - \delta$ a matrix $\hat A$ with $\|\hat A - A\|_1 \le \varepsilon$ entrywise-summed after a permutation of columns, and an estimate of $R$, in polynomial time.

## Expansion

The word–word co-occurrence matrix $Q = ARA^{\mathsf T}$ can be estimated from pairs of distinct words in documents. Separability of $A$ makes $Q$ admit a separable nonnegative factorization: the rows of $Q$ corresponding to anchor words are, after normalization, the extreme points of the convex hull of all normalized rows, and every other normalized row is a convex combination of them with coefficients given by the posterior topic distribution of that word. The algorithm finds the anchor words robustly (by the separable NMF algorithm of Arora, Ge, Kannan and Moitra), expresses each word's row as a convex combination of anchor rows by solving small convex programs, and recovers $A$ by Bayes' rule; nonsingularity of $R$ keeps the anchor rows linearly independent and the recovery stable.

Key unstated prerequisites needed before this node is ready for formalization:

- The word co-occurrence matrix $ARA^{\mathsf T}$ and its estimation from short documents.
- Separable nonnegative matrix factorization and robust identification of anchor words.
- Recovering the topic matrix by Bayes' rule from convex-combination coefficients.

## Depends on

- [Karush–Kuhn–Tucker point of nonnegative matrix factorization](../non-negative-matrix-factorization/is-kktpoint.md)

## Proof depends on

- [Karush–Kuhn–Tucker point of nonnegative matrix factorization](../non-negative-matrix-factorization/is-kktpoint.md)
- [Computing a nonnegative matrix factorization — provably](provable-nonnegative-matrix-factorization.md)

## Sources

- S. Arora, R. Ge and A. Moitra, "Learning topic models—going beyond SVD", Proceedings of the 53rd IEEE Symposium on Foundations of Computer Science (FOCS 2012), 1–10, [doi:10.1109/FOCS.2012.49](https://doi.org/10.1109/FOCS.2012.49) (main theorem on learning separable topic models).
