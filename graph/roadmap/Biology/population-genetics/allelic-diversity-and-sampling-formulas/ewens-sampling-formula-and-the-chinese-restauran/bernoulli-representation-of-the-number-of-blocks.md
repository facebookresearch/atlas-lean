# Bernoulli representation of the number of blocks of the Chinese restaurant process

Fix $\theta > 0$. The Chinese restaurant process with parameter $\theta$ builds a random partition $\Pi_n$ of
$[n] = \{1, \dots, n\}$ for every $n \ge 1$: $\Pi_1$ is the trivial partition $\{\{1\}\}$, and, given $\Pi_n$, the
restriction of $\Pi_{n+1}$ to $[n]$ is $\Pi_n$, while $n + 1$ starts a new block with probability
$\theta/(n + \theta)$ and is assigned to each block of $\Pi_n$ of size $m$ with probability $m/(n + \theta)$. With the
customers $1, \dots, n + 1$ relabelled $0, \dots, n$, each such step is
[one step of the Chinese restaurant process](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/crp-step.md)
from $\Pi_n$, and $\Pi_n$ has the law $\mathrm{CRP}_n$ of the
[Chinese restaurant process](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/crp.md). For $i \ge 1$
let $I_i$ be the indicator that customer $i$, the element $i$, opens a new block, and let $K_n$ be the number of
blocks of $\Pi_n$. Then, for every $n \ge 1$,

$$K_n = \sum_{i=1}^n I_i,$$

and the random variables $I_1, I_2, \dots$ are independent, with

$$\mathbb P(I_i = 1) = \frac{\theta}{\theta + i - 1}.$$

## Depends on

- [Chinese restaurant process](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/crp.md)
- [One step of the Chinese restaurant process](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/crp-step.md)

## Remarks

The source's claims beyond the statement above.
Berestycki defines the process by the rule (8), for $\theta > 0$; the partitions $\Pi_n$ are consistent and define a
random partition $\Pi$ of the positive integers with $\Pi|_{[n]} = \Pi_n$ for all $n \ge 1$, which by his
Theorem 1.5 is the Poisson–Dirichlet random partition with parameters $(0, \theta)$. He states the representation in
the proof of his Theorem 2.10, and his Theorem 1.6, Ewens' sampling formula, gives the law of $\Pi_n$:
$\mathbb P(\Pi_n = \pi) = \frac{\theta^k}{(\theta) \cdots (\theta + n - 1)} \prod_{i=1}^k (n_i - 1)!$ for every
partition $\pi$ of $[n]$ with block sizes $n_1, \dots, n_k$.

Durrett states the representation as (1.8) for Hoppe's urn. The urn starts with a single black ball, and every draw
chooses a ball with probability proportional to its weight, the black ball weighing $\theta$ and every colored ball
$1$. After each draw the drawn ball is replaced and one ball is added: of the drawn ball's color if that ball was
colored, and of a brand-new color if it was the black ball. Write $\eta_i$ for the indicator of the event that a new
color appears with the $i$th addition to the urn; then (1.8) gives $K_n = \eta_1 + \dots + \eta_n$, with
$\eta_1, \dots, \eta_n$ independent and $P(\eta_i = 1) = \theta/(\theta + i - 1)$. In his setting, $n$ genes are
sampled under the infinite alleles model and $K_n$ is the number of allelic types among them. By his Theorem 1.9,
drawing from Hoppe's urn yields a realization of the genealogy of the sample, which is the coalescent with killing,
and (1.8) opens his proof of Theorem 1.10. Crediting Joyce and Tavaré (1987), he gives the $k$th ball to enter the urn the label $k$
and encodes each state of the urn by a permutation in cycle form: a ball added after a draw of the black ball forms a
cycle of its own, and a ball added after a draw of ball $j$ is written immediately before $j$ in the cycle of $j$.
With a reference to Aldous (1985), he identifies this scheme with the Chinese restaurant process, in which each cycle
is read as a table: customer $n$ has $n$ options, a fresh table with weight $\theta$ or the seat just left of one of
the customers $1, \dots, n - 1$, each with weight $1$, so their probabilities are $\theta/(\theta + n - 1)$ and
$1/(\theta + n - 1)$. Theorem 1.12 gives the law of the permutation, and from it he derives the distribution of
$K_n$, (1.13): $P_\theta(K_n = k) = \frac{\theta^k}{\theta_{(n)}} \cdot |S_n^k|$, where
$\theta_{(n)} = \theta(\theta + 1) \cdots (\theta + n - 1)$ and $|S_n^k|$, a Stirling number of the first kind, is
the number of permutations of $\{1, \dots, n\}$ with exactly $k$ cycles.

## Background

- [Law of the number of alleles](../../../detecting-selection/ewens-watterson-test/num-alleles-prob-eq.md)
- [Law](law.md), the law of the path of the Ewens–Pitman urn, for $\alpha = 0$

## Sources

- N. Berestycki, *Recent progress in coalescent theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática
  (2009), read in arXiv:0909.3985v1, <https://arxiv.org/abs/0909.3985>, with the section, theorem, equation and page
  numbers of that version: Section 1.3.1, the Chinese restaurant process (8) and Theorem 1.5, pp. 16–17, and
  Theorem 1.6, p. 19; Section 2.3.3, the proof of Theorem 2.10, pp. 58–59.
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008),
  <https://doi.org/10.1007/978-0-387-78168-6>, read in the copy of the second edition on the author's web page,
  <https://www.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf>, with its page numbers: Section 1.3.1, Hoppe's urn and
  Theorem 1.9, p. 16; the proof of Theorem 1.10, (1.8), p. 17; Section 1.3.2, pp. 20–22, Joyce and Tavaré's
  bookkeeping and the Chinese restaurant process, pp. 20–21, Theorem 1.12, p. 21, and (1.13), p. 22.
