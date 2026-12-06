# Bernoulli representation of the number of blocks of the Chinese restaurant process

Fix $\theta > 0$. The Chinese restaurant process with parameter $\theta$ builds a random partition $\Pi_n$ of
$[n] = \{1, \dots, n\}$ for every $n \ge 1$: $\Pi_1$ is the trivial partition $\{\{1\}\}$, and, given $\Pi_n$, the
restriction of $\Pi_{n+1}$ to $[n]$ is $\Pi_n$, while $n + 1$ starts a new block with probability $\theta/(n + \theta)$
and is assigned to each block of $\Pi_n$ of size $m$ with probability $m/(n + \theta)$. For $i \ge 1$ let $I_i$ be the
indicator that customer $i$, the element $i$, opens a new block, and let $K_n$ be the number of blocks of $\Pi_n$.
Then, for every $n \ge 1$,

$$K_n = \sum_{i=1}^n I_i,$$

and the random variables $I_1, I_2, \dots$ are independent, with

$$\mathbb P(I_i = 1) = \frac{\theta}{\theta + i - 1}.$$

## Proof sketch

Derived here; the sources state the representation without proof. Since $\Pi_1 = \{\{1\}\}$, $I_1 = 1$, in agreement
with $\theta/(\theta + 0) = 1$; and $K_{n+1} = K_n + I_{n+1}$, since $\Pi_{n+1}$ restricts to $\Pi_n$ and $n + 1$
either opens one new block or joins an existing one. For independence, $\Pi_n$ determines $\Pi_1, \dots, \Pi_{n-1}$
by restriction, hence $I_1, \dots, I_n$, and given $\Pi_n$ the event $I_{n+1} = 1$ has probability
$\theta/(n + \theta)$, which does not depend on $\Pi_n$. So
$\mathbb P(I_1 = e_1, \dots, I_{n+1} = e_{n+1}) = \mathbb P(I_1 = e_1, \dots, I_n = e_n)\,\mathbb P(I_{n+1} = e_{n+1})$
for all $e_1, \dots, e_{n+1} \in \{0, 1\}$, and induction on $n$ gives the product formula for every finite family
of the $I_i$.

## Remarks

Berestycki defines the process by the rule (8), for $\theta > 0$; the partitions $\Pi_n$ are consistent and define a
random partition $\Pi$ of the positive integers with $\Pi|_{[n]} = \Pi_n$ for all $n \ge 1$, which by his
Theorem 1.5 is the Poisson–Dirichlet random partition with parameters $(0, \theta)$. He states the representation in
the proof of his Theorem 2.10, and his Theorem 1.6, Ewens' sampling formula, gives the law of $\Pi_n$:
$\mathbb P(\Pi_n = \pi) = \frac{\theta^k}{(\theta) \cdots (\theta + n - 1)} \prod_{i=1}^k (n_i - 1)!$ for every
partition $\pi$ of $[n]$ with block sizes $n_1, \dots, n_k$.

Durrett states the representation, as (1.8), for Hoppe's urn, in which a black ball of mass $\theta$ and colored
balls of mass $1$ are drawn with probabilities proportional to their masses, a drawn colored ball is returned with
another of its color, and the drawn black ball is returned with a ball of a new color: with $\eta_i = 1$ if the
$i$th ball added to the urn is of a new type and $\eta_i = 0$ otherwise, $K_n = \eta_1 + \dots + \eta_n$ and
$\eta_1, \dots, \eta_n$ are independent with $P(\eta_i = 1) = \theta/(\theta + i - 1)$. There $K_n$ is the number of
different alleles found in a sample of size $n$ under the infinite alleles model, whose genealogy, the coalescent
with killing, can be simulated by running Hoppe's urn (his Theorem 1.9), and the representation is the first step of
the proof of his Theorem 1.10. Following Joyce and Tavaré (1987), whom he credits with this bookkeeping, he numbers the
balls in the order in which they enter the urn and records the urn as a permutation in cycle notation, in which a new
color starts a new cycle and a ball whose color was determined by choosing ball $j$ is inserted to the left of $j$; he
notes, citing Aldous (1985), that this scheme is also known as the Chinese restaurant process, in which the $n$th
person sits at a new table with probability $\theta/(\theta + n - 1)$ and to the left of each
$1 \le j \le n - 1$ with probability $1/(\theta + n - 1)$, the cycles being the tables. From the law of that
permutation, his Theorem 1.12, he obtains the law of the number $K_n$ of alleles in a sample of size $n$, (1.13):
$P_\theta(K_n = k) = \frac{\theta^k}{\theta_{(n)}} \cdot |S_n^k|$, where $\theta_{(n)} = \theta(\theta + 1) \cdots
(\theta + n - 1)$ and $|S_n^k|$, a Stirling number of the first kind, is the number of permutations of
$\{1, \dots, n\}$ with exactly $k$ cycles.

## Expansion

The following are derived here, not stated in the sources.

- Summing, over the $m$ persons at a table of Durrett's restaurant, the probabilities $1/(\theta + n - 1)$ of sitting
  to the left of each of them gives probability $m/(\theta + n - 1)$ that the $n$th person joins that table. So the
  partition of the first $n$ persons, or balls, into tables, or colors, is built by the rule of the statement, and
  Durrett's $\eta_i$ and $K_n$ have the joint law of the $I_i$ and the $K_n$ here.
- With the customers relabelled $0, \dots, n - 1$, each step of the process is
  [one step of the Chinese restaurant process](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/crp-step.md),
  so $\Pi_n$ has the law $\mathrm{CRP}_n$ of the
  [Chinese restaurant process](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/crp.md). Hence the
  number of blocks of a partition with law $\mathrm{CRP}_n$ has the law of $\sum_{i=1}^n I_i$; its mean
  $\sum_{i=1}^n \theta/(\theta + i - 1)$ is the sum $\sum_{i=0}^{n-1} \theta/(\theta + i)$ of the
  [expected number of tables](sum-crp-to-real-mul-card-parts.md), and the block sizes of such a partition follow the
  Ewens sampling formula by
  [the Ewens sampling formula for the Chinese restaurant process](crp-map-block-sizes.md).
- The generating-function route to Durrett's (1.13): $\mathbb E\, x^{K_n} = \prod_{i=1}^n
  \frac{\theta x + i - 1}{\theta + i - 1} = \frac{\theta x (\theta x + 1) \cdots (\theta x + n - 1)}{\theta
  (\theta + 1) \cdots (\theta + n - 1)}$, and expanding the rising factorial in the unsigned Stirling numbers of the
  first kind $|s(n, k)| = |S_n^k|$ gives $\mathbb P(K_n = k) = |s(n, k)|\, \theta^k / (\theta (\theta + 1) \cdots
  (\theta + n - 1))$, the [law of the number of alleles](../../../detecting-selection/ewens-watterson-test/num-alleles-prob-eq.md).

## Sources

- N. Berestycki, *Recent progress in coalescent theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática
  (2009), read in arXiv:0909.3985v1, <https://arxiv.org/abs/0909.3985>, with the section, theorem, equation and page
  numbers of that version: Section 1.3.1, the Chinese restaurant process (8) and Theorem 1.5, pp. 16–17, and
  Theorem 1.6, p. 19; Section 2.3.3, the proof of Theorem 2.10, pp. 58–59 ("let $I_i$ be the indicator random
  variable that customer $i$ opens a new block. Then $K_n = \sum_{i=1}^n I_i$ and the random variables $I_i$ are
  independent").
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008),
  <https://doi.org/10.1007/978-0-387-78168-6>, read in the copy of the second edition on the author's web page,
  <https://www.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf>, with its page numbers: Section 1.3.1, Hoppe's urn and
  Theorem 1.9, p. 16; the proof of Theorem 1.10, (1.8), p. 17; Section 1.3.2, pp. 20–22, Joyce and Tavaré's
  bookkeeping and the Chinese restaurant process, pp. 20–21, Theorem 1.12, p. 21, and (1.13), p. 22.
