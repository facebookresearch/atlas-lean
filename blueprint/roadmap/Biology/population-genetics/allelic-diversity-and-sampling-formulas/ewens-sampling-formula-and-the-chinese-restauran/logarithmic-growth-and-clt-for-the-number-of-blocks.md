# Logarithmic growth and central limit theorem for the number of blocks of the Chinese restaurant process

Fix $\theta > 0$, and let $K_n$ be the number of blocks of the partition $\Pi_n$ of $\{1, \dots, n\}$ built by the
[Chinese restaurant process with parameter $\theta$](bernoulli-representation-of-the-number-of-blocks.md). As
$n \to \infty$,

$$\mathbb E K_n \sim \theta \log n \qquad \text{and} \qquad \operatorname{Var} K_n \sim \theta \log n,$$

where $a_n \sim b_n$ means that $a_n / b_n \to 1$ and $\log$ is the natural logarithm;

$$\frac{K_n}{\log n} \longrightarrow \theta \quad \text{almost surely}, \qquad
\frac{K_n - \theta \log n}{\sqrt{\theta \log n}} \longrightarrow_d \mathcal N(0, 1);$$

and, if $\chi$ has the standard normal distribution, then for every real $x$

$$\mathbb P\left(\frac{K_n - \mathbb E K_n}{\sqrt{\operatorname{Var} K_n}} \le x\right) \to \mathbb P(\chi \le x).$$

## Depends on

- [Bernoulli representation of the number of blocks of the Chinese restaurant process](bernoulli-representation-of-the-number-of-blocks.md)

## Proof depends on

- [Chebyshev's inequality](../../../../Probability/moments/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [First Borel–Cantelli lemma for outer measures](../../../../Probability/foundations/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Lindeberg–Feller central limit theorem](../../../../Probability/central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)
- [Slutsky's theorem (product form)](../../../../Probability/statistical-estimation/asymptotic-normality-of-maximum-likelihood/mul-of-tendsto-in-measure-const.md)

## Proof sketch

The sources' proofs both start from the representation $K_n = \sum_{i=1}^n I_i$ with independent $I_i$ and
$\mathbb P(I_i = 1) = \theta/(\theta + i - 1)$. Durrett obtains $\mathbb E K_n = \sum_{i=1}^n \theta/(\theta + i - 1)$,
(1.9), and, viewing the sum as a Riemann sum, $\sum_{i=1}^n 1/(\theta + i - 1) \sim \int_\theta^{n+\theta} dx/x
= \log(n + \theta) - \log\theta \sim \log n$, (1.10). Then
$\operatorname{Var} K_n = \sum_{i=2}^n \theta (i - 1)/(\theta + i - 1)^2$, (1.11), and since
$(i - 1)/(\theta + i - 1) \to 1$, $\operatorname{Var} K_n \sim \sum_{i=2}^n \theta/(\theta + i - 1) \sim \theta\log n$.
The central limit theorem then follows from the triangular array form of the central limit theorem, since the
indicators are independent.

Berestycki notes $\operatorname{Var}(K_n) \le \mathbb E(K_n)$ and chooses a subsequence $n_k$ with
$k^2 \le \mathbb E(K_{n_k}) < (k + 1)^2$. Chebyshev's inequality bounds
$\mathbb P(|K_{n_k}/\log(n_k) - \theta| > \varepsilon)$ by a summable sequence, so the Borel–Cantelli lemma gives
almost sure convergence along $n_k$; since $K_n$ is nondecreasing, for $n_k \le n < n_{k+1}$,
$K_{n_k}/\log(n_{k+1}) \le K_n/\log n \le K_{n_{k+1}}/\log(n_k)$, and
$1 \le \log(n_{k+1})/\log(n_k) \le (k + 1)^2/k^2 \to 1$, which proves the almost sure limit. The convergence in
distribution follows from the Lindeberg–Feller theorem for triangular arrays of independent random variables.

## Remarks

Berestycki states the almost sure limit and the convergence in distribution as (44) and (45) of his Theorem 2.10,
for a Poisson–Dirichlet random partition $\Pi$ with parameter $\theta$, written $PD(\theta)$, and its restrictions
$\Pi_n$ to $[n]$ with $K_n$ blocks; by his Theorem 1.5 the Chinese restaurant process (8) gives such a partition, and
his proof of (44) uses that construction. Durrett states the asymptotics of the mean and the variance and the
central limit theorem as his Theorem 1.10, which he credits to Watterson (1975), for fixed $\theta$ and the number
$K_n$ of different alleles found in a sample of size $n$ under the infinite alleles model. He notes that the
asymptotic standard deviation of $K_n/\log n$ is of order $1/\sqrt{\log n}$ (p. 18). His proof writes
$K_n = \eta_1 + \dots + \eta_n$, where $\eta_i = 1$ if the $i$th ball added to Hoppe's urn is of a new type, (1.8),
and he identifies that urn, with its balls numbered in the order in which they enter it, with the Chinese
restaurant process, in which the $n$th person sits at a new table with probability $\theta/(\theta + n - 1)$
(Section 1.3.2, p. 21).

## Expansion

The following are derived here, not stated in the sources.

- The normalized quantities are defined for $n \ge 2$: $\log n > 0$, and $\operatorname{Var} K_n \ge
  \operatorname{Var} I_2 = \theta/(\theta + 1)^2 > 0$, while $K_1 = 1$.
- Both asymptotics hold with a bounded error: $\mathbb E K_n = \theta \log n + O(1)$ and
  $\operatorname{Var} K_n = \theta \log n + O(1)$. For $i \ge 2$,
  $\int_{\theta + i - 1}^{\theta + i} dx/x \le 1/(\theta + i - 1) \le \int_{\theta + i - 2}^{\theta + i - 1} dx/x$, so
  $\log\frac{\theta + n}{\theta + 1} \le \sum_{i=1}^n \frac{1}{\theta + i - 1} - \frac1\theta
  \le \log\frac{\theta + n - 1}{\theta}$, and $\mathbb E K_n - \theta\log n$ is bounded. Since
  $\operatorname{Var} I_i = p_i - p_i^2$ with $p_i = \theta/(\theta + i - 1)$,
  $\mathbb E K_n - \operatorname{Var} K_n = \sum_{i=1}^n p_i^2 \le 1 + \sum_{i \ge 2} \theta^2/(i - 1)^2
  = 1 + \theta^2\pi^2/6$.
- The two normalizations give the same limit:
  $\frac{K_n - \theta\log n}{\sqrt{\theta\log n}} = \frac{K_n - \mathbb E K_n}{\sqrt{\operatorname{Var} K_n}}
  \sqrt{\frac{\operatorname{Var} K_n}{\theta\log n}} + \frac{\mathbb E K_n - \theta\log n}{\sqrt{\theta\log n}}$,
  where the square root tends to $1$ and, by the previous item, the last term tends to $0$; Slutsky's theorem
  then carries either convergence in distribution to the other.
- The Lindeberg condition holds trivially: for $n \ge 2$ put $s_n^2 = \operatorname{Var} K_n$ and
  $X_{n,k} = (I_{k+1} - \mathbb E I_{k+1})/s_n$ for $0 \le k < n$, and $X_{1,0} = 0$. Each row consists of
  independent centered variables, its variances sum to $1$ for $n \ge 2$, and $|X_{n,k}| \le 1/s_n \to 0$, so for
  every $\varepsilon > 0$ the truncated second moments $\mathbb E[X_{n,k}^2; |X_{n,k}| > \varepsilon]$ all vanish
  once $s_n > 1/\varepsilon$.
- Summing over the persons at each table of Durrett's restaurant, as in the expansion of the
  [Bernoulli representation](bernoulli-representation-of-the-number-of-blocks.md), his $K_n$ has the law of the
  $K_n$ here, so his statements, which concern laws only, apply to it.
- The almost sure limit concerns the joint law of the nested partitions $(\Pi_n)$, not only their laws
  $\mathrm{CRP}_n$.

## Sources

- N. Berestycki, *Recent progress in coalescent theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática
  (2009), read in arXiv:0909.3985v1, <https://arxiv.org/abs/0909.3985>, with the section, theorem, equation and page
  numbers of that version: Section 1.3.1, the Chinese restaurant process (8) and Theorem 1.5, pp. 16–17;
  Section 2.3.3, Theorem 2.10, (44) and (45), and its proof, pp. 58–59.
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008),
  <https://doi.org/10.1007/978-0-387-78168-6>, read in the copy of the second edition on the author's web page,
  <https://www.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf>, with its page numbers: Section 1.3.1, Theorem 1.10 and its
  proof, (1.8)–(1.11), pp. 17–18; Section 1.3.2, the Chinese restaurant process, p. 21.
