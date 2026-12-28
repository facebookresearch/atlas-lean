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

- [Chebyshev's inequality](../../../../Probability/moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [First Borel–Cantelli lemma for outer measures](../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Lindeberg–Feller central limit theorem](../../../../Probability/central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)
- [Slutsky's theorem (sum form)](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/add-of-tendsto-in-measure-const.md)

## Proof sketch

The sources' own proofs. Both start from the
[Bernoulli representation](bernoulli-representation-of-the-number-of-blocks.md) of $K_n$ as a sum of independent
indicators with success probabilities $\theta/(\theta + i - 1)$. Durrett obtains
$\mathbb E K_n = \sum_{i=1}^n \theta/(\theta + i - 1)$, (1.9), and, viewing the sum as a Riemann sum,
$\sum_{i=1}^n 1/(\theta + i - 1) \sim \int_\theta^{n+\theta} dx/x = \log(n + \theta) - \log\theta \sim \log n$,
(1.10); for $\theta = 1$, his remark after Theorem 1.22 (Section 1.4.1, p. 33) adds that, with
$h_n = \sum_{i=1}^{n-1} 1/i$, the difference $h_n - \log n$ is increasing in $n$ and tends to Euler's constant.
Then $\operatorname{Var} K_n = \sum_{i=2}^n \theta (i - 1)/(\theta + i - 1)^2$, (1.11), and since
$(i - 1)/(\theta + i - 1) \to 1$,
$\operatorname{Var} K_n \sim \sum_{i=2}^n \theta/(\theta + i - 1) \sim \theta\log n$. As the indicators are
independent, he concludes with the central limit theorem for triangular arrays, which gives the standard normal limit
of $(K_n - \mathbb E K_n)/\sqrt{\operatorname{Var} K_n}$.

Berestycki notes $\operatorname{Var}(K_n) \le \mathbb E(K_n)$ and chooses a subsequence $n_k$ with
$k^2 \le \mathbb E(K_{n_k}) < (k + 1)^2$. Chebyshev's inequality bounds
$\mathbb P(|K_{n_k}/\log(n_k) - \theta| > \varepsilon)$ by a summable sequence, so the Borel–Cantelli lemma gives
almost sure convergence along $n_k$; since $K_n$ is nondecreasing, for $n_k \le n < n_{k+1}$,
$K_{n_k}/\log(n_{k+1}) \le K_n/\log n \le K_{n_{k+1}}/\log(n_k)$, and $\log(n_{k+1})/\log(n_k) \to 1$, which proves
the almost sure limit. The convergence in distribution follows from the Lindeberg–Feller theorem for triangular arrays
of independent random variables.

## Remarks

The source's claims beyond the statement above.
Berestycki states the almost sure limit and the convergence in distribution as (44) and (45) of his Theorem 2.10,
for a Poisson–Dirichlet random partition $\Pi$ with parameter $\theta$, written $PD(\theta)$, and its restrictions
$\Pi_n$ to $[n]$ with $K_n$ blocks; by his Theorem 1.5 the Chinese restaurant process (8) gives such a partition, and
his proof of (44) uses that construction. Durrett states the asymptotics of the mean and the variance and the
central limit theorem as his Theorem 1.10, which he credits to Watterson (1975), for fixed $\theta$, where $K_n$ is
how many allelic types occur among $n$ genes sampled under the infinite alleles model. On p. 18 he notes that the
standard deviation of $K_n/\log n$ goes to $0$ at the rate $1/\sqrt{\log n}$. His proof starts from (1.8),
$K_n = \eta_1 + \dots + \eta_n$, where $\eta_i$ is the indicator that the $i$th addition to Hoppe's urn brings a new
color, and, labeling the balls by order of arrival, he matches the urn with the Chinese restaurant process, where the
$n$th arrival begins a table of its own with probability $\theta/(\theta + n - 1)$ (Section 1.3.2, p. 21).

## Sources

- N. Berestycki, *Recent progress in coalescent theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática
  (2009), read in arXiv:0909.3985v1, <https://arxiv.org/abs/0909.3985>, with the section, theorem, equation and page
  numbers of that version: Section 1.3.1, the Chinese restaurant process (8) and Theorem 1.5, pp. 16–17;
  Section 2.3.3, Theorem 2.10, (44) and (45), and its proof, pp. 58–59.
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008),
  <https://doi.org/10.1007/978-0-387-78168-6>, read in the copy of the second edition on the author's web page,
  <https://www.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf>, with its page numbers: Section 1.3.1, Theorem 1.10 and its
  proof, (1.8)–(1.11), pp. 17–18; Section 1.3.2, the Chinese restaurant process, p. 21; Section 1.4.1, the remark
  after Theorem 1.22 on the derivation of (1.10), p. 33.
