# Geometric median-of-means estimator

The geometric median-of-means estimator extends univariate median-of-means to $\mathbb{R}^d$ by taking the Fermat–Weber geometric median (minimizer of the sum of Euclidean distances) of $k$ disjoint block means.

Let $d \ge 1$, $n \ge 1$, and $1 \le k \le n$ be integers, and set $m = \lfloor n / k \rfloor \ge 1$. Partition the first $k m$ observations of a sample $X_1, \dots, X_n \in \mathbb{R}^d$ into $k$ disjoint blocks $G_1, \dots, G_k$ of size $m$, and let $\hat{\mu}_j = \frac{1}{m} \sum_{i \in G_j} X_i \in \mathbb{R}^d$ be the $j$-th block mean.

The page assumes that the last $n - km$ observations are left out when $k$ does not divide $n$, as in Minsker (Section 4.1, $k$ groups of size $\lfloor n/k \rfloor$ each); Lugosi and Mendelson (Section 3.2) assume $km = n$.

The **geometric median-of-means estimator** is defined as a minimizer of the convex objective

$$
\hat{\mu}_{\mathrm{GMoM}}(X_1, \dots, X_n; k) \in \arg\min_{x \in \mathbb{R}^d} \sum_{j=1}^k \|\hat{\mu}_j - x\|_2.
$$

Because $x \mapsto \sum_{j=1}^k \|\hat{\mu}_j - x\|_2$ is continuous, convex, and coercive on $\mathbb{R}^d$, a minimizer always exists, and it is unique whenever the block means $\hat{\mu}_1, \dots, \hat{\mu}_k$ are not collinear.

## Depends on

- [Univariate median-of-means estimator](univariate-median-of-means-estimator.md)

## Proof depends on

- [Univariate median-of-means estimator](univariate-median-of-means-estimator.md)

## Sources

- S. Minsker, *Geometric median and robust estimation in Banach spaces*, Bernoulli 21(4) (2015), 2308–2335, Section 2 and Section 4.1, Equation (4.1). <https://doi.org/10.3150/14-BEJ645>
- G. Lugosi and S. Mendelson, *Mean estimation and regression under heavy-tailed distributions: a survey*, Foundations of Computational Mathematics 19(5) (2019), 1145–1190, Section 3.2. <https://doi.org/10.1007/s10208-019-09427-x>
