# Valiant–Valiant: instance-optimal identity testing

Valiant and Valiant showed that testing whether an unknown distribution equals an explicitly given $q$ or is $\varepsilon$-far in $\ell_1$ takes $O(\max\{1/\varepsilon, \|q'\|_{2/3}/\varepsilon^2\})$ samples, where $q'$ is $q$ trimmed at radius $\varepsilon/16$, and, for $n \ge 2$ and small $\varepsilon$, $\Omega$ of the same expression with trimming radius $\varepsilon$.

**Theorem (Valiant and Valiant, 2017).** Let $q$ be a distribution on $[n]$, $n \ge 1$, and $\delta \ge 0$. Define $q_{-\max}^{-\delta} \in \mathbb{R}_{\ge 0}^{n}$ as follows: set one entry of maximum value to zero (ties broken arbitrarily); then list the remaining entries in nondecreasing order (ties broken arbitrarily) and set to zero the longest initial segment of this list whose total mass is at most $\delta$. The quantity $\|q_{-\max}^{-\delta}\|_{2/3} = \bigl(\sum_i (q_{-\max}^{-\delta})_i^{2/3}\bigr)^{3/2}$ does not depend on the tie-breaking, and it is nonincreasing in $\delta$. Distances are $\ell_1$ distances $\|p - q\|_1 = 2\, d_{\mathrm{TV}}(p, q)$. There are absolute constants $c_1, c_2, \varepsilon_0 \gt 0$ such that: (a) for every explicitly given $q$ on $[n]$ and every $\varepsilon \in (0, 1]$, the tester described below, with mean sample size $k$ equal to

$$
c_1 \max\Bigl\{\frac{1}{\varepsilon},\ \frac{\|q_{-\max}^{-\varepsilon/16}\|_{2/3}}{\varepsilon^2}\Bigr\}
$$

and a fixed budget of $2\lceil k \rceil$ samples from an unknown distribution $p$ on $[n]$, accepts with probability at least $2/3$ if $p = q$ and rejects with probability at least $2/3$ if $\|p - q\|_1 \ge \varepsilon$; (b) for every $q$ on $[n]$ with $n \ge 2$ and every $\varepsilon \in (0, \varepsilon_0]$, every tester with these guarantees uses at least $c_2 \max\bigl\{\frac{1}{\varepsilon},\ \frac{\|q_{-\max}^{-\varepsilon}\|_{2/3}}{\varepsilon^2}\bigr\}$ samples. The trimming radius is $\varepsilon/16$ in the upper bound and $\varepsilon$ in the lower bound, and the two quasinorms need not be within a constant factor of each other. For example, fix a small $\varepsilon$, spread mass $\varepsilon/2$ equally over $d$ atoms, with $d$ a multiple of $8$, and put the rest on one atom. After the maximum is removed, trimming $\varepsilon/16$ leaves $7d/8$ atoms, whereas trimming $\varepsilon$ leaves none, and the ratio of the two sample bounds grows as $\Theta(\sqrt d)$. So the result is tight if one allows a constant factor in $\varepsilon$ as well as in the number of samples. The condition $n \ge 2$ (with $\varepsilon \le \varepsilon_0 \le 1$) guarantees that some $p$ with $\|p - q\|_1 \ge \varepsilon$ exists: moving all mass to a least likely element gives distance $2(1 - \min_i q_i) \ge 1$. For $n = 1$ there is no such $p$ and accepting without samples is correct.

The tester, with $k$ samples and $X_i$ the number of samples equal to $i$: order the elements so that $q_1 \le q_2 \le \dots \le q_n$, let $s$ be the largest integer with $\sum_{i \lt s} q_i \le \varepsilon/8$, let $m$ be an index of a largest entry, and output "different" if

$$
\sum_{i \ge s,\ i \ne m} \frac{(X_i - k q_i)^2 - X_i}{q_i^{2/3}} \gt 4k\, \bigl\|q_{\ge s}^{-\max}\bigr\|_{2/3}^{1/3} \qquad \text{or} \qquad \sum_{i \lt s} X_i \gt \frac{3}{16}\, \varepsilon k,
$$

where $q_{\ge s}^{-\max}$ is the vector of the entries $q_i$ with $i \ge s$, $i \ne m$; otherwise it outputs "same". Every index in the first sum has $q_i \ge q_s \gt 0$ when that sum is nonempty, so no denominator vanishes. The statistic is analyzed on Poissonized counts, as in the authors' §3.1–3.2. Ideal process: let $Y_1, Y_2, \dots$ be an infinite i.i.d. sequence from $p$, let $K \sim \mathrm{Poi}(k)$ be independent of it, and let $X_i$ be the number of $j \le K$ with $Y_j = i$. These ideal, uncapped counts are independent with $X_i \sim \mathrm{Poi}(k p_i)$, so under $p = q$ each term $(X_i - k q_i)^2 - X_i$ has mean $0$; the ideal test is calibrated to err with probability at most $1/3 - 1/30$. Actual tester: it draws $K$, outputs "same" without testing if $K \gt 2k$ (an event of probability at most $e^{-k/3}$, which $c_1$ large makes at most $1/30$), and otherwise applies the test to the counts of the first $K$ of its $2\lceil k \rceil$ samples. Coupling these samples with $Y_1, \dots, Y_{2\lceil k \rceil}$, the actual tester agrees with the ideal test off the event $\{K \gt 2k\}$, so its error is at most the ideal error plus $1/30$, hence at most $1/3$. The counts used conditionally on $K \le 2k$ are not independent Poisson variables (their total is bounded); the independence and the zero null means belong to the ideal process only. With a fixed number $k$ of samples (multinomial counts) the same term would have mean $-k q_i^2$ under the null, and the moment analysis would have to be redone; the literal multinomial version is not claimed.

## Expansion

Both checks are needed. The weighted statistic, with weights $q_i^{-2/3}$ that balance variance against sensitivity, detects discrepancies on the untrimmed elements; the count of samples on the trimmed elements, whose expectation under $p = q$ is at most $\varepsilon k/8$, detects alternatives that move mass onto them. Trimming only $\varepsilon/8$ (rather than $\varepsilon$) in the tester matters: if $q$ has one atom of mass $1 - 3\varepsilon/4$ and spreads $3\varepsilon/4$ uniformly over $d \ge 3$ further atoms, and $p$ moves all of that tail mass onto one of them, then $\|p - q\|_1 = \tfrac{3}{2}\varepsilon(1 - 1/d) \ge \varepsilon$, yet removing the largest atom and a tail of mass $\varepsilon$ would leave no element on which to test, and the tail mass is the same under $p$ and $q$. With trimming $\varepsilon/8$ most of the tail stays in the weighted statistic. The analysis bounds the mean and variance of the statistic under both hypotheses; the lower bound constructs random perturbations of $q$ tailored to the $2/3$-quasinorm and compares second moments. A key technical step is an inequality between moments of the statistics, which the authors establish with an automatic inequality prover that reduces a family of polynomial inequalities to linear-programming certificates.

Key unstated prerequisites needed before this node is ready for formalization:

- Identity testing, $\ell_1$ and total variation distances, and Poissonization of sample counts.
- The trimming operation $q \mapsto q_{-\max}^{-\varepsilon}$ and the $2/3$-quasinorm.
- Mean and variance of the weighted chi-square-type statistic on the untrimmed indices, and concentration of the count on the trimmed elements.
- Lower bounds via random perturbations of $q$ and second-moment computations, and the automatic inequality prover used for the moment inequality.

## Depends on

- [Total variation distance between finite measures](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Total variation distance between finite measures](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)
- [Mean and variance of collision and cross-collision counts](../../../../../Probability/foundations/collisions-and-coupon-collection/collision-statistics-of-iid-samples/collision-count-moments.md)

## Sources

- G. Valiant and P. Valiant, “An Automatic Inequality Prover and Instance Optimal Identity Testing”, *SIAM Journal on Computing* 46(1) (2017), 429–455, [doi:10.1137/151002526](https://doi.org/10.1137/151002526) (Theorem 1, with upper trimming $\varepsilon/16$ and lower trimming $\varepsilon$, and the tester of §3.2, numbered as in the authors' version at [https://theory.stanford.edu/~valiant/papers/instanceOpt.pdf](https://theory.stanford.edu/~valiant/papers/instanceOpt.pdf)).
