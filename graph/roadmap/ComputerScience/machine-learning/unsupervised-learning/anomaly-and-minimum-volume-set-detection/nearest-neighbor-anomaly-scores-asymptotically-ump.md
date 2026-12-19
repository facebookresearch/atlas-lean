# Nearest-neighbor anomaly scores are asymptotically uniformly most powerful

Anomaly scores that rank a test point's nearest-neighbor distance among nominal samples estimate a multivariate p-value, and thresholding that p-value at $\alpha$ is the uniformly most powerful level-$\alpha$ anomaly test against mixture alternatives.

**Theorem (Zhao–Saligrama).** Let nominal data $x_1,\dots,x_n$ be i.i.d. from a density $f_0$ on $[0,1]^d$, and let a test point $\eta$ come from $f=(1-\pi)f_0+\pi f_1$ with a known density $f_1$ on $[0,1]^d$; anomaly detection tests $H_0:\pi=0$ against $H_1:\pi>0$ at false-alarm level $\alpha\in(0,1)$. Let $r(x)=f_1(x)/f_0(x)\in[0,\infty]$ (with $r=\infty$ where $f_0=0<f_1$) and assume the law of $r(X)$ under $X\sim f_0$ has no atoms. Define the multivariate p-value

$$
p(\eta)=P_0\big(\{x:r(x)\ge r(\eta)\}\big).
$$

1. (optimal test) The test declaring an anomaly iff $p(\eta)\le\alpha$ has size exactly $\alpha$ and is uniformly most powerful among level-$\alpha$ tests of $H_0$ against every $\pi\in(0,1]$. Without the no-atom assumption, a randomized test at the threshold is required. For uniform $f_1$, $\{p\ge\alpha\}$ is a density level set of $f_0$, equivalently a minimum-volume set of mass $1-\alpha$.
2. (consistent score) Split the nominal sample into two halves $S_1,S_2$ of size $m$, let $R_S(x)$ be the distance from $x$ to its $K$-th nearest neighbor in $S$, and define the K-LPE score $\hat p_K(\eta)=\frac1m\sum_{x_i\in S_1}\mathbf 1\{R_{S_2}(\eta)\le R_{S_1}(x_i)\}$. Suppose $f_1$ is uniform, $f_0$ is bounded below by a positive constant on its support and has Hessian dominated by a fixed matrix, the test point $\eta$ is independent of the nominal sample, and $K=K_m(\eta)$ is chosen as in the source's Lemma 4: of order $m^{2/5}$, with a constant factor depending on $f_0(\eta)$ (an oracle tuning; the concentration step, the source's Lemma 5, holds for $K=c\,m^{2/5}$ with any fixed $c>0$). Then $|\hat p_K(\eta)-p(\eta)|\to0$ almost surely for every fixed $\eta$ in the interior of the support of $f_0$ at positive distance from the boundary of $[0,1]^d$; at boundary points the uncorrected $K$-NN radius is biased and the convergence can fail.
3. (asymptotic optimality) Under the assumptions of parts 1–2, suppose moreover that $f_0$ is supported on all of $[0,1]^d$ (so $r$ is finite everywhere and both hypotheses put full mass on $[0,1]^d$, whose boundary is Lebesgue-null). Then part 2 gives $\hat p_K(\eta)\to p(\eta)$ almost surely for Lebesgue-almost every $\eta$, hence almost surely under $H_0$ and under each alternative, and since $\mathbb P(p(\eta)=\alpha)=0$ under both laws, the test $\mathbf 1\{\hat p_K(\eta)\le\alpha\}$ has false-alarm probability tending to $\alpha$ and power tending to the power of the uniformly most powerful test, by dominated convergence.

## Expansion

For part 1, the no-atom assumption makes $p(X)$ exactly uniform under $H_0$. Under $f=(1-\pi)f_0+\pi f_1$, the law of $p(X)$ has an atom of mass $\pi\,P_1(f_0=0)$ at $0$ (where $r=\infty$) and, on $(0,1]$, density $(1-\pi)+\pi g$ with $g$ nonincreasing, because $p$ is a decreasing function of the likelihood ratio. Since the rejection region $\{p\le\alpha\}$ contains the atom and is an upper level set of the likelihood ratio, it is the Neyman–Pearson test for every $\pi>0$ simultaneously. For part 2, sample splitting makes $R_{S_2}(\eta)$ independent of the $R_{S_1}(x_i)$; at interior points the $K$-NN radius is a monotone function of the local density up to a curvature error controlled by the Hessian bound, so the expected score converges to $p(\eta)$, and concentration plus Borel–Cantelli give almost sure convergence; near the cube boundary the ball is truncated and the radius is inflated. Part 3 needs full nominal support so that the alternative puts no mass where the score is not controlled; it then combines almost sure convergence at almost every point with the absence of an atom of $p(\eta)$ at $\alpha$.

## Depends on

- [One Nearest Neighbor](../../pac-learning/1-nearest-neighbor-rule/one-nearest-neighbor.md)

## Proof depends on

- [One Nearest Neighbor](../../pac-learning/1-nearest-neighbor-rule/one-nearest-neighbor.md)
- [Neyman–Pearson lemma](../../../../Probability/hypothesis-testing/neyman-pearson-dominated-two-simple.md)

## Sources

- M. Zhao and V. Saligrama, *Anomaly detection with score functions based on nearest neighbor graphs*, Advances in Neural Information Processing Systems 22 (2009), Definition 1 and Theorems 1–2. [https://proceedings.neurips.cc/paper_files/paper/2009/hash/996a7fa078cc36c46d02f9af3bef918b-Abstract.html](https://proceedings.neurips.cc/paper_files/paper/2009/hash/996a7fa078cc36c46d02f9af3bef918b-Abstract.html)
