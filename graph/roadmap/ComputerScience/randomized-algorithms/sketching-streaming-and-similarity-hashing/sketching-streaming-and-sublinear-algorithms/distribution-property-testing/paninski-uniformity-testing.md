# Paninski: $\Theta(\sqrt{n}/\varepsilon^2)$ samples for uniformity testing

Paninski showed that distinguishing the uniform distribution on $n$ elements from distributions at total variation distance at least $\varepsilon$ from uniform takes order $\sqrt{n}/\varepsilon^2$ samples. In the sparse regime, where the sample is at most a small constant multiple of $n$, a test based on the number of elements seen exactly once achieves this.

**Theorem (Paninski, 2008).** Let $U_n$ be the uniform distribution on $[n]$ and $d_{\mathrm{TV}}(p, U_n) = \frac{1}{2}\sum_i |p_i - 1/n|$ (statements in terms of $\|p - U_n\|_1 = 2\, d_{\mathrm{TV}}$ differ only in the constants). For a sample of size $N$ let $K_1$ be the number of elements of $[n]$ that appear exactly once in it. (a) There are absolute constants $C, C', \varepsilon_0 \gt 0$ such that for all $n$ and all $\varepsilon \in (0, \varepsilon_0]$ with $\varepsilon \ge C' n^{-1/4}$, there is a threshold $t$ such that the test that draws $N = \lceil C \sqrt{n}/\varepsilon^2 \rceil$ independent samples from an unknown distribution $p$ on $[n]$ and accepts if and only if $K_1 \ge t$ accepts with probability at least $2/3$ if $p = U_n$ and rejects with probability at least $2/3$ if $d_{\mathrm{TV}}(p, U_n) \ge \varepsilon$. The condition $\varepsilon \ge C' n^{-1/4}$ expresses the sparse regime of the source, in which the sample size is at most a small constant multiple of $n$. (b) There are absolute constants $c, \varepsilon_0 \gt 0$ and $n_0$ such that for all $n \ge n_0$ and $\varepsilon \in (0, \varepsilon_0]$, every test with these guarantees uses at least $c\sqrt{n}/\varepsilon^2$ samples.

## Expansion

In the stated sparse-sampling regime the expected number of singletons is largest under the uniform distribution, and a distribution at distance $\varepsilon$ from uniform decreases it by at least a constant multiple of $N^2 \varepsilon^2 / n$ (moving mass $\varepsilon$ onto one element decreases it by much more, about $N\varepsilon$); this exceeds the standard deviation of $K_1$ once $N$ is a large constant times $\sqrt{n}/\varepsilon^2$, and Chebyshev's inequality gives the test. The lower bound considers a random perturbation of the uniform distribution that pairs up elements and moves probability $\pm \varepsilon/n$ (up to a constant factor) within each pair, and shows by a chi-square (second-moment) computation that $o(\sqrt{n}/\varepsilon^2)$ samples cannot distinguish the resulting mixture from $U_n$.

Key unstated prerequisites needed before this node is ready for formalization:

- Total variation and $\ell_1$ distances and sample-based testing of distributions.
- Mean and variance of the singleton count $K_1$ under independent sampling.
- Second-moment (chi-square) bounds for indistinguishability of a mixture of perturbed distributions from the uniform distribution.

## Depends on

- [Total variation distance between finite measures](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Total variation distance between finite measures](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)
- [Mean and variance of collision and cross-collision counts](../../../../../Probability/foundations/collisions-and-coupon-collection/collision-statistics-of-iid-samples/collision-count-moments.md)

## Sources

- L. Paninski, “A Coincidence-Based Test for Uniformity Given Very Sparsely Sampled Discrete Data”, *IEEE Transactions on Information Theory* 54(10) (2008), 4750–4755, [doi:10.1109/tit.2008.928987](https://doi.org/10.1109/tit.2008.928987) (main results: the singleton-count test with $O(\sqrt{n}/\varepsilon^2)$ samples in the sparse regime and the matching $\Omega(\sqrt{n}/\varepsilon^2)$ lower bound).
