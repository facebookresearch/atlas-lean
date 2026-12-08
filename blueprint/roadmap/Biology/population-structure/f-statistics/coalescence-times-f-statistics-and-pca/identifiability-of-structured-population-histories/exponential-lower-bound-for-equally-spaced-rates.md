# Exponential lower bound for equally spaced rates

This page asks how many samples are needed to tell apart two mixtures of $k$ exponentials when their rates are as far apart as possible in the unit interval. The question is whether a large gap between rates removes the exponential dependence on $k$.

**Setting.** A *mixture of $k$ exponentials* is the law of a random variable $T \ge 0$ with $P(T > t) = \sum_{i=1}^k p_i e^{-\lambda_i t}$, with weights $p_i > 0$ summing to $1$ and rates $\lambda_i$. Two mixtures have rates *separated by at least $s$* when any two distinct rates among the rates of both mixtures differ by at least $s$. Suppose $N$ independent samples are drawn either from the first mixture or from the second, each with prior probability $1/2$. The *Bayes error* of a test is its probability of a wrong decision, and the Bayes error of the problem is the smallest such probability over all tests.

**Theorem.** For every $k > 1$ there are pairs of $k$-component mixtures with rates in $[0,1]$ separated by at least $\frac{1}{2k}$ such that any test distinguishing them from $N$ samples has Bayes error at least $\frac{1-\delta}{2}$ with $\delta = \frac{(2k-1)\sqrt{2N}}{2^{2k-3}}$: distinguishing requires $N = 2^{\Omega(k)}$ samples.

The source does not state this bound in this form. It follows from a bound on the squared Hellinger distance $H^2(P_1, P_2) = \frac12 \int (\sqrt{f_1(x)} - \sqrt{f_2(x)})^2 \, dx$, where $f_1$ and $f_2$ are the densities of $P_1$ and $P_2$. For a weight parameter $\alpha \in (0, 1/2)$, which is the total weight that each mixture puts on the components in which the two mixtures differ, there are pairs $P_1, P_2$ of mixtures with $k+1$ components and equally spaced rates such that $H^2(P_1, P_2) \le \alpha^2(2k+1)^2/2^{4k-2}$. The theorem follows when this bound is re-indexed from $k+1$ to $k$ components and combined with the standard tensorization of the Hellinger distance over $N$ independent samples. The resulting $\delta = \alpha(2k-1)\sqrt{2N}/2^{2k-3}$ increases with $\alpha$, so the bound with the $\alpha = 1$ value of $\delta$ given here holds a fortiori.

## Expansion

Mixtures of exponentials are Laplace transforms of discrete measures, and two such mixtures with $2k$ well-separated rates can match on their first $\approx 2k$ moments, with the residual difference shrinking like $2^{-2k}$ (a Chebyshev-polynomial construction); Le Cam's two-point method then gives the testing lower bounds.

## Sources

- Younhun Kim, Frederic Koehler, Ankur Moitra, Elchanan Mossel and Govind Ramnarayan, "How Many Subpopulations Is Too Many? Exponential Lower Bounds for Inferring Population Histories", J. Comput. Biol. 27 (2020), 613–625, <https://doi.org/10.1089/cmb.2019.0318>; conference version in Research in Computational Molecular Biology (RECOMB 2019), Lecture Notes in Comput. Sci. 11467, Springer (2019), 136–157, <https://doi.org/10.1007/978-3-030-17083-7_9>; arXiv:1811.03177 (2018), <https://doi.org/10.48550/arXiv.1811.03177>: Theorem D.7 (thm:chebyshev-1, appendix with the information-theoretic lower bounds).
