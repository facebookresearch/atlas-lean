# Independent Beta draws of Bernoulli Thompson sampling

For a history $h$, let $n_i(h)$ be
the number of pulls of arm $i$ and $s_i(h)$ its success count. The law of the draws is the
product on $\mathbb{R}^k$

$$\Pi_h = \bigotimes_i \mathrm{Beta}\big(1 + s_i(h),\ 1 + (n_i(h) - s_i(h))\big).$$

Every reward other than $1$ counts as a failure.

## Sources

- S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5), 2017, DOI 10.1145/3088510; corrected author copy http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, §1.2 (pp. A:3–A:4) and Algorithm 1 (p. A:4) (independent samples from $\mathrm{Beta}(S_i + 1, F_i + 1)$ for binary rewards); the source does not treat rewards other than $0$ and $1$ this way.
