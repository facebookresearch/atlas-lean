# Optimality of Golomb codes for geometric distributions

Let $0 < p < 1$, and let $X$ be a random variable on the positive integers with the [geometric distribution](../../../Probability/distributions/discrete/geometric-distribution/geometric-trials-pmf.md) $\Pr(X = x) = (1 - p)^{x - 1} p$ for
$x \ge 1$. Put

$$
b = \left\lceil \frac{\log(2 - p)}{-\log(1 - p)} \right\rceil ,
$$

an integer with $b \ge 1$. Then the [Golomb code](golomb-code.md) $G_b$ with parameter $b$ has the least expected codeword length among all
[prefix-free](../../../InformationTheory/source-coding/prefix-codes/is-prefix-free.md) codes $C$ that assign a bit string to every positive integer: for every such $C$,

$$
\sum_{x \ge 1} \Pr(X = x)\, |G_b(x)| \le \sum_{x \ge 1} \Pr(X = x)\, |C(x)| ,
$$

where $|w|$ is the number of bits of $w$; the right side may be $+\infty$.

## Depends on

- [Geometric number of trials](../../../Probability/distributions/discrete/geometric-distribution/geometric-trials-pmf.md)
- [Golomb code](golomb-code.md)
- [Prefix-free code](../../../InformationTheory/source-coding/prefix-codes/is-prefix-free.md)

## Sources

- J. Zobel and A. Moffat, *Inverted files for text search engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 8, "Matching Code to Distribution", p. 21 (not read; unverified) (Golomb codes are minimum-redundancy codes for the geometric distribution $(1 - p)^{x-1} p$ when $b$ is the parameter above, about $0.69/p$). <http://people.eng.unimelb.edu.au/jzobel/fulltext/compsurv06.pdf>
- G. E. Pibiri and R. Venturini, *Techniques for inverted index compression*, ACM Computing Surveys 53(6), Article 125 (2021); locators refer to arXiv:1908.10598v2, Section 2.4, p. 8 (the Golomb code with the right parameter is optimal for the geometric distribution $p(1 - p)^{x-1}$, and the optimal parameter was computed by Gallager and Van Voorhis). <https://arxiv.org/abs/1908.10598v2>
- R. G. Gallager and D. C. Van Voorhis, *Optimal source codes for geometrically distributed integer alphabets*, IEEE Transactions on Information Theory 21(2) (1975), 228–230 (not read; unverified).
