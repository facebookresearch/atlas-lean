# Optimality of Golomb codes for geometric distributions

This node covers the optimality of Golomb codes for geometric gap distributions. For $0 < p < 1$ and a random variable $X$ on the positive integers with the [geometric distribution](../../../../../Probability/distributions/discrete/geometric-distribution/geometric-trials-pmf.md) $\Pr(X = x) = (1 - p)^{x - 1} p$, some Golomb code, with a parameter $b \ge 1$ that depends only on $p$, has the least expected codeword length $\sum_{x \ge 1} \Pr(X = x)\, |C(x)|$ among all [prefix-free](../../../../../InformationTheory/source-coding/prefix-codes/is-prefix-free.md) binary codes $C$ on the positive integers.

## Expansion

A good expansion adds a page for each pending prerequisite below, links it under the dependency sections, and states the optimal parameter exactly from a source read first-hand.

- Statement prerequisite: the Golomb code with parameter $b \ge 1$ on the positive integers (a page still to add; it is also a pending prerequisite of [Gap coding with prefix codes is lossless](../gap-coding-with-prefix-codes-is-lossless.md)).
- Proof prerequisite: the Golomb code is prefix-free (a page still to add).
- Statement prerequisite: the exact optimal parameter. Zobel and Moffat (Section 8, p. 21 (not read; unverified)) give $b = \lceil \log(2 - p) / (-\log(1 - p)) \rceil$; Pibiri and Venturini (Section 2.4, p. 8) print the formula with the minus sign outside the ceiling, which read literally is a floor, so their locator does not settle it.

## Depends on

- [Geometric number of trials](../../../../../Probability/distributions/discrete/geometric-distribution/geometric-trials-pmf.md)
- [Prefix-free code](../../../../../InformationTheory/source-coding/prefix-codes/is-prefix-free.md)

## Sources

- G. E. Pibiri and R. Venturini, *Techniques for inverted index compression*, ACM Computing Surveys 53(6), Article 125 (2021); locators refer to arXiv:1908.10598v2, Section 2.4, p. 8 (a Golomb code with a suitable parameter is optimal for the geometric distribution $p(1 - p)^{x-1}$, with the optimal parameter credited to Gallager and Van Voorhis). <https://arxiv.org/abs/1908.10598v2>
- F. Bassino, J. Clément, G. Seroussi and A. Viola, *Optimal prefix codes for pairs of geometrically-distributed random variables*, arXiv:1102.2413v2 (2013), Section I, p. 1 (Golomb codes are optimal binary prefix codes for every geometric distribution, as shown by Gallager and Van Voorhis). <https://arxiv.org/abs/1102.2413v2>
- J. Zobel and A. Moffat, *Inverted files for text search engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 8, "Matching Code to Distribution", p. 21 (not read; unverified). <http://people.eng.unimelb.edu.au/jzobel/fulltext/compsurv06.pdf>
- R. G. Gallager and D. C. Van Voorhis, *Optimal source codes for geometrically distributed integer alphabets*, IEEE Transactions on Information Theory 21(2) (1975), 228–230 (not read; unverified).
