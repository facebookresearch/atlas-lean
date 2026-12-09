# Theta growth of the logarithmic multicolor triangle Ramsey number, as a statement

This is the statement that, as $k\to\infty$ through the natural numbers, $\log R_k(3)=\Theta(k\log k)$: some constants $c,C>0$ satisfy $c k\log k\le \log R_k(3)\le C k\log k$ for every sufficiently large $k$; all logarithms are natural. Its lower side has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 9, which states $R_k(3)=k^{\Theta(k)}$ as a consequence of Theorem 1.1 together with the factorial upper bound (2) (p. 230; version of 6 August 2026). The source is a preprint; no published version is listed. The upper side is the classical bound $R(3;k)\le\lceil e\,k!\rceil$, which the Erdős Problems record for Problem 183 states follows from an easy pigeonhole argument.

Erdős Problem 183 asks for $\lim_{k\to\infty}R(3;k)^{1/k}$. Radziszowski's dynamic survey *Small Ramsey Numbers* (revision #18, 24 April 2026) gives $R_r(3)\ge(3.28\ldots)^r$ as the best known lower bound and states that the limit exists, "though it can be infinite" (§6.2(c),(e)); the problem's record on the Erdős Problems site states that the limit is infinite, "proved by an internal model at OpenAI" (record read 9 December 2026).

## Depends on

- [Multicolor triangle Ramsey number](multicolor-triangle-ramsey-number.md)

## Proof depends on

- [Logarithmic coefficients for multicolor triangle Ramsey numbers, as a statement](logarithmic-coefficients-for-multicolor-triangle-ramsey-numbers.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 9, "Super-exponential lower bounds for $R(3,\dots,3)$" (version of 6 August 2026; a preprint): Theorem 1.1 and the display after it, p. 230.
- S. P. Radziszowski, [*Small Ramsey Numbers*](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf), *Electronic Journal of Combinatorics*, Dynamic Survey DS1.18 (revision #18, 24 April 2026), §6.2(c),(e).
- [Erdős Problem 183](https://www.erdosproblems.com/183), read 9 December 2026.
- [Claimed statement: `triangleRamseyNumber_log_isTheta`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/I_MulticolorTriangleRamsey.lean#L45-L47)
