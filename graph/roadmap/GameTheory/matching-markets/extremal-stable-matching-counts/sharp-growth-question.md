# Maximum number of stable matchings

Determine the asymptotic maximum number of stable matchings in an n-by-n two-sided market with complete strict preferences. This describes the possible multiplicity of stable outcomes.

## What would settle it

Use stable bijections, excluding every blocking pair. Seek a sharp upper
bound uniform over preference profiles and a matching family of examples.
Improving only one exponential base would not settle the question.

## Status

Karlin, Oveis Gharan and Weber leave the precise asymptotics open in their
2017 text (§5). This page asks their question and does not certify its
present status.

## Remarks

The source's claims beyond the statement above.

In the abstract of their unrefereed preprint of 4 November 2026, Ghorbani
and Mnich report a bound strictly below $2.81^n$ and describe a lower
bound with base about $2.28$. These are historical reports, not results
asserted here.

## Related results

- [An exponential upper bound for the maximum number of stable matchings](exponential-upper-bound/exponential-bound-for-the-maximum-count.md)
- [Exponential lower bound for the extremal stable matching count](../../../Combinatorics/elementary-enumeration/counting-stable-matchings/two-pow-half-le-max-stable-matching-coun.md)

## Depends on

- [Blocking pair](../../../GraphTheory/matchings-and-flows/stable-marriage-problem/is-blocking-pair.md)
- [Stable matching](../../../GraphTheory/matchings-and-flows/stable-marriage-problem/is-stable-matching.md)
- [Max Stable Matching Count](../../../Combinatorics/elementary-enumeration/counting-stable-matchings/max-stable-matching-count.md)

## Sources

- Anna R. Karlin, Shayan Oveis Gharan and Robbie Weber, [*A Simply Exponential Upper Bound on the Maximum Number of Stable Matchings*](https://arxiv.org/abs/1711.01032v2), arXiv:1711.01032v2, §1, p. 2 and §5, p. 10, for the question. Accepted to STOC 2018 ([accepted-papers list](https://acm-stoc.org/stoc2018/STOC-2018-Accepted.html) read 20 December 2026).
- Ebrahim Ghorbani and Matthias Mnich, *A 2.81^n upper bound on the number of stable matchings*, arXiv:2611.06494v1 (2026), abstract. <https://arxiv.org/abs/2611.06494v1>
