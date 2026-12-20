# Untimed monitorability of infinite-word languages

Let $\Sigma$ be a nonempty alphabet and let $L \subseteq \Sigma^\omega$ be a
language of infinite words. The verdict on a finite word $u \in \Sigma^*$ is
$\top$ for a good prefix of $L$, $\bot$ for a bad prefix and $?$ for a prefix
of neither kind. The first two verdicts are *definite*.

The language $L$ is *monitorable* if for each $u \in \Sigma^*$ there is a
$v \in \Sigma^*$ for which the verdict on the concatenation $uv$ is definite.
Both $u$ and $v$ may be empty.

## Depends on

- [Good and bad prefixes of infinite words](good-and-bad-prefixes.md)

## Sources

- L. Ciccone, F. Dagnino and A. Ferrando, [*Ain’t No Stopping Us Monitoring Now*][ciccone2026monitoring], *ACM Transactions on Software Engineering and Methodology* 35(4), 2026, read as the authors' version [*Ain’t No Stoppin’ Us Monitoring Now*, arXiv:2211.11544v1][ciccone2022monitoringv1], §2, Example 1 (infinite traces), abstract monitor and Definition 2.
- A. Bauer, M. Leucker and C. Schallhart, "Runtime verification for LTL and TLTL", *ACM Transactions on Software Engineering and Methodology* 20(4), Article 14, 2011, [author copy](https://www.pspace.org/a/publications/tosem-rv.pdf), §3.1, Remark 3.2 and Definitions 3.3 and 3.4, pp. 19-20, for the LTL verdicts and monitorability criterion.

[ciccone2022monitoringv1]: https://arxiv.org/html/2211.11544v1
[ciccone2026monitoring]: https://doi.org/10.1145/3744241
