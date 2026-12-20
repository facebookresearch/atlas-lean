# Monitorability of safety and co-safety languages

Let $\Sigma$ be a nonempty alphabet and $L \subseteq \Sigma^\omega$ a language
of infinite words. If $L$ is a safety language or a co-safety language, then
$L$ is monitorable: for every finite word $u$ there is a finite word $v$ such
that the concatenation $uv$ is good or bad for $L$. Either word may be empty.

## Depends on

- [Good and bad prefixes of infinite words](good-and-bad-prefixes.md)
- [Safety and co-safety languages](safety-and-co-safety-languages.md)
- [Untimed monitorability of infinite-word languages](untimed-monitorability.md)

## Proof depends on

- [Persistence of good and bad prefixes](persistence-of-good-and-bad-prefixes.md)

## Sources

- L. Ciccone, F. Dagnino and A. Ferrando, [*Ain’t No Stopping Us Monitoring Now*][ciccone2026monitoring], *ACM Transactions on Software Engineering and Methodology* 35(4), 2026, read as the authors' version [*Ain’t No Stoppin’ Us Monitoring Now*, arXiv:2211.11544v1][ciccone2022monitoringv1], §2, Example 1 (infinite traces), §3, Definitions 3-5, discussion of directedness before Proposition 4, Proposition 4 and the paragraph after Proposition 6, and Appendix 0.A.1, Proposition 10.
- A. Bauer, M. Leucker and C. Schallhart, "Runtime verification for LTL and TLTL", *ACM Transactions on Software Engineering and Methodology* 20(4), Article 14, 2011, [author copy](https://www.pspace.org/a/publications/tosem-rv.pdf), §3.2, Remark 3.7 and the following sentence, p. 21, for the alphabet of sets of atoms.

[ciccone2022monitoringv1]: https://arxiv.org/html/2211.11544v1
[ciccone2026monitoring]: https://doi.org/10.1145/3744241
