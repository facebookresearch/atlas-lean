# Persistence of good and bad prefixes

Let $L \subseteq \Sigma^\omega$ be a language of infinite words over a nonempty
alphabet $\Sigma$. For finite words $u,v \in \Sigma^*$, either of which may be
empty, the following implications hold:

- If $u$ is good for $L$, then the concatenation $uv$ is good for $L$.
- If $u$ is bad for $L$, then $uv$ is bad for $L$. Equivalently, the non-bad
  prefixes are prefix-closed: if $uv$ is non-bad, so is $u$.

## Depends on

- [Good and bad prefixes of infinite words](good-and-bad-prefixes.md)

## Sources

- L. Ciccone, F. Dagnino and A. Ferrando, [*Ain’t No Stopping Us Monitoring Now*][ciccone2026monitoring], *ACM Transactions on Software Engineering and Methodology* 35(4), 2026, read as the authors' version [*Ain’t No Stoppin’ Us Monitoring Now*, arXiv:2211.11544v1][ciccone2022monitoringv1], §2, Example 1 (infinite traces) and Proposition 1.
- A. Bauer, M. Leucker and C. Schallhart, "Runtime verification for LTL and TLTL", *ACM Transactions on Software Engineering and Methodology* 20(4), Article 14, 2011, [author copy](https://www.pspace.org/a/publications/tosem-rv.pdf), §3.1, paragraph after Definition 3.1, p. 19, for the alphabet of sets of atoms.

[ciccone2022monitoringv1]: https://arxiv.org/html/2211.11544v1
[ciccone2026monitoring]: https://doi.org/10.1145/3744241
