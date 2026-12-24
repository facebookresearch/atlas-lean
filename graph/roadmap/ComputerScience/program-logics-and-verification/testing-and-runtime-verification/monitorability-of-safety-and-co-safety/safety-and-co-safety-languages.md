# Safety and co-safety languages

Let $\Sigma$ be a nonempty alphabet and $L \subseteq \Sigma^\omega$ a set of
infinite words. A finite prefix of $w \in \Sigma^\omega$ consists of its first
$n$ letters for some integer $n \geq 0$.

- $L$ is a *safety language* if each word in $\Sigma^\omega \setminus L$ has a
  finite prefix that is bad for $L$.
- $L$ is a *co-safety language* if each word in $L$ has a finite prefix that is
  good for $L$.

## Depends on

- [Good and bad prefixes of infinite words](good-and-bad-prefixes.md)

## Sources

- O. Kupferman and M. Y. Vardi, "Model checking of safety properties", *Formal Methods in System Design* 19 (2001), 291-314, [author copy](https://www.cse.huji.ac.il/~ornak/publications/cav99.pdf), §2.2, p. 6.
- A. Bauer, M. Leucker and C. Schallhart, "Runtime verification for LTL and TLTL", *ACM Transactions on Software Engineering and Methodology* 20(4), Article 14, 2011, [author copy](https://www.pspace.org/a/publications/tosem-rv.pdf), §3.2, Definition 3.5, p. 21, for the alphabet of sets of atoms.
