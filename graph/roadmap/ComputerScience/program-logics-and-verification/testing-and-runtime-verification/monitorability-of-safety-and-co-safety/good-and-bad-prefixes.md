# Good and bad prefixes of infinite words

Let $L$ be a language of infinite words over a nonempty alphabet $\Sigma$.
Write $\Sigma^\omega$ for all infinite words and $\Sigma^*$ for all finite
words, including the empty word. For $u \in \Sigma^*$, let
$u\Sigma^\omega = \{uw : w \in \Sigma^\omega\}$, where juxtaposition denotes
concatenation.

- $u$ is a *good prefix* for $L$ if $u\Sigma^\omega \subseteq L$.
- $u$ is a *bad prefix* for $L$ if $u\Sigma^\omega \cap L = \varnothing$.

Being *non-bad* means that at least one infinite word beginning with $u$
belongs to $L$.

## Sources

- O. Kupferman and M. Y. Vardi, "Model checking of safety properties", *Formal Methods in System Design* 19 (2001), 291-314, [author copy](https://www.cse.huji.ac.il/~ornak/publications/cav99.pdf), §2.2, p. 6.
- A. Bauer, M. Leucker and C. Schallhart, "Runtime verification for LTL and TLTL", *ACM Transactions on Software Engineering and Methodology* 20(4), Article 14, 2011, [author copy](https://www.pspace.org/a/publications/tosem-rv.pdf), §3.1, Definition 3.1, p. 19, for the alphabet of sets of atoms.
